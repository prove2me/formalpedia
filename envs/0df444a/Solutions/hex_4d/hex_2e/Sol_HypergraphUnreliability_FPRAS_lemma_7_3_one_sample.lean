-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.lemma_7_3_one_sample
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:59:36.359307+00:00
-- url     : https://prove2.me/submissions/1e0f2a4f-ed42-4633-b3ac-5e56b3022b17

import Mathlib
import Definitions.hex_72.hex_34.Def_HypergraphUnreliability_FPRAS_EulerSampler
import Definitions.hex_dc.hex_01.Def_HypergraphUnreliability_FPRAS_JumpChain
import Theorems.hex_87.hex_25.Thm_HypergraphUnreliability_FPRAS_lemma_7_3_one_draw

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS.L73S

open HypergraphUnreliability.FPRAS

/-! ### Splitting fair bits into a prefix and a suffix block -/

def pre {a b : ℕ} (ω : Fin (a + b) → Bool) : Fin a → Bool := fun i => ω (Fin.castAdd b i)
def suf {a b : ℕ} (ω : Fin (a + b) → Bool) : Fin b → Bool := fun j => ω (Fin.natAdd a j)

lemma tapeBit_pre {a b : ℕ} (ω : Fin (a + b) → Bool) (i : ℕ) (hi : i < a) :
    tapeBit ω i = tapeBit (pre ω) i := by
  unfold tapeBit pre
  rw [dif_pos (by omega), dif_pos hi]
  rfl

lemma tapeBit_suf {a b : ℕ} (ω : Fin (a + b) → Bool) (j : ℕ) (hj : j < b) :
    tapeBit ω (a + j) = tapeBit (suf ω) j := by
  unfold tapeBit suf
  rw [dif_pos (by omega), dif_pos hj]
  rfl

def splitEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun ω := (pre ω, suf ω)
  invFun uv := Fin.append uv.1 uv.2
  left_inv ω := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [pre, Fin.append_left]
    · simp [suf, Fin.append_right]
  right_inv uv := by
    ext i
    · simp [pre, Fin.append_left]
    · simp [suf, Fin.append_right]

lemma card_split {a b : ℕ} (A : (Fin a → Bool) → Prop) (B : (Fin b → Bool) → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred (fun ω : Fin (a + b) → Bool => A (pre ω) ∧ B (suf ω))] :
    (Finset.univ.filter (fun ω : Fin (a + b) → Bool => A (pre ω) ∧ B (suf ω))).card =
      (Finset.univ.filter A).card * (Finset.univ.filter B).card := by
  rw [← Finset.card_product]
  apply Finset.card_equiv (splitEquiv a b)
  intro ω
  simp [splitEquiv]


lemma fairProb_congr {T T' : ℕ} (hT : T = T') (Φ : (ℕ → Bool) → Prop) :
    fairProb T (fun ω => Φ (tapeBit ω)) = fairProb T' (fun ω => Φ (tapeBit ω)) := by
  subst hT; rfl

/-! ### Locality -/

lemma bitsValue_congr (ω ω' : ℕ → Bool) (off off' q : ℕ) (h : ∀ i < q, ω (off + i) = ω' (off' + i)) :
    bitsValue ω off q = bitsValue ω' off' q := by
  unfold bitsValue
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

lemma fixedBitDraw_congr {α : Type} (cats : List (ℚ × α)) (d : α) (ω ω' : ℕ → Bool) (off off' q : ℕ)
    (h : ∀ i < q, ω (off + i) = ω' (off' + i)) :
    fixedBitDraw cats d ω off q = fixedBitDraw cats d ω' off' q := by
  unfold fixedBitDraw
  rw [bitsValue_congr ω ω' off off' q h]

variable {n m : ℕ} (P : SamplerParams n m)

lemma eulerRun_congr (w : VertexPair n) (ω ω' : ℕ → Bool) :
    ∀ k, (∀ i < (k + 1) * P.q, ω i = ω' i) → P.eulerRun w ω 0 k = P.eulerRun w ω' 0 k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := eulerRun_congr w ω ω' k (fun i hi => h i (by nlinarith))
    simp only [SamplerParams.eulerRun, ih]
    cases P.eulerRun w ω' 0 k with
    | none => rfl
    | some x =>
      simp only
      apply fixedBitDraw_congr
      intro i hi
      apply h
      nlinarith

/-- The pair draw from the first `q` bits. -/
def pairDraw (ω : ℕ → Bool) : Option (VertexPair n) :=
  fixedBitDraw (SamplerParams.pairCategories n) none ω 0 P.q

/-- One fixed-bit update from a state, reading `q` bits at offset `off`. -/
def stepAt (w : VertexPair n) (ω : ℕ → Bool) (off : ℕ) : Option (MarkedState n) → Option (MarkedState n)
  | none => none
  | some x => fixedBitDraw (P.eulerCategories w x) (some x) ω off P.q

/-- The fixed-bit kernel. -/
def Khat (w : VertexPair n) (x y : Option (MarkedState n)) : ℝ :=
  fairProb P.q (fun ω => stepAt P w (tapeBit ω) 0 x = y)

lemma eulerRun_succ (w : VertexPair n) (ω : ℕ → Bool) (k : ℕ) :
    P.eulerRun w ω 0 (k + 1) = stepAt P w ω ((k + 1) * P.q) (P.eulerRun w ω 0 k) := by
  simp only [SamplerParams.eulerRun, stepAt, zero_add]
  cases P.eulerRun w ω 0 k <;> rfl

/-- The joint law of "the pair draw is `w`" and the state after `k` updates. -/
def J (w : VertexPair n) (k : ℕ) (y : Option (MarkedState n)) : ℝ :=
  fairProb ((k + 1) * P.q) (fun ω => pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 k = y)

lemma card_eq_sum {T : ℕ} (A : (Fin T → Bool) → Prop) :
    ((Finset.univ.filter A).card : ℝ) = ∑ ω, if A ω then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

lemma count_step (w : VertexPair n) (k : ℕ) (y : Option (MarkedState n)) (a : ℕ)
    (ha : (k + 1) * P.q = a) :
    fairProb (a + P.q) (fun ω => pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 (k + 1) = y) =
      ∑ x, fairProb a (fun ω => pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 k = x) *
        Khat P w x y := by
  have hq : P.q ≤ a := by rw [← ha]; nlinarith
  unfold fairProb Khat fairProb
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ω : Fin (a + P.q) → Bool => P.eulerRun w (tapeBit ω) 0 k)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.filter_filter]
  have hfil : (Finset.univ.filter (fun ω : Fin (a + P.q) → Bool =>
      (pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 (k + 1) = y) ∧
        P.eulerRun w (tapeBit ω) 0 k = x)) =
      Finset.univ.filter (fun ω : Fin (a + P.q) → Bool =>
        (pairDraw P (tapeBit (pre ω)) = some w ∧ P.eulerRun w (tapeBit (pre ω)) 0 k = x) ∧
          stepAt P w (tapeBit (suf ω)) 0 x = y) := by
    apply Finset.filter_congr
    intro ω _
    have h1 : pairDraw P (tapeBit ω) = pairDraw P (tapeBit (pre ω)) := by
      unfold pairDraw
      apply fixedBitDraw_congr
      intro i hi
      simpa using tapeBit_pre ω (0 + i) (by omega)
    have h2 : P.eulerRun w (tapeBit ω) 0 k = P.eulerRun w (tapeBit (pre ω)) 0 k :=
      eulerRun_congr P w _ _ k (fun i hi => tapeBit_pre ω i (by omega))
    have h3 : ∀ x', stepAt P w (tapeBit ω) a x' = stepAt P w (tapeBit (suf ω)) 0 x' := by
      intro x'
      cases x' with
      | none => rfl
      | some x' =>
        simp only [stepAt]
        apply fixedBitDraw_congr
        intro i hi
        simpa using tapeBit_suf ω i hi
    rw [eulerRun_succ, ha, ← h1, ← h2]
    constructor
    · rintro ⟨⟨hp, hy⟩, hx⟩
      refine ⟨⟨hp, hx⟩, ?_⟩
      rw [← h3, ← hx]; exact hy
    · rintro ⟨⟨hp, hx⟩, hy⟩
      refine ⟨⟨hp, ?_⟩, hx⟩
      rw [hx, h3]; exact hy
  have hcard : (Finset.univ.filter (fun ω : Fin (a + P.q) → Bool =>
      (pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 (k + 1) = y) ∧
        P.eulerRun w (tapeBit ω) 0 k = x)).card =
      (Finset.univ.filter (fun u : Fin a → Bool => pairDraw P (tapeBit u) = some w ∧
        P.eulerRun w (tapeBit u) 0 k = x)).card *
      (Finset.univ.filter (fun v : Fin P.q → Bool => stepAt P w (tapeBit v) 0 x = y)).card := by
    rw [hfil]
    exact card_split (fun u : Fin a → Bool => pairDraw P (tapeBit u) = some w ∧
      P.eulerRun w (tapeBit u) 0 k = x) (fun v : Fin P.q → Bool => stepAt P w (tapeBit v) 0 x = y)
  have hgoal : ((Finset.univ.filter (fun ω : Fin (a + P.q) → Bool =>
      (pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 (k + 1) = y) ∧
        P.eulerRun w (tapeBit ω) 0 k = x)).card : ℝ) / 2 ^ (a + P.q) =
      ((Finset.univ.filter (fun u : Fin a → Bool => pairDraw P (tapeBit u) = some w ∧
        P.eulerRun w (tapeBit u) 0 k = x)).card : ℝ) / 2 ^ a *
      (((Finset.univ.filter (fun v : Fin P.q → Bool => stepAt P w (tapeBit v) 0 x = y)).card : ℝ) /
        2 ^ P.q) := by
    rw [hcard]; push_cast; rw [pow_add]; field_simp
  convert hgoal using 5 <;> first | rfl | (ext; simp)

lemma J_succ (w : VertexPair n) (k : ℕ) (y : Option (MarkedState n)) :
    J P w (k + 1) y = ∑ x, J P w k x * Khat P w x y := by
  unfold J
  rw [fairProb_congr (show (k + 1 + 1) * P.q = (k + 1) * P.q + P.q by ring)
    (fun ξ => pairDraw P ξ = some w ∧ P.eulerRun w ξ 0 (k + 1) = y)]
  exact count_step P w k y _ rfl


end HypergraphUnreliability.FPRAS.L73S

namespace HypergraphUnreliability.FPRAS.L73S.L41Q

open HypergraphUnreliability.FPRAS LabeledHypergraph

variable {n : ℕ} {E : Type}

lemma rep_fix {x : MarkedState n} {a : Fin n} (ha : a ∈ MarkedState.reps x) : x.1 a = a := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ha
  exact x.2 v

/-- A representative that lies among the endpoints of `e` but is not the head of the copy `c`
is deleted by the contraction. -/
lemma not_mem_reps_contract (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) (c : Bool)
    {a : Fin n} (ha : a ∈ H.endpoints x e)
    (hne : ∀ h : (H.endpoints x e).Nonempty, headOf (H.endpoints x e) h c ≠ a) :
    a ∉ MarkedState.reps (H.contract x e c) := by
  intro hmem
  obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hmem
  simp only [contract] at hv
  split_ifs at hv with h1
  · exact hne _ hv
  · exact h1 (hv ▸ ha)

lemma crosses_mem_endpoints (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) :
    a ∈ H.endpoints x e ∧ ∃ u ∈ H.endpoints x e, u ≠ a := by
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := hcr
  rw [Finset.mem_inter] at hv
  rw [Finset.mem_sdiff] at hu
  have hva : x.1 v = a := by simpa [MarkedState.block] using hv.2
  have hua : x.1 u ≠ a := by simpa [MarkedState.block] using hu.2
  refine ⟨Finset.mem_image.mpr ⟨v, hv.1, hva⟩, x.1 u, Finset.mem_image.mpr ⟨u, hu.1, rfl⟩, hua⟩

lemma nonloop_of_crosses (H : LabeledHypergraph n E) (x : MarkedState n) (e : E) {a : Fin n}
    (hcr : H.Crosses e (MarkedState.block x a)) : H.IsNonloop x e := by
  obtain ⟨ha, u, hu, hua⟩ := crosses_mem_endpoints H x e hcr
  unfold IsNonloop
  have : ({a, u} : Finset (Fin n)) ⊆ H.endpoints x e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.mp hz]; exact hu
  have h2 : ({a, u} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hua)
  exact h2 ▸ Finset.card_le_card this

lemma headOf_false_ne_true (ep : Finset (Fin n)) (h : ep.Nonempty) (h2 : 2 ≤ ep.card) :
    headOf ep h false ≠ headOf ep h true := by
  simp only [headOf, Bool.false_eq_true, ↓reduceIte]
  intro heq
  have hlt : ep.min' h < ep.max' h := Finset.min'_lt_max'_of_card ep (by omega)
  exact (ne_of_lt hlt) heq

/-- The count of killing copies of `e` dominates the number of protected blocks that `e` crosses. -/
lemma kill_count_ge (H : LabeledHypergraph n E) (x : MarkedState n) (w : VertexPair n)
    (a b : Fin n) (hw : w.1 = {a, b}) (hab : a ≠ b) (e : E) :
    ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℕ) ≤
      ((if H.IsKilling w x e false then 1 else 0) + (if H.IsKilling w x e true then 1 else 0) : ℕ) := by
  have killing_of : ∀ (c : Bool) (z : Fin n), z ∈ w.1 → H.IsNonloop x e →
      z ∈ H.endpoints x e → (∀ h, headOf (H.endpoints x e) h c ≠ z) → H.IsKilling w x e c := by
    intro c z hz hnl hze hne
    refine ⟨hnl, fun hsub => ?_⟩
    exact not_mem_reps_contract H x e c hze hne (hsub hz)
  have ha_w : a ∈ w.1 := by rw [hw]; simp
  have hb_w : b ∈ w.1 := by rw [hw]; simp
  by_cases hA : H.Crosses e (MarkedState.block x a)
  · have hnl := nonloop_of_crosses H x e hA
    obtain ⟨haE, -⟩ := crosses_mem_endpoints H x e hA
    have hne : (H.endpoints x e).Nonempty := ⟨a, haE⟩
    have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
    by_cases hB : H.Crosses e (MarkedState.block x b)
    · obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      -- every copy kills one of `a`, `b`
      have hk : ∀ c, H.IsKilling w x e c := by
        intro c
        by_cases hca : headOf (H.endpoints x e) hne c = a
        · apply killing_of c b hb_w hnl hbE
          intro h' heq
          exact hab (hca.symm.trans heq)
        · apply killing_of c a ha_w hnl haE
          intro h' heq
          exact hca heq
      simp [hA, hB, hk]
    · -- `a` is the head of at most one copy
      by_cases hfa : headOf (H.endpoints x e) hne false = a
      · have hk : H.IsKilling w x e true := by
          apply killing_of true a ha_w hnl haE
          intro h' heq
          exact hdist (hfa.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false a ha_w hnl haE
          intro h' heq
          exact hfa heq
        simp [hA, hB, hk]
  · by_cases hB : H.Crosses e (MarkedState.block x b)
    · have hnl := nonloop_of_crosses H x e hB
      obtain ⟨hbE, -⟩ := crosses_mem_endpoints H x e hB
      have hne : (H.endpoints x e).Nonempty := ⟨b, hbE⟩
      have hdist := headOf_false_ne_true (H.endpoints x e) hne hnl
      by_cases hfb : headOf (H.endpoints x e) hne false = b
      · have hk : H.IsKilling w x e true := by
          apply killing_of true b hb_w hnl hbE
          intro h' heq
          exact hdist (hfb.trans heq.symm)
        simp [hA, hB, hk]
      · have hk : H.IsKilling w x e false := by
          apply killing_of false b hb_w hnl hbE
          intro h' heq
          exact hfb heq
        simp [hA, hB, hk]
    · simp [hA, hB]

lemma block_nontrivial (x : MarkedState n) (a b : Fin n) (hab : a ≠ b)
    (ha : a ∈ MarkedState.reps x) (hb : b ∈ MarkedState.reps x) :
    MarkedState.block x a ∈ nontrivialCuts n := by
  simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, IsNontrivialCut]
  refine ⟨⟨a, by simp [MarkedState.block, rep_fix ha]⟩, fun h => ?_⟩
  have : b ∈ MarkedState.block x a := h ▸ Finset.mem_univ b
  simp [MarkedState.block, rep_fix hb] at this
  exact hab this.symm

lemma minCut_le_cut [Fintype E] (H : LabeledHypergraph n E) (r : E → ℚ) (S : Finset (Fin n))
    (hS : S ∈ nontrivialCuts n) : H.minCut r ≤ H.cutWeight r S := by
  unfold minCut
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS


/-- Lemma 4.1 over `ℚ`: the killing rate of a surviving pair dominates the minimum cut. -/
lemma minCut_le_killRate [Fintype E] (H : LabeledHypergraph n E) (r : E → ℚ) (hr : ∀ e, 0 < r e)
    (x : MarkedState n) (w : VertexPair n) (hsurv : w.1 ⊆ MarkedState.reps x) :
    H.minCut r ≤ H.killRate r w x := by
  obtain ⟨a, b, hab, hw⟩ := Finset.card_eq_two.mp w.2
  have ha : a ∈ MarkedState.reps x := hsurv (by rw [hw]; simp)
  have hb : b ∈ MarkedState.reps x := hsurv (by rw [hw]; simp)
  have h1 : (1 / 2) * (H.cutWeight r (MarkedState.block x a) +
      H.cutWeight r (MarkedState.block x b)) ≤ H.killRate r w x := by
    unfold cutWeight cutSet killRate
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hk := kill_count_ge H x w a b hw hab e
    have hre := (hr e).le
    rw [Fintype.sum_bool]
    have hk' : ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℚ) ≤
        ((if H.IsKilling w x e false then 1 else 0) + (if H.IsKilling w x e true then 1 else 0) : ℚ) := by
      exact_mod_cast hk
    have : (1 / 2 : ℚ) * ((if H.Crosses e (MarkedState.block x a) then r e else 0) +
        (if H.Crosses e (MarkedState.block x b) then r e else 0)) =
        (r e / 2) * ((if H.Crosses e (MarkedState.block x a) then 1 else 0) +
        (if H.Crosses e (MarkedState.block x b) then 1 else 0) : ℚ) := by
      split_ifs <;> ring
    rw [this]
    have : ((if H.IsKilling w x e true then r e / 2 else 0) +
        (if H.IsKilling w x e false then r e / 2 else 0) : ℚ) =
        (r e / 2) * ((if H.IsKilling w x e false then 1 else 0) +
          (if H.IsKilling w x e true then 1 else 0) : ℚ) := by
      split_ifs <;> ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hk' (by linarith)
  have hA := minCut_le_cut H r _ (block_nontrivial x a b hab ha hb)
  have hB := minCut_le_cut H r _ (block_nontrivial x b a (Ne.symm hab) hb ha)
  linarith

end HypergraphUnreliability.FPRAS.L73S.L41Q


namespace HypergraphUnreliability.FPRAS.L73S

open HypergraphUnreliability.FPRAS LabeledHypergraph

variable {n m : ℕ} (P : SamplerParams n m)

/-- States in which the protected pair survives (and the cemetery). -/
def Good (w : VertexPair n) : Option (MarkedState n) → Prop
  | none => True
  | some x => w.1 ⊆ MarkedState.reps x

lemma selectCategory_mem {α : Type} : ∀ (cats : List (ℚ × α)) (d : α) (u : ℚ),
    selectCategory cats d u = d ∨ ∃ c ∈ cats, c.2 = selectCategory cats d u
  | [], d, u => Or.inl rfl
  | (p, a) :: t, d, u => by
    simp only [selectCategory]
    split_ifs
    · exact Or.inr ⟨(p, a), by simp, rfl⟩
    · rcases selectCategory_mem t d (u - p) with h | ⟨c, hc, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, by simp [hc], h⟩

lemma mass_cons' {α : Type} (p : ℚ) (a : α) (t : List (ℚ × α)) (y : α) :
    categoryMass ((p, a) :: t) y = (if a = y then p else 0) + categoryMass t y := by
  unfold categoryMass
  rw [List.filter_cons]
  split_ifs with h1 h2 h2
  · simp
  · simp at h1; exact absurd h1 h2
  · simp at h1; exact absurd h2 h1
  · simp

lemma sum_mass {α : Type} [Fintype α] : ∀ (cats : List (ℚ × α)),
    ∑ y, categoryMass cats y = (cats.map Prod.fst).sum
  | [] => by simp [categoryMass]
  | (p, a) :: t => by
    simp only [mass_cons', Finset.sum_add_distrib, sum_mass t, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, List.map_cons, List.sum_cons]

lemma mass_nonneg {α : Type} (cats : List (ℚ × α)) (hnn : ∀ c ∈ cats, 0 ≤ c.1) (y : α) :
    0 ≤ categoryMass cats y := by
  unfold categoryMass
  apply List.sum_nonneg
  intro z hz
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact hnn c (List.mem_of_mem_filter hc)

lemma mass_support {α : Type} (cats : List (ℚ × α)) (y : α) (h : categoryMass cats y ≠ 0) :
    ∃ c ∈ cats, c.2 = y := by
  by_contra hne
  push_neg at hne
  apply h
  unfold categoryMass
  rw [List.filter_eq_nil_iff.mpr]
  · simp
  · intro c hc; simpa using hne c hc

lemma sum_flatMap' {β : Type} (l : List β) (f : β → List ℚ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

section Euler

variable (hr : ∀ e, 0 < P.r e) (hΛ : P.Λ = P.H.minCut P.r) (hh : 0 ≤ P.h)
  (hsum : P.h * ∑ e, P.r e ≤ 1)

/-- The safe-copy part of the Euler categories. -/
def safeCats (w : VertexPair n) (x : MarkedState n) : List (ℚ × Option (MarkedState n)) :=
  (List.finRange m).flatMap (fun e =>
      ([false, true] : List Bool).filterMap (fun c =>
        if P.H.IsSafe w x e c then some (P.h * (P.r e / 2), some (P.H.contract x e c)) else none))

lemma eulerCategories_eq (w : VertexPair n) (x : MarkedState n) :
    P.eulerCategories w x = safeCats P w x ++
      [(P.h * (P.H.killRate P.r w x - P.Λ), none),
       (1 - P.h * (P.H.safeRate P.r w x + P.H.killRate P.r w x - P.Λ), some x)] := rfl

lemma safeCats_sum (w : VertexPair n) (x : MarkedState n) :
    ((safeCats P w x).map Prod.fst).sum = P.h * P.H.safeRate P.r w x := by
  unfold safeCats safeRate
  rw [List.map_flatMap, sum_flatMap', Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [Fintype.sum_bool]
  by_cases h0 : P.H.IsSafe w x e false <;> by_cases h1 : P.H.IsSafe w x e true <;>
    simp [h0, h1] <;> ring

lemma safeCats_length (w : VertexPair n) (x : MarkedState n) :
    (safeCats P w x).length ≤ 2 * m := by
  unfold safeCats
  rw [List.length_flatMap]
  have : ∀ e, (([false, true] : List Bool).filterMap (fun c =>
      if P.H.IsSafe w x e c then some (P.h * (P.r e / 2), some (P.H.contract x e c)) else none)).length ≤ 2 := by
    intro e
    exact (List.length_filterMap_le _ _).trans (by simp)
  calc ((List.finRange m).map _).sum ≤ ((List.finRange m).map (fun _ => 2)).sum := by
        apply List.sum_le_sum
        intro e _
        exact this e
    _ = 2 * m := by simp [mul_comm]

include hr hh in
lemma safeCats_mem (w : VertexPair n) (x : MarkedState n) (c : ℚ × Option (MarkedState n))
    (hc : c ∈ safeCats P w x) : 0 ≤ c.1 ∧ Good w c.2 := by
  unfold safeCats at hc
  obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp he
  split_ifs at hb with hs
  cases hb
  exact ⟨mul_nonneg hh (by linarith [hr e]), hs.2⟩

include hr in
lemma minCut_nonneg : 0 ≤ P.H.minCut P.r := by
  unfold minCut
  split_ifs with h
  · obtain ⟨S, hS, hSe⟩ := Finset.exists_mem_eq_inf' h (P.H.cutWeight P.r)
    rw [hSe]
    exact Finset.sum_nonneg (fun e _ => (hr e).le)
  · exact le_rfl

include hr hΛ hh hsum in
lemma euler_valid (w : VertexPair n) (x : MarkedState n) (hx : w.1 ⊆ MarkedState.reps x) :
    (∀ c ∈ P.eulerCategories w x, 0 ≤ c.1 ∧ Good w c.2) ∧
      ((P.eulerCategories w x).map Prod.fst).sum = 1 ∧
      (P.eulerCategories w x).length ≤ 2 * m + 2 := by
  have hk : P.Λ ≤ P.H.killRate P.r w x := hΛ ▸ L41Q.minCut_le_killRate P.H P.r hr x w hx
  have hΛ0 : 0 ≤ P.Λ := hΛ ▸ minCut_nonneg P hr
  have hsk : P.H.safeRate P.r w x + P.H.killRate P.r w x ≤ ∑ e, P.r e := by
    unfold safeRate killRate
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.sum_add_distrib]
    have hc : ∀ c, ((if P.H.IsSafe w x e c then P.r e / 2 else 0) +
        (if P.H.IsKilling w x e c then P.r e / 2 else 0)) ≤ P.r e / 2 := by
      intro c
      have hre := hr e
      by_cases a1 : P.H.IsSafe w x e c
      · have a2 : ¬ P.H.IsKilling w x e c := fun h2 => h2.2 a1.2
        simp [a1, a2]
      · by_cases a2 : P.H.IsKilling w x e c
        · simp [a1, a2]
        · simp [a1, a2]; linarith
    calc ∑ c : Bool, ((if P.H.IsSafe w x e c then P.r e / 2 else 0) +
          (if P.H.IsKilling w x e c then P.r e / 2 else 0)) ≤ ∑ _c : Bool, P.r e / 2 :=
          Finset.sum_le_sum (fun c _ => hc c)
      _ = P.r e := by simp; ring
  rw [eulerCategories_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact safeCats_mem P hr hh w x c hc
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨mul_nonneg hh (by linarith), trivial⟩
      · refine ⟨?_, hx⟩
        have : P.h * (P.H.safeRate P.r w x + P.H.killRate P.r w x) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hsk hh).trans hsum
        nlinarith
  · rw [List.map_append, List.sum_append, safeCats_sum]
    simp; ring
  · rw [List.length_append]
    have := safeCats_length P w x
    simp; omega

end Euler


/-! ### The abstract one-step total variation inequality -/

lemma tv_step {α : Type} [Fintype α] (G : α → Prop) (μh μ : α → ℝ) (Kh K : α → α → ℝ) (D : ℝ)
    (hμh0 : ∀ x, 0 ≤ μh x) (hμhG : ∀ x, μh x ≠ 0 → G x) (hμG : ∀ x, μ x ≠ 0 → G x)
    (hK0 : ∀ x, G x → ∀ y, 0 ≤ K x y) (hK1 : ∀ x, G x → ∑ y, K x y = 1)
    (hD : ∀ x, G x → ∑ y, |Kh x y - K x y| ≤ D) :
    ∑ y, |∑ x, μh x * Kh x y - ∑ x, μ x * K x y| ≤ ∑ x, |μh x - μ x| + (∑ x, μh x) * D := by
  have hpt : ∀ y, |∑ x, μh x * Kh x y - ∑ x, μ x * K x y| ≤
      ∑ x, (μh x * |Kh x y - K x y| + |μh x - μ x| * |K x y|) := by
    intro y
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    have : μh x * Kh x y - μ x * K x y = μh x * (Kh x y - K x y) + (μh x - μ x) * K x y := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hμh0 x)]
  have hx : ∀ x, ∑ y, (μh x * |Kh x y - K x y| + |μh x - μ x| * |K x y|) ≤ μh x * D + |μh x - μ x| := by
    intro x
    by_cases hG : G x
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ y, |K x y| = 1 := by
        rw [← hK1 x hG]; exact Finset.sum_congr rfl (fun y _ => abs_of_nonneg (hK0 x hG y))
      rw [h1, mul_one]
      have := mul_le_mul_of_nonneg_left (hD x hG) (hμh0 x)
      linarith
    · have h1 : μh x = 0 := by by_contra h; exact hG (hμhG x h)
      have h2 : μ x = 0 := by by_contra h; exact hG (hμG x h)
      simp [h1, h2]
  calc ∑ y, |∑ x, μh x * Kh x y - ∑ x, μ x * K x y|
      ≤ ∑ y, ∑ x, (μh x * |Kh x y - K x y| + |μh x - μ x| * |K x y|) := Finset.sum_le_sum (fun y _ => hpt y)
    _ = ∑ x, ∑ y, (μh x * |Kh x y - K x y| + |μh x - μ x| * |K x y|) := Finset.sum_comm
    _ ≤ ∑ x, (μh x * D + |μh x - μ x|) := Finset.sum_le_sum (fun x _ => hx x)
    _ = ∑ x, |μh x - μ x| + (∑ x, μh x) * D := by rw [Finset.sum_add_distrib, Finset.sum_mul]; ring

/-! ### Kernel facts -/

def Kex (w : VertexPair n) (x y : Option (MarkedState n)) : ℝ := ((P.eulerKernel w x y : ℚ) : ℝ)

lemma fairProb_nonneg (T : ℕ) (A : (Fin T → Bool) → Prop) : 0 ≤ fairProb T A := by
  unfold fairProb; positivity

lemma sum_fairProb {β : Type} [Fintype β] (T : ℕ) (f : (Fin T → Bool) → β) :
    ∑ y, fairProb T (fun ω => f ω = y) = 1 := by
  unfold fairProb
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hc : (Finset.univ : Finset (Fin T → Bool)).card = 2 ^ T := by simp
  rw [hc] at h
  have h' : ((2 ^ T : ℕ) : ℝ) = ∑ y, ((Finset.univ.filter (fun ω => f ω = y)).card : ℝ) := by
    rw [h]; push_cast; rfl
  push_cast at h'
  rw [h']

section Kernel

variable (hr : ∀ e, 0 < P.r e) (hΛ : P.Λ = P.H.minCut P.r) (hh : 0 ≤ P.h)
  (hsum : P.h * ∑ e, P.r e ≤ 1)

include hr hΛ hh hsum in
lemma Kex_facts (w : VertexPair n) (x : Option (MarkedState n)) (hx : Good w x) :
    (∀ y, 0 ≤ Kex P w x y) ∧ ∑ y, Kex P w x y = 1 ∧ (∀ y, Kex P w x y ≠ 0 → Good w y) := by
  cases x with
  | none =>
    refine ⟨fun y => ?_, ?_, fun y hy => ?_⟩
    · simp only [Kex, SamplerParams.eulerKernel]; split_ifs <;> simp
    · simp only [Kex, SamplerParams.eulerKernel]; simp
    · cases y with
      | none => trivial
      | some y => simp [Kex, SamplerParams.eulerKernel] at hy
  | some x =>
    obtain ⟨hv, hs, -⟩ := euler_valid P hr hΛ hh hsum w x hx
    refine ⟨fun y => ?_, ?_, fun y hy => ?_⟩
    · unfold Kex SamplerParams.eulerKernel
      exact_mod_cast mass_nonneg _ (fun c hc => (hv c hc).1) y
    · unfold Kex SamplerParams.eulerKernel
      rw [← Rat.cast_sum, sum_mass, hs]; simp
    · unfold Kex SamplerParams.eulerKernel at hy
      have hy' : categoryMass (P.eulerCategories w x) y ≠ 0 := by exact_mod_cast hy
      obtain ⟨c, hc, rfl⟩ := mass_support _ y hy'
      exact (hv c hc).2

include hr hΛ hh hsum in
lemma Khat_facts (w : VertexPair n) (x : Option (MarkedState n)) (hx : Good w x) :
    (∀ y, 0 ≤ Khat P w x y) ∧ ∑ y, Khat P w x y = 1 ∧ (∀ y, Khat P w x y ≠ 0 → Good w y) := by
  refine ⟨fun y => fairProb_nonneg _ _, sum_fairProb _ _, fun y hy => ?_⟩
  unfold Khat fairProb at hy
  obtain ⟨ω, hω⟩ : ∃ ω : Fin P.q → Bool, stepAt P w (tapeBit ω) 0 x = y := by
    by_contra hne
    push_neg at hne
    apply hy
    simp [hne]
  subst hω
  cases x with
  | none => trivial
  | some x =>
    obtain ⟨hv, -, -⟩ := euler_valid P hr hΛ hh hsum w x hx
    simp only [stepAt, fixedBitDraw]
    rcases selectCategory_mem (P.eulerCategories w x) (some x)
      ((bitsValue (tapeBit ω) 0 P.q : ℚ) / 2 ^ P.q) with h | ⟨c, hc, h⟩
    · rw [h]; exact hx
    · rw [← h]; exact (hv c hc).2

include hr hΛ hh hsum in
lemma K_diff (w : VertexPair n) (x : Option (MarkedState n)) (hx : Good w x) :
    ∑ y, |Khat P w x y - Kex P w x y| ≤ 2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q := by
  cases x with
  | none =>
    have : ∀ y, Khat P w none y = Kex P w none y := by
      intro y
      unfold Khat Kex SamplerParams.eulerKernel fairProb
      simp only [stepAt]
      by_cases hy : y = none
      · subst hy; simp
      · have : (none : Option (MarkedState n)) ≠ y := fun h => hy h.symm
        simp [this, hy]
    simp only [this, sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  | some x =>
    obtain ⟨hv, hs, hl⟩ := euler_valid P hr hΛ hh hsum w x hx
    have h1 := lemma_7_3_one_draw (P.eulerCategories w x) (some x) P.q (2 * m + 2)
      (fun c hc => (hv c hc).1) hs hl
    unfold tvDist at h1
    have : ∀ y, Khat P w (some x) y = fixedBitLaw (P.eulerCategories w x) (some x) P.q y := fun y => rfl
    simp only [this]
    unfold Kex SamplerParams.eulerKernel
    linarith

end Kernel


/-! ### The pair list -/

lemma pair_eq_left {a b a' b' : Fin n} (hab : a < b) (hab' : a' < b')
    (h : ({a, b} : Finset (Fin n)) = {a', b'}) : a = a' := by
  have h1 : a ∈ ({a', b'} : Finset (Fin n)) := h ▸ (by simp)
  have h2 : a' ∈ ({a, b} : Finset (Fin n)) := h.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exfalso
      have : a < a := by
        calc a < b := hab
          _ = a' := h2.symm
          _ < b' := hab'
          _ = a := h1.symm
      exact lt_irrefl _ this

lemma pairList_mem (w : VertexPair n) : w ∈ SamplerParams.pairList n := by
  obtain ⟨a, b, hab, hw⟩ := Finset.card_eq_two.mp w.2
  rcases lt_or_gt_of_ne hab with h | h
  · unfold SamplerParams.pairList
    refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
    rw [dif_pos h]
    congr 1
    exact Subtype.ext hw.symm
  · unfold SamplerParams.pairList
    refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_filterMap.mpr ⟨a, List.mem_finRange a, ?_⟩⟩
    rw [dif_pos h]
    congr 1
    apply Subtype.ext
    rw [hw]
    exact Finset.pair_comm b a

lemma pairList_nodup : (SamplerParams.pairList n).Nodup := by
  unfold SamplerParams.pairList
  rw [List.nodup_flatMap]
  constructor
  · intro a _
    apply List.Nodup.filterMap _ (List.nodup_finRange n)
    intro b b' z hb hb'
    by_cases h1 : a < b
    swap
    · rw [dif_neg h1] at hb; simp at hb
    by_cases h2 : a < b'
    swap
    · rw [dif_neg h2] at hb'; simp at hb'
    rw [dif_pos h1] at hb
    rw [dif_pos h2] at hb'
    simp only [Option.mem_def, Option.some.injEq] at hb hb'
    have := congrArg Subtype.val (hb.trans hb'.symm)
    simp only at this
    by_contra hne
    have : b ∈ ({a, b'} : Finset (Fin n)) := this ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact absurd (h ▸ h1) (lt_irrefl a)
    · exact hne h
  · apply (List.nodup_finRange n).pairwise_of_forall_ne
    intro a _ a' _ hne
    rw [Function.onFun, List.disjoint_left]
    intro z hz hz'
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hz
    obtain ⟨b', -, hb'⟩ := List.mem_filterMap.mp hz'
    by_cases h1 : a < b
    swap
    · rw [dif_neg h1] at hb; simp at hb
    by_cases h2 : a' < b'
    swap
    · rw [dif_neg h2] at hb'; simp at hb'
    rw [dif_pos h1] at hb
    rw [dif_pos h2] at hb'
    simp only [Option.some.injEq] at hb hb'
    have := congrArg Subtype.val (hb.trans hb'.symm)
    exact hne (pair_eq_left h1 h2 this)

lemma pairList_length : (SamplerParams.pairList n).length = n.choose 2 := by
  have h1 : (SamplerParams.pairList n).toFinset = Finset.univ := by
    ext w; simp [pairList_mem]
  rw [← List.toFinset_card_of_nodup pairList_nodup, h1, Finset.card_univ]
  rw [Fintype.card_finset_len 2]
  simp

lemma mass_map (c : ℚ) (w : VertexPair n) : ∀ l : List (VertexPair n),
    categoryMass (l.map (fun w' => (c, some w'))) (some w) = (l.count w : ℚ) * c
  | [] => by simp [categoryMass]
  | w' :: t => by
    rw [List.map_cons, mass_cons', mass_map c w t, List.count_cons]
    by_cases h : w' = w
    · subst h; simp; ring
    · have h' : (some w' : Option (VertexPair n)) ≠ some w := by simpa using h
      simp only [h', if_false, zero_add]
      have h2 : ¬ (w'.1 = w.1) := fun h3 => h (Subtype.ext h3)
      simp [h2]

lemma pair_mass (w : VertexPair n) :
    categoryMass (SamplerParams.pairCategories n) (some w) = 1 / (n.choose 2 : ℕ) := by
  unfold SamplerParams.pairCategories
  rw [mass_map, List.count_eq_one_of_mem pairList_nodup (pairList_mem w)]
  simp

lemma pair_valid (hn : 2 ≤ n) :
    (∀ c ∈ SamplerParams.pairCategories n, 0 ≤ c.1) ∧
      ((SamplerParams.pairCategories n).map Prod.fst).sum = 1 ∧
      (SamplerParams.pairCategories n).length ≤ n.choose 2 := by
  have hN : 0 < n.choose 2 := Nat.choose_pos hn
  unfold SamplerParams.pairCategories
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc
    positivity
  · rw [List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate, pairList_length, nsmul_eq_mul]
    field_simp
  · simp [pairList_length]


/-! ### Laws -/

def E (w : VertexPair n) (k : ℕ) (y : Option (MarkedState n)) : ℝ :=
  ((n.choose 2 : ℕ) : ℝ)⁻¹ * ((P.eulerLaw w k y : ℚ) : ℝ)

lemma E_succ (w : VertexPair n) (k : ℕ) (y : Option (MarkedState n)) :
    E P w (k + 1) y = ∑ x, E P w k x * Kex P w x y := by
  unfold E Kex
  simp only [SamplerParams.eulerLaw]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _; ring

def pihat (a : Option (VertexPair n)) : ℝ := fairProb P.q (fun ω => pairDraw P (tapeBit ω) = a)

lemma fairProb_false (T : ℕ) : fairProb T (fun _ => False) = 0 := by
  unfold fairProb; simp

lemma fairProb_prefix (a b : ℕ) (Φ : (ℕ → Bool) → Prop)
    (hΦ : ∀ ξ ξ' : ℕ → Bool, (∀ i < a, ξ i = ξ' i) → (Φ ξ ↔ Φ ξ')) :
    fairProb (a + b) (fun ω => Φ (tapeBit ω)) = fairProb a (fun ω => Φ (tapeBit ω)) := by
  unfold fairProb
  have hc : (Finset.univ.filter (fun ω : Fin (a + b) → Bool => Φ (tapeBit ω))).card =
      (Finset.univ.filter (fun ω : Fin a → Bool => Φ (tapeBit ω))).card *
        (Finset.univ.filter (fun _ : Fin b → Bool => True)).card := by
    rw [← card_split (fun u : Fin a → Bool => Φ (tapeBit u)) (fun _ : Fin b → Bool => True)]
    congr 1
    apply Finset.filter_congr
    intro ω _
    rw [hΦ (tapeBit ω) (tapeBit (pre ω)) (fun i hi => tapeBit_pre ω i hi)]
    simp
  rw [hc]
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [pow_add]
  field_simp

lemma pairDraw_local (ξ ξ' : ℕ → Bool) (h : ∀ i < P.q, ξ i = ξ' i) : pairDraw P ξ = pairDraw P ξ' := by
  unfold pairDraw
  apply fixedBitDraw_congr
  intro i hi
  simpa using h i hi

lemma J_zero (w : VertexPair n) (y : Option (MarkedState n)) :
    J P w 0 y = if y = some MarkedState.init then pihat P (some w) else 0 := by
  unfold J pihat
  rw [fairProb_congr (show (0 + 1) * P.q = P.q by ring)
    (fun ξ => pairDraw P ξ = some w ∧ P.eulerRun w ξ 0 0 = y)]
  split_ifs with hy
  · subst hy
    congr 1
    funext ω
    simp [SamplerParams.eulerRun]
  · have : (fun ω : Fin P.q → Bool => pairDraw P (tapeBit ω) = some w ∧ P.eulerRun w (tapeBit ω) 0 0 = y) =
        fun _ => False := by
      funext ω
      simp only [SamplerParams.eulerRun, eq_iff_iff, iff_false, not_and]
      intro _ h; exact hy h.symm
    rw [this, fairProb_false]

lemma E_zero (w : VertexPair n) (y : Option (MarkedState n)) :
    E P w 0 y = if y = some MarkedState.init then ((n.choose 2 : ℕ) : ℝ)⁻¹ else 0 := by
  unfold E
  simp only [SamplerParams.eulerLaw]
  split_ifs <;> simp

lemma good_init (w : VertexPair n) : Good w (some MarkedState.init) := by
  intro v _
  simp [MarkedState.reps, MarkedState.init]

section Main

variable (hr : ∀ e, 0 < P.r e) (hΛ : P.Λ = P.H.minCut P.r) (hh : 0 ≤ P.h)
  (hsum : P.h * ∑ e, P.r e ≤ 1)

include hr hΛ hh hsum in
lemma J_props (w : VertexPair n) : ∀ k, (∀ x, J P w k x ≠ 0 → Good w x) ∧ ∑ x, J P w k x = pihat P (some w)
  | 0 => by
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [J_zero] at hx
      split_ifs at hx with h
      · subst h; exact good_init w
      · exact absurd rfl hx
    · simp only [J_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | k + 1 => by
    obtain ⟨hg, hm⟩ := J_props w k
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [J_succ] at hy
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hJ : J P w k x ≠ 0 := left_ne_zero_of_mul hx
      have hK : Khat P w x y ≠ 0 := right_ne_zero_of_mul hx
      exact (Khat_facts P hr hΛ hh hsum w x (hg x hJ)).2.2 y hK
    · simp only [J_succ]
      rw [Finset.sum_comm]
      rw [← hm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      by_cases hJ : J P w k x = 0
      · simp [hJ]
      · rw [(Khat_facts P hr hΛ hh hsum w x (hg x hJ)).2.1, mul_one]

include hr hΛ hh hsum in
lemma E_good (w : VertexPair n) : ∀ k, ∀ x, E P w k x ≠ 0 → Good w x
  | 0, x, hx => by
    rw [E_zero] at hx
    split_ifs at hx with h
    · subst h; exact good_init w
    · exact absurd rfl hx
  | k + 1, y, hy => by
    rw [E_succ] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hE : E P w k x ≠ 0 := left_ne_zero_of_mul hx
    have hK : Kex P w x y ≠ 0 := right_ne_zero_of_mul hx
    exact (Kex_facts P hr hΛ hh hsum w x (E_good w k x hE)).2.2 y hK

include hr hΛ hh hsum in
lemma J_E_bound (w : VertexPair n) : ∀ k : ℕ, ∑ y, |J P w k y - E P w k y| ≤
    |pihat P (some w) - ((n.choose 2 : ℕ) : ℝ)⁻¹| +
      k * (pihat P (some w) * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q))
  | 0 => by
    simp only [J_zero, E_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single (some MarkedState.init)]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  | k + 1 => by
    have ih := J_E_bound w k
    obtain ⟨hg, hm⟩ := J_props P hr hΛ hh hsum w k
    have hstep := tv_step (Good w) (J P w k) (E P w k) (Khat P w) (Kex P w)
      (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q)
      (fun x => fairProb_nonneg _ _) hg (E_good P hr hΛ hh hsum w k)
      (fun x hx => (Kex_facts P hr hΛ hh hsum w x hx).1)
      (fun x hx => (Kex_facts P hr hΛ hh hsum w x hx).2.1)
      (fun x hx => K_diff P hr hΛ hh hsum w x hx)
    simp only [J_succ, E_succ]
    rw [hm] at hstep
    push_cast at hstep ih ⊢
    linarith

end Main

end HypergraphUnreliability.FPRAS.L73S

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.L73S in
theorem solution {n m : ℕ} (P : SamplerParams n m) (hH : P.H.Standing) (hr : ∀ e, 0 < P.r e)
    (hΛ : P.Λ = P.H.minCut P.r) (hh : 0 ≤ P.h) (hsum : P.h * ∑ e, P.r e ≤ 1) (hq : 1 ≤ P.q) :
    tvDist P.sampleLaw P.exactSampleLaw ≤
      (((n.choose 2 : ℕ) : ℝ) + (P.L : ℝ) * (2 * (m : ℝ) + 2)) * (1 / 2 : ℝ) ^ P.q := by
  have hsome : ∀ w y, P.sampleLaw (some w, y) = J P w P.L y := by
    intro w y
    unfold SamplerParams.sampleLaw J SamplerParams.sampleBits
    congr 1
    funext ω
    unfold SamplerParams.sampleOutcome pairDraw
    cases fixedBitDraw (SamplerParams.pairCategories n) none (tapeBit ω) 0 P.q with
    | none => simp
    | some w' =>
      simp only [Prod.mk.injEq, Option.some.injEq, eq_iff_iff]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  have hnone : ∀ y, P.sampleLaw (none, y) = if y = none then pihat P none else 0 := by
    intro y
    unfold SamplerParams.sampleLaw SamplerParams.sampleBits
    have hev : (fun ω : Fin ((P.L + 1) * P.q) → Bool => P.sampleOutcome (tapeBit ω) 0 = (none, y)) =
        (fun ω => pairDraw P (tapeBit ω) = none ∧ y = none) := by
      funext ω
      have hpd : pairDraw P (tapeBit ω) =
          fixedBitDraw (SamplerParams.pairCategories n) none (tapeBit ω) 0 P.q := rfl
      rw [hpd]
      unfold SamplerParams.sampleOutcome
      cases h : fixedBitDraw (SamplerParams.pairCategories n) none (tapeBit ω) 0 P.q with
      | none => simp [eq_comm]
      | some w' => simp
    rw [hev, fairProb_congr (Φ := fun ξ => pairDraw P ξ = none ∧ y = none)
      (show (P.L + 1) * P.q = P.q + P.L * P.q by ring)]
    rw [fairProb_prefix P.q (P.L * P.q) (fun ξ => pairDraw P ξ = none ∧ y = none)
      (fun ξ ξ' h => by rw [pairDraw_local P ξ ξ' h])]
    split_ifs with hy
    · subst hy; unfold pihat; simp
    · simp only [hy, and_false]; exact fairProb_false _
  -- the pair draw
  have hN : 2 ≤ n := hH.two_le
  obtain ⟨hv, hs, hl⟩ := pair_valid hN
  have h1 := lemma_7_3_one_draw (SamplerParams.pairCategories n) none P.q (n.choose 2) hv hs hl
  unfold tvDist at h1
  rw [Fintype.sum_option] at h1
  have hmn : categoryMass (SamplerParams.pairCategories n) none = 0 := by
    by_contra hne
    obtain ⟨c, hc, hc2⟩ := mass_support _ none hne
    unfold SamplerParams.pairCategories at hc
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc
    simp at hc2
  have hpi : ∀ a, fixedBitLaw (SamplerParams.pairCategories n) none P.q a = pihat P a := fun a => rfl
  simp only [hpi, hmn, pair_mass, Rat.cast_zero, sub_zero] at h1
  have hpin : 0 ≤ pihat P none := fairProb_nonneg _ _
  have hsum1 : ∑ a, pihat P a = 1 := sum_fairProb _ _
  rw [Fintype.sum_option] at hsum1
  have hsome_le : ∑ w, pihat P (some w) ≤ 1 := by linarith
  -- main sum
  unfold tvDist
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [hsome, hnone]
  have hnone_sum : ∑ y, |(if y = none then pihat P none else 0) - P.exactSampleLaw (none, y)| = pihat P none := by
    simp only [SamplerParams.exactSampleLaw, sub_zero]
    rw [Finset.sum_eq_single none]
    · simp [abs_of_nonneg hpin]
    · intro y _ hy; simp [hy]
    · simp
  rw [hnone_sum]
  have hex : ∀ w y, P.exactSampleLaw (some w, y) = E P w P.L y := fun w y => rfl
  simp only [hex]
  have hb : ∀ w, ∑ y, |J P w P.L y - E P w P.L y| ≤
      |pihat P (some w) - ((n.choose 2 : ℕ) : ℝ)⁻¹| +
        P.L * (pihat P (some w) * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q)) :=
    fun w => J_E_bound P hr hΛ hh hsum w P.L
  have hsumb := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hb w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsumb
  have hD : 0 ≤ 2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q := by positivity
  have hL : (0 : ℝ) ≤ P.L := Nat.cast_nonneg _
  have hmul : (P.L : ℝ) * ((∑ w, pihat P (some w)) * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q)) ≤
      (P.L : ℝ) * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q) := by
    apply mul_le_mul_of_nonneg_left _ hL
    calc (∑ w, pihat P (some w)) * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q)
        ≤ 1 * (2 * ((2 * m + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P.q) := mul_le_mul_of_nonneg_right hsome_le hD
      _ = _ := one_mul _
  have habs : |pihat P none| = pihat P none := abs_of_nonneg hpin
  rw [habs] at h1
  push_cast at hmul h1 hsumb ⊢
  simp only [one_div] at h1 hsumb hmul ⊢
  nlinarith
