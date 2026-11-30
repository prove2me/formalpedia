-- Prove2me | solution 1 for FourBlockIP.FPT.Supplement.fm_instance_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:16:38.376058+00:00
-- url     : https://prove2.me/submissions/d19ff31a-a57d-442b-83e5-6da6ff232442

import Mathlib
import Definitions.hex_a4.hex_0c.Def_FourBlockIP_FPT_Supplement_FairMatchingIP


namespace FourBlockIP.FPT.Supplement.IPFAux

open Finset

theorem distribute {α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset β) :
    ∀ (s : Finset α) (w : β → ℕ), ∑ v ∈ T, w v = s.card →
      ∃ f : α → Option β, (∀ u ∈ s, ∃ v ∈ T, f u = some v) ∧
        ∀ v ∈ T, (s.filter (fun u => f u = some v)).card = w v := by
  induction T using Finset.induction_on with
  | empty =>
    intro s w h
    have hs : s = ∅ := by
      rw [← card_eq_zero]; simpa using h.symm
    subst hs
    refine ⟨fun _ => none, ?_, ?_⟩
    · intro u hu; simp at hu
    · intro v hv; simp at hv
  | insert v0 T hv0 ih =>
    intro s w h
    rw [sum_insert hv0] at h
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := w v0) (by omega)
    have hst : ∑ v ∈ T, w v = (s \ t).card := by
      rw [card_sdiff_of_subset hts]; omega
    obtain ⟨f', hf1, hf2⟩ := ih (s \ t) w hst
    refine ⟨fun u => if u ∈ t then some v0 else f' u, ?_, ?_⟩
    · intro u hu
      by_cases hut : u ∈ t
      · exact ⟨v0, mem_insert_self _ _, by simp [hut]⟩
      · obtain ⟨v, hv, hfv⟩ := hf1 u (mem_sdiff.mpr ⟨hu, hut⟩)
        exact ⟨v, mem_insert_of_mem hv, by simp [hut, hfv]⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hvT
      · rw [← htc]
        congr 1
        ext u
        simp only [mem_filter]
        constructor
        · rintro ⟨hu, h2⟩
          by_contra hut
          simp only [hut, if_false] at h2
          obtain ⟨v', hv', hfv'⟩ := hf1 u (mem_sdiff.mpr ⟨hu, hut⟩)
          rw [hfv'] at h2
          cases h2
          exact hv0 hv'
        · intro hut
          exact ⟨hts hut, by simp [hut]⟩
      · rw [← hf2 v hvT]
        congr 1
        ext u
        simp only [mem_filter, mem_sdiff]
        have hne : v0 ≠ v := fun h => hv0 (h ▸ hvT)
        by_cases hut : u ∈ t
        · simp [hut, hne]
        · simp [hut]

variable (I : FairMatchingInstance)

theorem load_eq_sum (m : Fin I.nU → Fin I.k) (v : Fin I.k) :
    I.load m v = ∑ c, I.colorCount m v c := by
  unfold FairMatchingInstance.load FairMatchingInstance.colorCount
  rw [card_eq_sum_card_fiberwise (f := I.col) (t := univ) (by intro x _; simp)]
  refine sum_congr rfl (fun c _ => ?_)
  rw [filter_filter]

theorem color_eq_sum (m : Fin I.nU → Fin I.k) (hm : I.IsLeftPerfect m) (v : Fin I.k)
    (c : Fin I.nC) :
    I.colorCount m v c = ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
      ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card := by
  unfold FairMatchingInstance.colorCount
  rw [card_eq_sum_card_fiberwise
    (f := fun u => (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true))
    (t := (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T)) ?_]
  · refine sum_congr rfl (fun T _ => ?_)
    rw [filter_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨rfl, -⟩ := hu
    exact hm u

theorem sum_v (m : Fin I.nU → Fin I.k) (hm : I.IsLeftPerfect m) (c : Fin I.nC)
    (T : Finset (Fin I.k)) :
    ∑ v ∈ T, ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card =
      ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card := by
  rw [card_eq_sum_card_fiberwise (f := m) (t := T) ?_]
  · refine sum_congr rfl (fun v _ => ?_)
    rw [filter_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    tauto
  · intro u hu
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hu
    obtain ⟨-, rfl⟩ := hu
    simpa using hm u

theorem main :
    (∃ (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
        (σ : Fin I.nC → Fin I.k → ℤ),
      (∀ v, ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - L v = 0) ∧
      (∀ c T, ∑ v ∈ T, a c T v =
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - α v - σ c v = 0) ∧
      (∀ v, 0 ≤ α v ∧ α v ≤ (I.nU : ℤ)) ∧
      (∀ v, I.qMinus ≤ L v ∧ L v ≤ I.qPlus) ∧
      (∀ c T v, 0 ≤ a c T v ∧ a c T v ≤
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, 0 ≤ σ c v ∧ σ c v ≤ (I.ell : ℤ))) ↔ I.IsYes := by
  constructor
  · rintro ⟨a, L, α, σ, h15, h16, h17, hα, hL, ha, hσ⟩
    have hw : ∀ c T, ∑ v ∈ T, (a c T v).toNat =
        ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card := by
      intro c T
      have h2 : ((∑ v ∈ T, (a c T v).toNat : ℕ) : ℤ) = ∑ v ∈ T, a c T v := by
        push_cast
        exact sum_congr rfl (fun v _ => Int.toNat_of_nonneg (ha c T v).1)
      exact_mod_cast h2.trans (h16 c T)
    choose F hF1 hF2 using fun c T => distribute T _ (fun v => (a c T v).toNat) (hw c T)
    have hex : ∀ u, ∃ v, F (I.col u) ((univ : Finset (Fin I.k)).filter
        (fun v => I.adj u v = true)) u = some v ∧ I.adj u v = true := by
      intro u
      obtain ⟨v, hv, hFv⟩ := hF1 (I.col u) ((univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true)) u (by simp)
      exact ⟨v, hFv, by simpa using hv⟩
    choose m hmF hmadj using hex
    have hm : I.IsLeftPerfect m := hmadj
    have hcard : ∀ c T v, v ∈ T → ((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card =
        (a c T v).toNat := by
      intro c T v hv
      rw [← hF2 c T v hv]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hmF u⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        refine ⟨rfl, rfl, ?_⟩
        rw [hmF u] at h
        exact Option.some_injective _ h
    have hcc : ∀ v c, (I.colorCount m v c : ℤ) = α v + σ c v := by
      intro v c
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
      rw [show α v + σ c v = ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
        a c T v by linarith [h17 c v]]
      refine sum_congr rfl (fun T hT => ?_)
      rw [hcard c T v (by simpa using hT)]
      exact Int.toNat_of_nonneg (ha c T v).1
    refine ⟨m, hm, ?_, ?_⟩
    · intro v c c'
      rw [hcc, hcc]
      linarith [hσ c v, hσ c' v]
    · intro v
      have : (I.load m v : ℤ) = L v := by
        rw [load_eq_sum, Nat.cast_sum]
        rw [show L v = ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T),
          a c T v by linarith [h15 v]]
        refine sum_congr rfl (fun c _ => ?_)
        rw [hcc]
        linarith [h17 c v]
      rw [this]
      exact hL v
  · rintro ⟨m, hm, hfair, hload⟩
    obtain ⟨A, hA1, hA2, hA3⟩ : ∃ A : Fin I.k → ℕ, (∀ v c, A v ≤ I.colorCount m v c) ∧
        (∀ v c, (I.colorCount m v c : ℤ) - (A v : ℤ) ≤ (I.ell : ℤ)) ∧ ∀ v, A v ≤ I.nU := by
      by_cases hC : Nonempty (Fin I.nC)
      · refine ⟨fun v => univ.inf' univ_nonempty (I.colorCount m v), ?_, ?_, ?_⟩
        · intro v c
          exact inf'_le _ (mem_univ c)
        · intro v c
          obtain ⟨c', -, hc'⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin I.nC))
            (I.colorCount m v)
          simp only
          rw [hc']
          exact hfair v c c'
        · intro v
          obtain ⟨c0⟩ := hC
          refine (inf'_le _ (mem_univ c0)).trans ?_
          unfold FairMatchingInstance.colorCount
          exact (card_le_univ _).trans (by simp)
      · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
        · intro v c; exact absurd ⟨c⟩ hC
        · intro v c; exact absurd ⟨c⟩ hC
        · intro v; exact Nat.zero_le _
    refine ⟨fun c T v => (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
        (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T ∧ m u = v)).card : ℤ),
      fun v => (I.load m v : ℤ), fun v => (A v : ℤ),
      fun c v => (I.colorCount m v c : ℤ) - (A v : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals beta_reduce
    · intro v
      rw [sub_eq_zero, load_eq_sum, Nat.cast_sum]
      refine sum_congr rfl (fun c _ => ?_)
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
    · intro c T
      exact_mod_cast sum_v I m hm c T
    · intro c v
      rw [color_eq_sum I m hm v c, Nat.cast_sum]
      ring
    · intro v
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hA3 v⟩
    · intro v
      exact hload v
    · intro c T v
      refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (card_le_card ?_)⟩
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    · intro c v
      refine ⟨sub_nonneg.mpr (by exact_mod_cast hA1 v c), hA2 v c⟩

end FourBlockIP.FPT.Supplement.IPFAux


namespace FourBlockIP.FPT.Supplement.FMBAux

open Finset FourBlockIP.FPT FourBlockIP.FPT.Supplement

theorem fin_add_cases' {m n : ℕ} (j : Fin (m + n)) :
    (∃ v, j = Fin.castAdd n v) ∨ ∃ v, j = Fin.natAdd m v := by
  induction j using Fin.addCases with
  | left v => exact Or.inl ⟨v, rfl⟩
  | right v => exact Or.inr ⟨v, rfl⟩

theorem sum_pair_snd {k : ℕ} (f : Finset (Fin k) → Fin k → ℤ) (v : Fin k) :
    ∑ y : FMPair k, (if y.1.2 = v then f y.1.1 y.1.2 else 0) =
      ∑ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => v ∈ T), f T v := by
  rw [← Finset.sum_subtype (univ.filter (fun x : Finset (Fin k) × Fin k => x.2 ∈ x.1))
    (by simp) (fun x => if x.2 = v then f x.1 x.2 else 0)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · simp

theorem sum_pair_fst {k : ℕ} (f : Finset (Fin k) → Fin k → ℤ) (T : Finset (Fin k)) :
    ∑ y : FMPair k, (if y.1.1 = T then f y.1.1 y.1.2 else 0) = ∑ v ∈ T, f T v := by
  rw [← Finset.sum_subtype (univ.filter (fun x : Finset (Fin k) × Fin k => x.2 ∈ x.1))
    (by simp) (fun x => if x.1 = T then f x.1 x.2 else 0)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single T]
  · rw [← Finset.sum_filter]; simp
  · intro S _ hS; simp [hS]
  · simp

variable (I : FairMatchingInstance)

/-- The variable type of `fmInstance I`, with its dimensions unfolded. -/
abbrev CVar : Type := Fin (I.k + I.k) ⊕ (Fin I.nC × Fin (fmM I.k + I.k))

/-- Feasibility of `fmInstance I`, with all fields unfolded. -/
def CanonFeasible (x : CVar I → ℤ) : Prop :=
  (∀ v : Fin I.k, (∑ j, fmA0 I v j * x (.inl j)) +
      (∑ c, ∑ j, fmB I c v j * x (.inr (c, j))) = 0) ∧
  (∀ (c : Fin I.nC) (r : Fin (2 ^ I.k + I.k)), (∑ j, fmC I c r j * x (.inl j)) +
      (∑ j, fmD I c r j * x (.inr (c, j))) = fmBi I c r) ∧
  (∀ j, fmL I j ≤ x j ∧ x j ≤ fmU I j)

theorem feasible_iff_canon :
    (∃ x, FourBlockIP.FPT.Feasible (fmInstance I) x) ↔ ∃ x, CanonFeasible I x := Iff.rfl

/-- The `a`-variable of block `c` at the pair `y`. -/
noncomputable def xa (x : CVar I → ℤ) (c : Fin I.nC) (y : FMPair I.k) : ℤ :=
  x (.inr (c, Fin.castAdd I.k (fmPairEquiv I.k y)))

theorem sumA0 (x : CVar I → ℤ) (v : Fin I.k) :
    ∑ j, fmA0 I v j * x (.inl j) = - x (.inl (Fin.natAdd I.k v)) := by
  rw [Fin.sum_univ_add]; simp [fmA0, -Fin.natAdd_eq_addNat]

theorem sumQ (x : CVar I → ℤ) (c : Fin I.nC) (v : Fin I.k) :
    ∑ i : Fin (fmM I.k), (if ((fmPairEquiv I.k).symm i).1.2 = v then (1 : ℤ) else 0) *
        x (.inr (c, Fin.castAdd I.k i)) =
      ∑ y : FMPair I.k, if y.1.2 = v then xa I x c y else 0 := by
  refine Fintype.sum_equiv (fmPairEquiv I.k).symm _ _ (fun i => ?_)
  simp [xa]

theorem sumW (x : CVar I → ℤ) (c : Fin I.nC) (T : Finset (Fin I.k)) :
    ∑ i : Fin (fmM I.k), (if ((fmPairEquiv I.k).symm i).1.1 = T then (1 : ℤ) else 0) *
        x (.inr (c, Fin.castAdd I.k i)) =
      ∑ y : FMPair I.k, if y.1.1 = T then xa I x c y else 0 := by
  refine Fintype.sum_equiv (fmPairEquiv I.k).symm _ _ (fun i => ?_)
  simp [xa]

theorem sumB (x : CVar I → ℤ) (c : Fin I.nC) (v : Fin I.k) :
    ∑ j, fmB I c v j * x (.inr (c, j)) =
      ∑ y : FMPair I.k, if y.1.2 = v then xa I x c y else 0 := by
  rw [Fin.sum_univ_add, ← sumQ]; simp [fmB]

theorem sumC16 (x : CVar I → ℤ) (c : Fin I.nC) (r : Fin (2 ^ I.k)) :
    ∑ j, fmC I c (Fin.castAdd I.k r) j * x (.inl j) = 0 := by
  simp [fmC]

theorem sumC17 (x : CVar I → ℤ) (c : Fin I.nC) (v : Fin I.k) :
    ∑ j, fmC I c (Fin.natAdd (2 ^ I.k) v) j * x (.inl j) = - x (.inl (Fin.castAdd I.k v)) := by
  rw [Fin.sum_univ_add]; simp [fmC, -Fin.natAdd_eq_addNat]

theorem sumD16 (x : CVar I → ℤ) (c : Fin I.nC) (r : Fin (2 ^ I.k)) :
    ∑ j, fmD I c (Fin.castAdd I.k r) j * x (.inr (c, j)) =
      ∑ y : FMPair I.k, if y.1.1 = (fmSetEquiv I.k).symm r then xa I x c y else 0 := by
  rw [Fin.sum_univ_add, ← sumW]; simp [fmD]

theorem sumD17 (x : CVar I → ℤ) (c : Fin I.nC) (v : Fin I.k) :
    ∑ j, fmD I c (Fin.natAdd (2 ^ I.k) v) j * x (.inr (c, j)) =
      (∑ y : FMPair I.k, if y.1.2 = v then xa I x c y else 0) -
        x (.inr (c, Fin.natAdd (fmM I.k) v)) := by
  rw [Fin.sum_univ_add, ← sumQ]; simp [fmD, sub_eq_add_neg]

theorem bi16 (c : Fin I.nC) (r : Fin (2 ^ I.k)) :
    fmBi I c (Fin.castAdd I.k r) = fmN I c ((fmSetEquiv I.k).symm r) := by
  simp [fmBi]

theorem bi17 (c : Fin I.nC) (v : Fin I.k) : fmBi I c (Fin.natAdd (2 ^ I.k) v) = 0 := by
  simp [fmBi]

theorem l_alpha (v : Fin I.k) : fmL I (.inl (Fin.castAdd I.k v)) = 0 := by simp [fmL]

theorem u_alpha (v : Fin I.k) : fmU I (.inl (Fin.castAdd I.k v)) = I.nU := by simp [fmU]

theorem l_L (v : Fin I.k) : fmL I (.inl (Fin.natAdd I.k v)) = I.qMinus := by
  simp [fmL, -Fin.natAdd_eq_addNat]

theorem u_L (v : Fin I.k) : fmU I (.inl (Fin.natAdd I.k v)) = I.qPlus := by
  simp [fmU, -Fin.natAdd_eq_addNat]

theorem l_inr (c : Fin I.nC) (j : Fin (fmM I.k + I.k)) : fmL I (.inr (c, j)) = 0 := rfl

theorem u_a (c : Fin I.nC) (y : FMPair I.k) :
    fmU I (.inr (c, Fin.castAdd I.k (fmPairEquiv I.k y))) = fmN I c y.1.1 := by
  simp [fmU]

theorem u_sigma (c : Fin I.nC) (v : Fin I.k) :
    fmU I (.inr (c, Fin.natAdd (fmM I.k) v)) = I.ell := by
  simp [fmU]

theorem fmN_nonneg (c : Fin I.nC) (T : Finset (Fin I.k)) : 0 ≤ fmN I c T := by
  unfold fmN; positivity

/-- The block-IP vector built from `(a, L, α, σ)`. -/
noncomputable def mkX (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
    (σ : Fin I.nC → Fin I.k → ℤ) : CVar I → ℤ
  | .inl j => Fin.addCases (motive := fun _ => ℤ) α L j
  | .inr (c, j) => Fin.addCases (motive := fun _ => ℤ)
      (fun i => a c ((fmPairEquiv I.k).symm i).1.1 ((fmPairEquiv I.k).symm i).1.2) (σ c) j

section mk
variable (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
    (σ : Fin I.nC → Fin I.k → ℤ)

theorem mkX_alpha (v : Fin I.k) : mkX I a L α σ (.inl (Fin.castAdd I.k v)) = α v := by
  simp [mkX]

theorem mkX_L (v : Fin I.k) : mkX I a L α σ (.inl (Fin.natAdd I.k v)) = L v := by
  simp [mkX, -Fin.natAdd_eq_addNat]

theorem mkX_a (c : Fin I.nC) (y : FMPair I.k) :
    mkX I a L α σ (.inr (c, Fin.castAdd I.k (fmPairEquiv I.k y))) = a c y.1.1 y.1.2 := by
  simp [mkX]

theorem xa_mkX (c : Fin I.nC) (y : FMPair I.k) : xa I (mkX I a L α σ) c y = a c y.1.1 y.1.2 :=
  mkX_a I a L α σ c y

theorem mkX_sigma (c : Fin I.nC) (v : Fin I.k) :
    mkX I a L α σ (.inr (c, Fin.natAdd (fmM I.k) v)) = σ c v := by
  simp [mkX]

end mk

theorem feasible_iff (I : FairMatchingInstance) :
    (∃ x, FourBlockIP.FPT.Feasible (fmInstance I) x) ↔
    (∃ (a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ) (L α : Fin I.k → ℤ)
        (σ : Fin I.nC → Fin I.k → ℤ),
      (∀ v, ∑ c, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - L v = 0) ∧
      (∀ c T, ∑ v ∈ T, a c T v =
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
          - α v - σ c v = 0) ∧
      (∀ v, 0 ≤ α v ∧ α v ≤ (I.nU : ℤ)) ∧
      (∀ v, I.qMinus ≤ L v ∧ L v ≤ I.qPlus) ∧
      (∀ c T v, 0 ≤ a c T v ∧ a c T v ≤
          (((univ : Finset (Fin I.nU)).filter (fun u => I.col u = c ∧
              (univ : Finset (Fin I.k)).filter (fun v => I.adj u v = true) = T)).card : ℤ)) ∧
      (∀ c v, 0 ≤ σ c v ∧ σ c v ≤ (I.ell : ℤ))) := by
  rw [feasible_iff_canon]
  constructor
  · rintro ⟨x, h0, h1, h2⟩
    let a : Fin I.nC → Finset (Fin I.k) → Fin I.k → ℤ := fun c T v =>
      if h : v ∈ T then xa I x c ⟨(T, v), h⟩ else 0
    have ha : ∀ c (y : FMPair I.k), a c y.1.1 y.1.2 = xa I x c y := fun c y => dif_pos y.2
    have hQ : ∀ c v, ∑ T ∈ (univ : Finset (Finset (Fin I.k))).filter (fun T => v ∈ T), a c T v
        = ∑ y : FMPair I.k, if y.1.2 = v then xa I x c y else 0 := by
      intro c v
      rw [← sum_pair_snd (a c) v]
      exact Finset.sum_congr rfl fun y _ => by rw [ha]
    have hW : ∀ c T, ∑ v ∈ T, a c T v
        = ∑ y : FMPair I.k, if y.1.1 = T then xa I x c y else 0 := by
      intro c T
      rw [← sum_pair_fst (a c) T]
      exact Finset.sum_congr rfl fun y _ => by rw [ha]
    refine ⟨a, fun v => x (.inl (Fin.natAdd I.k v)), fun v => x (.inl (Fin.castAdd I.k v)),
      fun c v => x (.inr (c, Fin.natAdd (fmM I.k) v)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      have h := h0 v
      rw [sumA0] at h
      simp only [sumB] at h
      rw [Finset.sum_congr rfl (fun c _ => hQ c v)]
      linarith
    · intro c T
      have h := h1 c (Fin.castAdd I.k (fmSetEquiv I.k T))
      rw [sumC16, sumD16, bi16, zero_add] at h
      simp only [Equiv.symm_apply_apply] at h
      rw [hW]
      exact h
    · intro c v
      have h := h1 c (Fin.natAdd (2 ^ I.k) v)
      rw [sumC17, sumD17, bi17] at h
      rw [hQ]
      linarith
    · intro v
      have h := h2 (.inl (Fin.castAdd I.k v))
      rw [l_alpha, u_alpha] at h
      exact h
    · intro v
      have h := h2 (.inl (Fin.natAdd I.k v))
      rw [l_L, u_L] at h
      exact h
    · intro c T v
      by_cases hv : v ∈ T
      · have h := h2 (.inr (c, Fin.castAdd I.k (fmPairEquiv I.k ⟨(T, v), hv⟩)))
        rw [l_inr, u_a] at h
        simp only [a, dif_pos hv]
        exact h
      · simp only [a, dif_neg hv]
        exact ⟨le_rfl, fmN_nonneg I c T⟩
    · intro c v
      have h := h2 (.inr (c, Fin.natAdd (fmM I.k) v))
      rw [l_inr, u_sigma] at h
      exact h
  · rintro ⟨a, L, α, σ, h15, h16, h17, hα, hL, ha, hσ⟩
    refine ⟨mkX I a L α σ, ?_, ?_, ?_⟩
    · intro v
      rw [sumA0, mkX_L]
      simp only [sumB, xa_mkX]
      rw [Finset.sum_congr rfl (fun c _ => sum_pair_snd (a c) v)]
      linarith [h15 v]
    · intro c r
      rcases fin_add_cases' (m := 2 ^ I.k) (n := I.k) r with ⟨r, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨T, rfl⟩ := (fmSetEquiv I.k).surjective r
        rw [sumC16, sumD16, bi16]
        simp only [Equiv.symm_apply_apply, xa_mkX]
        rw [sum_pair_fst, zero_add]
        exact h16 c T
      · rw [sumC17, sumD17, bi17, mkX_alpha, mkX_sigma]
        simp only [xa_mkX]
        rw [sum_pair_snd]
        linarith [h17 c v]
    · rintro (j | ⟨c, j⟩)
      · rcases fin_add_cases' (m := I.k) (n := I.k) j with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · rw [l_alpha, u_alpha, mkX_alpha]; exact hα v
        · rw [l_L, u_L, mkX_L]; exact hL v
      · rcases fin_add_cases' (m := fmM I.k) (n := I.k) j with ⟨i, rfl⟩ | ⟨v, rfl⟩
        · obtain ⟨y, rfl⟩ := (fmPairEquiv I.k).surjective i
          rw [l_inr, u_a, mkX_a]; exact ha c y.1.1 y.1.2
        · rw [l_inr, u_sigma, mkX_sigma]; exact hσ c v

end FourBlockIP.FPT.Supplement.FMBAux

open Finset

theorem FourBlockIP.FPT.Supplement.BDAux.card_mem_sets (k : ℕ) (v : Fin k) :
    ((univ : Finset (Finset (Fin k))).filter (fun T => v ∈ T)).card = 2 ^ (k - 1) := by
  have h : ((univ : Finset (Finset (Fin k))).filter (fun T => v ∈ T)) =
      ((univ.erase v).powerset).image (insert v) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hv
      refine ⟨T.erase v, fun x hx => ?_, insert_erase hv⟩
      simp only [mem_erase] at hx ⊢; exact ⟨hx.1, mem_univ _⟩
    · rintro ⟨S, _, rfl⟩; exact mem_insert_self _ _
  rw [h, card_image_of_injOn, card_powerset, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  intro S hS S' hS' e
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hS'
  have h1 : v ∉ S := fun hv => by simpa using hS hv
  have h2 : v ∉ S' := fun hv => by simpa using hS' hv
  simpa [erase_insert h1, erase_insert h2] using congrArg (fun X => X.erase v) e

theorem FourBlockIP.FPT.Supplement.BDAux.pairs (k : ℕ) :
    ((univ : Finset (Finset (Fin k) × Fin k)).filter (fun Tv => Tv.2 ∈ Tv.1)).card =
      k * 2 ^ (k - 1) := by
  rw [card_filter, Fintype.sum_prod_type_right]
  simp only [← card_filter, FourBlockIP.FPT.Supplement.BDAux.card_mem_sets, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
open Finset in

open FourBlockIP.FPT FourBlockIP.FPT.Supplement in
theorem solution (I : FairMatchingInstance) :
    (fmInstance I).n = I.nC ∧ (fmInstance I).p = 2 * I.k ∧ (fmInstance I).r = I.k ∧
      (fmInstance I).s = 2 ^ I.k + I.k ∧ (fmInstance I).t = I.k * 2 ^ (I.k - 1) + I.k ∧
      (fmInstance I).delta = 1 ∧
      ((∃ x, FourBlockIP.FPT.Feasible (fmInstance I) x) ↔ I.IsYes) := by
  refine ⟨rfl, by show I.k + I.k = 2 * I.k; omega, rfl, rfl, ?_, rfl, ?_⟩
  · show Fintype.card (FMPair I.k) + I.k = I.k * 2 ^ (I.k - 1) + I.k
    rw [Fintype.card_subtype, FourBlockIP.FPT.Supplement.BDAux.pairs]
  · exact (FourBlockIP.FPT.Supplement.FMBAux.feasible_iff I).trans
      (FourBlockIP.FPT.Supplement.IPFAux.main I)
