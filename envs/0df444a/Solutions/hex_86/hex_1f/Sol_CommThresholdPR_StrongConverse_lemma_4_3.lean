-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:39:36.253003+00:00
-- url     : https://prove2.me/submissions/82b4a573-6a59-4ca9-954d-ce4cd99be5cd

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Theorems.hex_88.hex_c2.Thm_CommThresholdPR_StrongConverse_lemma_4_2
import Theorems.hex_75.hex_5a.Thm_CommThresholdPR_StrongConverse_proposition_2_5

-- ===== inlined module L43 =====

/-! # CT.L43 — milestone `lemma_4_3` (local name `ct_lemma_4_3`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse
/-! ## Generic finite-entropy tools (fork L43) -/
section L43Generic

/-- Cross entropy `-∑ p log r` (bits). -/
def l43CE {Ω : Type} [Fintype Ω] (p r : PMF Ω) : ℝ :=
  -∑ z, (p z).toReal * Real.logb 2 (r z).toReal

theorem l43_entropy_id {Ω : Type} [Fintype Ω] (p : PMF Ω) :
    entropy p (fun z => z) = -∑ z, (p z).toReal * Real.logb 2 (p z).toReal := by
  unfold entropy
  rw [show (fun z : Ω => z) = id from rfl, PMF.map_id]

theorem l43_toReal_ne_zero {Ω : Type} (p : PMF Ω) (z : Ω) (h : p z ≠ 0) : (p z).toReal ≠ 0 :=
  ENNReal.toReal_ne_zero.2 ⟨h, PMF.apply_ne_top p z⟩

theorem l43_divSum_eq {Ω : Type} [Fintype Ω] (q r : PMF Ω) (h : ∀ z, r z = 0 → q z = 0) :
    divSum q r = l43CE q r - entropy q (fun z => z) := by
  rw [l43_entropy_id]; unfold divSum l43CE
  rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hq : q z = 0
  · simp [hq]
  · have hr : r z ≠ 0 := fun h' => hq (h z h')
    rw [Real.logb_div (l43_toReal_ne_zero q z hq) (l43_toReal_ne_zero r z hr)]; ring

theorem l43_CE_map {Ω Z : Type} [Fintype Ω] [Fintype Z] (Q : PMF Ω) (f : Ω → Z) (r : PMF Z) :
    l43CE (Q.map f) r = -∑ ω, (Q ω).toReal * Real.logb 2 (r (f ω)).toReal := by
  classical
  unfold l43CE; congr 1
  simp_rw [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem l43_entropy_le_CE {Ω : Type} [Fintype Ω] (q r : PMF Ω) (h : ∀ z, r z = 0 → q z = 0) :
    entropy q (fun z => z) ≤ l43CE q r := by
  have := divSum_nonneg q r h
  rw [l43_divSum_eq q r h] at this; linarith

/-- Uniform mixture over coordinates with the index recorded. -/
def l43Mix {Ω : Type} (Q : PMF Ω) (n : ℕ) (hn : 0 < n) : PMF (Fin n × Ω) :=
  (Extraction.uniformIndex n hn).bind fun i => Q.map fun ω => (i, ω)

theorem l43_uniform_toReal (n : ℕ) (hn : 0 < n) (i : Fin n) :
    ((Extraction.uniformIndex n hn) i).toReal = 1 / n := by
  simp [Extraction.uniformIndex, PMF.uniformOfFintype_apply]

theorem l43_mix_map {Ω Z : Type} (Q : PMF Ω) (n : ℕ) (hn : 0 < n) (φ : Fin n × Ω → Z) :
    (l43Mix Q n hn).map φ = (Extraction.uniformIndex n hn).bind
      (fun i => Q.map (fun ω => φ (i, ω))) := by
  unfold l43Mix; rw [PMF.map_bind]; congr 1; funext i; rw [PMF.map_comp]; rfl

theorem l43_mix_map_toReal {Ω Z : Type} [Fintype Z] (Q : PMF Ω) (n : ℕ) (hn : 0 < n) (φ : Fin n × Ω → Z)
    (c : Z) : (((l43Mix Q n hn).map φ) c).toReal =
      (1 / n) * ∑ i, ((Q.map (fun ω => φ (i, ω))) c).toReal := by
  rw [l43_mix_map, bind_apply_toReal, Finset.mul_sum]
  simp_rw [l43_uniform_toReal]

theorem l43_mix_prob {Ω Z : Type} [Fintype Ω] [Fintype Z] (Q : PMF Ω) (n : ℕ) (hn : 0 < n)
    (φ : Fin n × Ω → Z) (E : Z → Prop) :
    prob ((l43Mix Q n hn).map φ) E = (1 / n) * ∑ i, prob Q (fun ω => E (φ (i, ω))) := by
  rw [l43_mix_map, prob_bind, Finset.mul_sum]
  simp_rw [l43_uniform_toReal, prob_map]

theorem l43_entropy_mix {Ω : Type} [Fintype Ω] {n : ℕ} {K : Fin n → Type}
    [∀ i, Fintype (K i)] (Q : PMF Ω) (hn : 0 < n) (G : (i : Fin n) → Ω → K i) :
    entropy (l43Mix Q n hn) (fun iw => (⟨iw.1, G iw.1 iw.2⟩ : Σ i, K i)) =
      Real.logb 2 n + (1 / n) * ∑ i, entropy Q (G i) := by
  classical
  have hmass : ∀ (j : Fin n) (k : K j),
      (((l43Mix Q n hn).map (fun iw => (⟨iw.1, G iw.1 iw.2⟩ : Σ i, K i))) ⟨j, k⟩).toReal =
        (1 / n) * ((Q.map (G j)) k).toReal := by
    intro j k
    rw [l43_mix_map_toReal]; congr 1
    rw [Finset.sum_eq_single j]
    · simp only [map_apply_toReal]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp
    · intro i _ hij
      simp only [map_apply_toReal]
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp [hij]
    · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold entropy
  rw [Fintype.sum_sigma]
  simp_rw [hmass]
  have key : ∀ j : Fin n, ∑ k : K j, (1 / (n : ℝ)) * ((Q.map (G j)) k).toReal *
      Real.logb 2 ((1 / n) * ((Q.map (G j)) k).toReal) =
      (1 / n) * (Real.logb 2 (1 / n) + ∑ k : K j, ((Q.map (G j)) k).toReal *
        Real.logb 2 ((Q.map (G j)) k).toReal) := by
    intro j
    have hsum := pmf_sum_toReal (Q.map (G j))
    have : ∀ k : K j, (1 / (n : ℝ)) * ((Q.map (G j)) k).toReal *
        Real.logb 2 ((1 / n) * ((Q.map (G j)) k).toReal) =
        (1 / n) * (Real.logb 2 (1 / n) * ((Q.map (G j)) k).toReal +
          ((Q.map (G j)) k).toReal * Real.logb 2 ((Q.map (G j)) k).toReal) := by
      intro k
      by_cases hk : ((Q.map (G j)) k).toReal = 0
      · rw [hk]; simp
      · rw [Real.logb_mul (by positivity) hk]; ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum, mul_one]
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [one_div, Real.logb_inv]
  rw [Finset.sum_neg_distrib]; field_simp; ring

end L43Generic

section L43Chain

theorem l43_condEntropy_congr {Ω Z W W' : Type} [Fintype Z] [Fintype W] [Fintype W']
    (p : PMF Ω) (f : Ω → Z) (w : Ω → W) (w' : Ω → W') (φ : W → W') (ψ : W' → W)
    (h1 : ∀ ω ∈ p.support, w' ω = φ (w ω)) (h2 : ∀ ω ∈ p.support, w ω = ψ (w' ω)) :
    condEntropy p f w' = condEntropy p f w := by
  unfold condEntropy
  rw [entropy_congr_ae p (fun ω => (f ω, w ω)) (fun ω => (f ω, w' ω))
      (fun zw => (zw.1, φ zw.2)) (fun zw => (zw.1, ψ zw.2))
      (fun ω hω => by simp [h1 ω hω]) (fun ω hω => by simp [← h2 ω hω]),
    entropy_congr_ae p w w' φ ψ h1 h2]

/-- Masked tuple: coordinates of rank `< k` revealed. -/
def l43Mask {Ω Z : Type} {n : ℕ} (ρ : Fin n → ℕ) (f : Fin n → Ω → Z) (k : ℕ) (ω : Ω) :
    Fin n → Option Z :=
  fun j => if ρ j < k then some (f j ω) else none

theorem l43_chain_aux {Ω Z W : Type} [Fintype Z] [Fintype W] {n : ℕ} (Q : PMF Ω)
    (ρ : Fin n → ℕ) (hρ : Function.Injective ρ) (f : Fin n → Ω → Z) (C : Ω → W) (k : ℕ) :
    entropy Q (fun ω => (l43Mask ρ f k ω, C ω)) = entropy Q C +
      ∑ i ∈ Finset.univ.filter (fun i => ρ i < k),
        condEntropy Q (f i) (fun ω => (C ω, l43Mask ρ f (ρ i) ω)) := by
  classical
  induction k with
  | zero =>
    have h0 : Finset.univ.filter (fun i => ρ i < 0) = ∅ := by ext; simp
    rw [h0, Finset.sum_empty, add_zero]
    exact entropy_congr_ae Q C (fun ω => (l43Mask ρ f 0 ω, C ω))
      (fun c => (((fun _ => none) : Fin n → Option Z), c)) (fun mc => mc.2)
      (fun ω _ => by simp only [Prod.mk.injEq, and_true]; funext j; simp [l43Mask]) (fun ω _ => rfl)
  | succ k ih =>
    by_cases hex : ∃ i, ρ i = k
    · obtain ⟨i, hi⟩ := hex
      have : Nonempty Z := ⟨f i Q.support_nonempty.some⟩
      have hfilt : Finset.univ.filter (fun j => ρ j < k + 1) =
          insert i (Finset.univ.filter (fun j => ρ j < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact Or.inr h
          · exact Or.inl (hρ (h.trans hi.symm))
        · rintro (rfl | h) <;> omega
      have hnot : i ∉ Finset.univ.filter (fun j => ρ j < k) := by simp [hi]
      rw [hfilt, Finset.sum_insert hnot, hi]
      have hcongr : entropy Q (fun ω => (l43Mask ρ f (k + 1) ω, C ω)) =
          entropy Q (fun ω => (f i ω, (C ω, l43Mask ρ f k ω))) := by
        refine entropy_congr_ae Q _ _
          (fun zcm => ((fun j => if j = i then some zcm.1 else zcm.2.2 j), zcm.2.1))
          (fun mc => (((mc.1 i).getD (Classical.arbitrary Z)),
            (mc.2, fun j => if j = i then none else mc.1 j))) ?_ ?_
        · intro ω _
          simp only [Prod.mk.injEq, and_true]
          funext j
          by_cases hj : j = i
          · subst hj; simp [l43Mask, hi]
          · have : ρ j ≠ k := fun h => hj (hρ (h.trans hi.symm))
            simp only [l43Mask, hj, if_false]
            by_cases h : ρ j < k
            · simp [h, Nat.lt_succ_of_lt h]
            · have : ¬ ρ j < k + 1 := by omega
              simp [h, this]
        · intro ω _
          simp only [Prod.mk.injEq, true_and]
          refine ⟨by simp [l43Mask, hi], ?_⟩
          funext j
          by_cases hj : j = i
          · subst hj; simp [l43Mask, hi]
          · have : ρ j ≠ k := fun h => hj (hρ (h.trans hi.symm))
            simp only [l43Mask, hj, if_false]
            by_cases h : ρ j < k
            · simp [h, Nat.lt_succ_of_lt h]
            · have : ¬ ρ j < k + 1 := by omega
              simp [h, this]
      rw [hcongr]
      have hpair : entropy Q (fun ω => (f i ω, (C ω, l43Mask ρ f k ω))) =
          entropy Q (fun ω => (C ω, l43Mask ρ f k ω)) +
            condEntropy Q (f i) (fun ω => (C ω, l43Mask ρ f k ω)) := by
        unfold condEntropy; ring
      rw [hpair, entropy_pair_comm Q C (l43Mask ρ f k), ih]; ring
    · push Not at hex
      have hfilt : Finset.univ.filter (fun j => ρ j < k + 1) =
          Finset.univ.filter (fun j => ρ j < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hex j; omega
      have hm : l43Mask ρ f (k + 1) = l43Mask ρ f k := by
        funext ω j; simp only [l43Mask]
        have := hex j
        by_cases h : ρ j < k
        · simp [h, Nat.lt_succ_of_lt h]
        · have : ¬ ρ j < k + 1 := by omega
          simp [h, this]
      rw [hfilt, hm, ih]

/-- Chain rule along an injective ranking of the coordinates. -/
theorem l43_chain {Ω Z W : Type} [Fintype Z] [Fintype W] {n : ℕ} (Q : PMF Ω)
    (ρ : Fin n → ℕ) (hρ : Function.Injective ρ) (f : Fin n → Ω → Z) (C : Ω → W) :
    condEntropy Q (fun ω j => f j ω) C =
      ∑ i, condEntropy Q (f i) (fun ω => (C ω, l43Mask ρ f (ρ i) ω)) := by
  classical
  set K := Finset.univ.sup ρ + 1 with hK
  have hall : ∀ j, ρ j < K := fun j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := ρ) (Finset.mem_univ j))
  have h := l43_chain_aux Q ρ hρ f C K
  have hfilt : Finset.univ.filter (fun i => ρ i < K) = Finset.univ := by
    ext j; simp [hall j]
  rw [hfilt] at h
  have hc : entropy Q (fun ω => (l43Mask ρ f K ω, C ω)) =
      entropy Q (fun ω => ((fun j => f j ω), C ω)) := by
    have : ∀ j, Nonempty Z := fun j => ⟨f j Q.support_nonempty.some⟩
    refine entropy_congr_ae Q _ _ (fun zc => ((fun j => some (zc.1 j)), zc.2))
      (fun mc => ((fun j => (mc.1 j).getD (f j Q.support_nonempty.some)), mc.2)) ?_ ?_
    · intro ω _
      simp only [Prod.mk.injEq, and_true]
      funext j; unfold l43Mask; simp [hall j]
    · intro ω _
      simp only [Prod.mk.injEq, and_true]
      funext j; unfold l43Mask; simp [hall j]
  unfold condEntropy at *
  rw [← hc, h]; ring

theorem l43_entropy_subadd {Ω Z : Type} [Fintype Z] {n : ℕ} (Q : PMF Ω) (f : Fin n → Ω → Z) :
    entropy Q (fun ω j => f j ω) ≤ ∑ i, entropy Q (f i) := by
  have h := l43_chain Q (fun j => j.val) Fin.val_injective f (fun _ => ())
  have h0 : condEntropy Q (fun ω j => f j ω) (fun _ => ()) = entropy Q (fun ω j => f j ω) := by
    unfold condEntropy
    rw [entropy_const, sub_zero]
    exact entropy_congr_ae Q _ _ (fun z => (z, ())) (fun zu => zu.1) (fun _ _ => rfl)
      (fun _ _ => rfl)
  rw [← h0, h]
  exact Finset.sum_le_sum fun i _ => condEntropy_le_entropy _ _ _

/-- Data processing for cmi in its second argument. -/
theorem l43_cmi_le_of_ae {Ω X Y Y' Z : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (y' : Ω → Y') (z : Ω → Z) (φ : Y' → Y)
    (h : ∀ ω ∈ p.support, y ω = φ (y' ω)) : cmi p x y z ≤ cmi p x y' z := by
  have h1 := cmi_chain p x y y' z
  have h2 := cmi_chain p x y' y z
  have h3 : cmi p x y (fun ω => (z ω, y' ω)) = 0 :=
    cmi_eq_zero_of_ae_right p x y _ (fun zy => φ zy.2) (fun ω hω => h ω hω)
  have h4 : cmi p x (fun ω => (y ω, y' ω)) z = cmi p x (fun ω => (y' ω, y ω)) z :=
    cmi_congr_ae p x (fun ω => (y' ω, y ω)) z x (fun ω => (y ω, y' ω)) z id id
      (fun a => (a.2, a.1)) (fun a => (a.2, a.1)) id id (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have h5 := cmi_nonneg p x y' (fun ω => (z ω, y ω))
  linarith

theorem l43_condEntropy_eq_entropy_sub {Ω Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω)
    (f : Ω → Z) (w : Ω → W) :
    condEntropy p f w = entropy p (fun ω => (f ω, w ω)) - entropy p w := rfl

end L43Chain


section L43Trees
variable {X Y A B : Type}

theorem l43_iidPairs_apply [Fintype X] [Fintype Y] (μ : PMF (X × Y)) :
    ∀ (n : ℕ) (w : Fin n → X × Y), iidPairs μ n w = ∏ i, μ (w i)
  | 0, w => by
    have : w = fun i => Fin.elim0 i := funext fun i => i.elim0
    subst this; simp [iidPairs]
  | n + 1, w => by
    classical
    rw [iidPairs, PMF.bind_apply, tsum_fintype, Fin.prod_univ_castSucc,
      Finset.sum_eq_single (Fin.init w)]
    · rw [l43_iidPairs_apply μ n, PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single (w (Fin.last n))]
      · simp only [Fin.snoc_init_self, if_true]; rfl
      · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h, Fin.snoc_last]
      · simp
    · intro w' _ hw'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
      intro b _; rw [if_neg]; intro h; apply hw'; rw [h, Fin.init_snoc]
    · simp

theorem l43_inputPower_apply [Fintype X] [Fintype Y] (μ : PMF (X × Y)) (n : ℕ)
    (z : (Fin n → X) × (Fin n → Y)) : inputPower μ n z = ∏ i, μ (z.1 i, z.2 i) := by
  classical
  rw [inputPower, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single (fun i => (z.1 i, z.2 i))]
  · simp [l43_iidPairs_apply]
  · intro w _ hw; rw [if_neg]; intro h; apply hw; funext i; rw [h]
  · simp

def l43OutA : DecisionTree X Y A B → X → List Bool → A
  | .leaf a _, x, _ => a x
  | .alice _ l _, x, [] => l43OutA l x []
  | .alice _ l r, x, v :: t => if v then l43OutA r x t else l43OutA l x t
  | .bob _ l _, x, [] => l43OutA l x []
  | .bob _ l r, x, v :: t => if v then l43OutA r x t else l43OutA l x t

def l43OutB : DecisionTree X Y A B → Y → List Bool → B
  | .leaf _ b, y, _ => b y
  | .alice _ l _, y, [] => l43OutB l y []
  | .alice _ l r, y, v :: t => if v then l43OutB r y t else l43OutB l y t
  | .bob _ l _, y, [] => l43OutB l y []
  | .bob _ l r, y, v :: t => if v then l43OutB r y t else l43OutB l y t

theorem l43_outA (t : DecisionTree X Y A B) (x : X) (y : Y) :
    (t.run x y).2.1 = l43OutA t x (t.run x y).1 := by
  induction t with
  | leaf a b => rfl
  | alice f l r ihl ihr =>
    simp only [DecisionTree.run]
    cases f x <;> simp [l43OutA, ihl, ihr]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.run]
    cases f y <;> simp [l43OutA, ihl, ihr]

theorem l43_outB (t : DecisionTree X Y A B) (x : X) (y : Y) :
    (t.run x y).2.2 = l43OutB t y (t.run x y).1 := by
  induction t with
  | leaf a b => rfl
  | alice f l r ihl ihr =>
    simp only [DecisionTree.run]
    cases f x <;> simp [l43OutB, ihl, ihr]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.run]
    cases f y <;> simp [l43OutB, ihl, ihr]

theorem l43_length_le (t : DecisionTree X Y A B) (x : X) (y : Y) :
    (t.run x y).1.length ≤ t.randomize.height := by
  induction t with
  | leaf a b => simp [DecisionTree.run]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases f x <;> simp <;> omega
  | bob f l r ihl ihr =>
    simp only [DecisionTree.run, DecisionTree.randomize, BinaryTree.height]
    cases f y <;> simp <;> omega

theorem l43_recover (l : List Bool) (N : ℕ) (h : l.length ≤ N) :
    (List.ofFn (fun i : Fin (N + 1) => l[i.val]?)).filterMap id = l := by
  induction l generalizing N with
  | nil =>
    rw [List.filterMap_eq_nil_iff]; intro a ha
    simp at ha; rcases ha with h | ⟨_, h⟩ <;> simp [h]
  | cons a l ih =>
    cases N with
    | zero => simp at h
    | succ M =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
        List.filterMap_cons, id]
      congr 1; exact ih M (by simp at h; omega)

def l43Code {C : Type} (v : C) : List C → List Bool
  | [] => []
  | c :: cs => by classical exact if v = c then [true] else false :: l43Code v cs

theorem l43_sendAlice_run {C : Type} [Nonempty C] (p : X → C) (k0 : DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) :
    (DecisionTree.sendAliceList p (fun _ => k0) L).run x y =
      (l43Code (p x) L ++ (k0.run x y).1, (k0.run x y).2) := by
  induction L with
  | nil => simp [DecisionTree.sendAliceList, l43Code]
  | cons c cs ih =>
    simp only [DecisionTree.sendAliceList, DecisionTree.run]
    by_cases h : p x = c
    · simp [h, l43Code]
    · simp [h, l43Code, ih]

theorem l43_sendBob_run {C : Type} [Nonempty C] (p : Y → C) (k0 : DecisionTree X Y A B)
    (L : List C) (x : X) (y : Y) :
    (DecisionTree.sendBobList p (fun _ => k0) L).run x y =
      (l43Code (p y) L ++ (k0.run x y).1, (k0.run x y).2) := by
  induction L with
  | nil => simp [DecisionTree.sendBobList, l43Code]
  | cons c cs ih =>
    simp only [DecisionTree.sendBobList, DecisionTree.run]
    by_cases h : p y = c
    · simp [h, l43Code]
    · simp [h, l43Code, ih]

end L43Trees


section L43Append
variable {X Y A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def l43List {n : ℕ} (S : Finset (Fin n)) (C : Type) [Fintype C] : List (↥S → C) := by
  classical exact (Finset.univ : Finset (↥S → C)).toList

theorem l43_append_run {n : ℕ} (S : Finset (Fin n))
    (t : DecisionTree X Y (Fin n → A) (Fin n → B)) (x : X) (y : Y) :
    (t.appendSelected S).run x y =
      ((t.run x y).1 ++ l43Code (fun i : S => (t.run x y).2.1 i) (l43List S A) ++
        l43Code (fun i : S => (t.run x y).2.2 i) (l43List S B), (t.run x y).2) := by
  induction t with
  | leaf a b =>
    simp only [DecisionTree.appendSelected]
    rw [l43_sendAlice_run, l43_sendBob_run]
    simp [DecisionTree.run, l43List]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f x <;> simp [ihl, ihr]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.appendSelected, DecisionTree.run]
    cases f y <;> simp [ihl, ihr]

end L43Append


section L43Transcript
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- Padded transcript of the original tree. -/
def l43Pad {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    e.tree.randomize.Trace := fun i => (e.tree.run z.1 z.2).1[i.val]?

def l43AS {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) : ↥e.selected → A :=
  fun i => e.outputA z i

def l43BS {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) : ↥e.selected → B :=
  fun i => e.outputB z i

def l43Rec {n : ℕ} (e : Extraction X Y A B n) (pd : e.tree.randomize.Trace) : List Bool :=
  (List.ofFn pd).filterMap id

theorem l43_rec_pad {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    l43Rec e (l43Pad e z) = (e.tree.run z.1 z.2).1 :=
  l43_recover _ _ (l43_length_le e.tree z.1 z.2)

theorem l43_trace_eq {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    e.trace z = fun j => (l43Rec e (l43Pad e z) ++ l43Code (l43AS e z) (l43List e.selected A) ++
      l43Code (l43BS e z) (l43List e.selected B))[j.val]? := by
  rw [l43_rec_pad]; unfold Extraction.trace Extraction.augmented
  rw [l43_append_run]; rfl

theorem l43_BS_eq {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    l43BS e z = fun i : ↥e.selected => l43OutB e.tree z.2 (l43Rec e (l43Pad e z)) i := by
  rw [l43_rec_pad]; unfold l43BS Extraction.outputB; rw [l43_outB e.tree z.1 z.2]

theorem l43_AS_eq {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    l43AS e z = fun i : ↥e.selected => l43OutA e.tree z.1 (l43Rec e (l43Pad e z)) i := by
  rw [l43_rec_pad]; unfold l43AS Extraction.outputA; rw [l43_outA e.tree z.1 z.2]

theorem l43_logb_card_fun {n : ℕ} (S : Finset (Fin n)) (C : Type) [Fintype C] :
    Real.logb 2 (Fintype.card (↥S → C)) = S.card * Real.logb 2 (Fintype.card C) := by
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.logb_pow]

theorem l43_logOutput :
    logOutput A B = Real.logb 2 (Fintype.card A) + Real.logb 2 (Fintype.card B) := by
  unfold logOutput
  rw [Nat.cast_mul, Real.logb_mul (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]

theorem l43_transcript {n : ℕ} (e : Extraction X Y A B n) (Q : PMF (Extraction.Inputs X Y n)) :
    cmi Q Prod.fst e.trace Prod.snd + cmi Q Prod.snd e.trace Prod.fst ≤
      cmi Q Prod.fst (l43Pad e) Prod.snd + cmi Q Prod.snd (l43Pad e) Prod.fst +
        e.selected.card * logOutput A B := by
  set S := e.selected
  let Φ : e.tree.randomize.Trace × ((↥S → A) × (↥S → B)) → e.AugTrace := fun w =>
    fun j => (l43Rec e w.1 ++ l43Code w.2.1 (l43List S A) ++ l43Code w.2.2 (l43List S B))[j.val]?
  -- X side
  have hX1 : cmi Q Prod.fst e.trace Prod.snd ≤
      cmi Q Prod.fst (fun z => (l43Pad e z, (l43BS e z, l43AS e z))) Prod.snd :=
    l43_cmi_le_of_ae Q _ _ _ _ (fun w => Φ (w.1, (w.2.2, w.2.1)))
      (fun z _ => l43_trace_eq e z)
  have hX2 := cmi_chain Q Prod.fst (l43Pad e) (fun z => (l43BS e z, l43AS e z)) Prod.snd
  have hX3 := cmi_chain Q Prod.fst (l43BS e) (l43AS e) (fun z => (z.2, l43Pad e z))
  have hX4 : cmi Q Prod.fst (l43BS e) (fun z => (z.2, l43Pad e z)) = 0 :=
    cmi_eq_zero_of_ae_right Q _ _ _ (fun w (i : ↥e.selected) => l43OutB e.tree w.1 (l43Rec e w.2) i)
      (fun z _ => l43_BS_eq e z)
  have hX5 := cmi_le_entropy_right Q Prod.fst (l43AS e)
    (fun z => ((z.2, l43Pad e z), l43BS e z))
  have hX6 := entropy_le_logb_card Q (l43AS e)
  -- Y side
  have hY1 : cmi Q Prod.snd e.trace Prod.fst ≤
      cmi Q Prod.snd (fun z => (l43Pad e z, (l43AS e z, l43BS e z))) Prod.fst :=
    l43_cmi_le_of_ae Q _ _ _ _ Φ (fun z _ => l43_trace_eq e z)
  have hY2 := cmi_chain Q Prod.snd (l43Pad e) (fun z => (l43AS e z, l43BS e z)) Prod.fst
  have hY3 := cmi_chain Q Prod.snd (l43AS e) (l43BS e) (fun z => (z.1, l43Pad e z))
  have hY4 : cmi Q Prod.snd (l43AS e) (fun z => (z.1, l43Pad e z)) = 0 :=
    cmi_eq_zero_of_ae_right Q _ _ _ (fun w (i : ↥e.selected) => l43OutA e.tree w.1 (l43Rec e w.2) i)
      (fun z _ => l43_AS_eq e z)
  have hY5 := cmi_le_entropy_right Q Prod.snd (l43BS e)
    (fun z => ((z.1, l43Pad e z), l43AS e z))
  have hY6 := entropy_le_logb_card Q (l43BS e)
  rw [l43_logb_card_fun] at hX6 hY6
  rw [l43_logOutput]
  linarith

end L43Transcript


section L43StepA

theorem l43_eq_zero_of_toReal {Ω : Type} (p : PMF Ω) (z : Ω) (h : (p z).toReal = 0) :
    p z = 0 := by
  rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
  · exact h
  · exact absurd h (PMF.apply_ne_top p z)

theorem l43_CE_mix {Ω Z : Type} [Fintype Ω] [Fintype Z] {n : ℕ} (hn : 0 < n) (Q : PMF Ω)
    (φ : Fin n × Ω → Z) (r : PMF Z) :
    l43CE ((l43Mix Q n hn).map φ) r = (1 / n) * ∑ i, l43CE (Q.map (fun ω => φ (i, ω))) r := by
  unfold l43CE
  simp_rw [l43_mix_map_toReal]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring

theorem l43_sumCE {Ω Xa Yb : Type} [Fintype Ω] [Fintype Xa] [Fintype Yb] {n : ℕ}
    (Q P : PMF Ω) (ν : PMF (Xa × Yb)) (a : Fin n → Ω → Xa) (b : Fin n → Ω → Yb)
    (hP : ∀ ω, Q ω ≠ 0 → (P ω).toReal = ∏ i, (ν (a i ω, b i ω)).toReal)
    (hpos : ∀ ω, Q ω ≠ 0 → ∀ i, ν (a i ω, b i ω) ≠ 0) :
    ∑ i, l43CE (Q.map (fun ω => (a i ω, b i ω))) ν = l43CE Q P := by
  simp_rw [l43_CE_map]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  unfold l43CE; congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hq : Q ω = 0
  · simp [hq]
  · rw [← Finset.mul_sum, hP ω hq, Real.logb_prod]
    intro i _; exact l43_toReal_ne_zero _ _ (hpos ω hq i)

theorem l43_entropy_eq_pairs {Ω Xa Yb : Type} [Fintype Ω] [Fintype Xa] [Fintype Yb] {n : ℕ}
    (Q : PMF Ω) (a : Fin n → Ω → Xa) (b : Fin n → Ω → Yb)
    (hinj : ∀ ω ω', (∀ i, a i ω = a i ω') → (∀ i, b i ω = b i ω') → ω = ω') :
    entropy Q (fun z => z) = entropy Q (fun ω => ((fun i => a i ω), (fun i => b i ω))) := by
  symm
  exact entropy_comp_inj Q (fun z => z) (fun ω => ((fun i => a i ω), (fun i => b i ω)))
    (fun ω ω' h => hinj ω ω' (fun i => congrFun (congrArg Prod.fst h) i)
      (fun i => congrFun (congrArg Prod.snd h) i))

theorem l43_entropy_eq_tuple {Ω Xa Yb : Type} [Fintype Ω] [Fintype Xa] [Fintype Yb] {n : ℕ}
    (Q : PMF Ω) (a : Fin n → Ω → Xa) (b : Fin n → Ω → Yb)
    (hinj : ∀ ω ω', (∀ i, a i ω = a i ω') → (∀ i, b i ω = b i ω') → ω = ω') :
    entropy Q (fun z => z) = entropy Q (fun ω i => (a i ω, b i ω)) := by
  symm
  exact entropy_comp_inj Q (fun z => z) (fun ω i => (a i ω, b i ω))
    (fun ω ω' h => hinj ω ω' (fun i => congrArg Prod.fst (congrFun h i))
      (fun i => congrArg Prod.snd (congrFun h i)))

/-- Superadditivity of relative entropy against a product reference. -/
theorem l43_sum_divSum_le {Ω Xa Yb : Type} [Fintype Ω] [Fintype Xa] [Fintype Yb] {n : ℕ}
    (Q P : PMF Ω) (ν : PMF (Xa × Yb)) (a : Fin n → Ω → Xa) (b : Fin n → Ω → Yb)
    (hQP : ∀ ω, P ω = 0 → Q ω = 0)
    (hP : ∀ ω, Q ω ≠ 0 → (P ω).toReal = ∏ i, (ν (a i ω, b i ω)).toReal)
    (hpos : ∀ ω, Q ω ≠ 0 → ∀ i, ν (a i ω, b i ω) ≠ 0)
    (hinj : ∀ ω ω', (∀ i, a i ω = a i ω') → (∀ i, b i ω = b i ω') → ω = ω') :
    ∑ i, divSum (Q.map (fun ω => (a i ω, b i ω))) ν ≤ divSum Q P := by
  classical
  have hac : ∀ i c, ν c = 0 → (Q.map (fun ω => (a i ω, b i ω))) c = 0 := by
    intro i c hc
    apply l43_eq_zero_of_toReal
    rw [map_apply_toReal]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · by_contra hq
      have hq' : Q ω ≠ 0 := fun h0 => hq (by simp [h0])
      exact hpos ω hq' i (h ▸ hc)
    · rfl
  have h1 : ∀ i, divSum (Q.map (fun ω => (a i ω, b i ω))) ν =
      l43CE (Q.map (fun ω => (a i ω, b i ω))) ν - entropy Q (fun ω => (a i ω, b i ω)) := by
    intro i
    rw [l43_divSum_eq _ _ (hac i), entropy_map]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, l43_sumCE Q P ν a b hP hpos,
    l43_divSum_eq Q P hQP, l43_entropy_eq_tuple Q a b hinj]
  have := l43_entropy_subadd Q (fun i ω => (a i ω, b i ω))
  linarith

theorem l43_stepA {Ω Xa Yb : Type} [Fintype Ω] [Fintype Xa] [Fintype Yb] {n : ℕ} (hn : 0 < n)
    (Q P : PMF Ω) (ν : PMF (Xa × Yb)) (a : Fin n → Ω → Xa) (b : Fin n → Ω → Yb)
    (hQP : ∀ ω, P ω = 0 → Q ω = 0)
    (hP : ∀ ω, Q ω ≠ 0 → (P ω).toReal = ∏ i, (ν (a i ω, b i ω)).toReal)
    (hpos : ∀ ω, Q ω ≠ 0 → ∀ i, ν (a i ω, b i ω) ≠ 0)
    (hinj : ∀ ω ω', (∀ i, a i ω = a i ω') → (∀ i, b i ω = b i ω') → ω = ω') :
    (n : ℝ) * condEntropy ((l43Mix Q n hn).map (fun iw => (a iw.1 iw.2, b iw.1 iw.2)))
        Prod.fst Prod.snd ≤
      divSum Q P + condEntropy Q (fun ω i => a i ω) (fun ω i => b i ω) := by
  classical
  set g : Fin n × Ω → Xa × Yb := fun iw => (a iw.1 iw.2, b iw.1 iw.2) with hg
  set qm := (l43Mix Q n hn).map g with hqm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- absolute continuity
  have hac : ∀ c, ν c = 0 → qm c = 0 := by
    intro c hc
    apply l43_eq_zero_of_toReal
    rw [hqm, l43_mix_map_toReal]
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    rw [map_apply_toReal]
    refine Finset.sum_eq_zero fun ω _ => ?_
    split_ifs with h
    · by_contra hq
      have hq' : Q ω ≠ 0 := fun h0 => hq (by simp [h0])
      exact hpos ω hq' i (by rw [show (a i ω, b i ω) = c from h]; exact hc)
    · rfl
  have hacY : ∀ y, (ν.map Prod.snd) y = 0 → (qm.map Prod.snd) y = 0 := by
    intro y hy
    apply l43_eq_zero_of_toReal
    rw [map_apply_toReal]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with h
    · have : ν c = 0 := by
        apply l43_eq_zero_of_toReal
        have h0 := congrArg ENNReal.toReal hy
        rw [map_apply_toReal] at h0
        simp only [ENNReal.toReal_zero] at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
          split_ifs <;> simp)).1 h0 c (Finset.mem_univ c) |>.symm ▸ (by simp [h])
      simp [hac c this]
    · rfl
  -- (i) DPI
  have hdpi := divergence_map_le qm ν Prod.snd
  rw [divergence_eq_divSum _ _ hac, divergence_eq_divSum _ _ hacY, EReal.coe_le_coe_iff,
    l43_divSum_eq _ _ hac, l43_divSum_eq _ _ hacY] at hdpi
  have hHq : condEntropy qm Prod.fst Prod.snd =
      entropy qm (fun z => z) - entropy (qm.map Prod.snd) (fun z => z) := by
    unfold condEntropy; rw [entropy_map qm Prod.snd (fun z => z)]
  -- (ii) cross entropy of the mixture
  have hCE : (n : ℝ) * l43CE qm ν = l43CE Q P := by
    rw [hqm, l43_CE_mix, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
    exact l43_sumCE Q P ν a b hP hpos
  -- (iii) lower bound for the Y cross entropy
  have hCEY : entropy Q (fun ω i => b i ω) ≤ (n : ℝ) * l43CE (qm.map Prod.snd) (ν.map Prod.snd) := by
    rw [hqm, PMF.map_comp, l43_CE_mix, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
    refine (l43_entropy_subadd Q b).trans (Finset.sum_le_sum fun i _ => ?_)
    have hacI : ∀ y, (ν.map Prod.snd) y = 0 → (Q.map (b i)) y = 0 := by
      intro y hy
      apply l43_eq_zero_of_toReal
      rw [map_apply_toReal]
      refine Finset.sum_eq_zero fun ω _ => ?_
      split_ifs with h
      · by_contra hq
        have hq' : Q ω ≠ 0 := fun h0 => hq (by simp [h0])
        apply hpos ω hq' i
        apply l43_eq_zero_of_toReal
        have h0 := congrArg ENNReal.toReal hy
        rw [map_apply_toReal] at h0
        simp only [ENNReal.toReal_zero] at h0
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
          split_ifs <;> simp)).1 h0 (a i ω, b i ω) (Finset.mem_univ _)
        simpa [h] using this
      · rfl
    have := l43_entropy_le_CE (Q.map (b i)) (ν.map Prod.snd) hacI
    rw [entropy_map] at this
    exact this
  have hdiv := l43_divSum_eq Q P hQP
  have hpairs := l43_entropy_eq_pairs Q a b hinj
  have hcond : condEntropy Q (fun ω i => a i ω) (fun ω i => b i ω) =
      entropy Q (fun ω => ((fun i => a i ω), (fun i => b i ω))) - entropy Q (fun ω i => b i ω) :=
    rfl
  rw [hHq, hcond, ← hpairs]
  have hmono : (n : ℝ) * (entropy qm (fun z => z) - entropy (qm.map Prod.snd) (fun z => z)) ≤
      (n : ℝ) * (l43CE qm ν - l43CE (qm.map Prod.snd) (ν.map Prod.snd)) :=
    mul_le_mul_of_nonneg_left (by linarith) hn'.le
  nlinarith

end L43StepA


section L43Extraction
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem l43_map_ac {Ω Z : Type} [Fintype Ω] [Fintype Z] (Q : PMF Ω) (f : Ω → Z) (ν : PMF Z)
    (h : ∀ ω, Q ω ≠ 0 → ν (f ω) ≠ 0) : ∀ c, ν c = 0 → (Q.map f) c = 0 := by
  classical
  intro c hc
  apply l43_eq_zero_of_toReal
  rw [map_apply_toReal]
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with hf
  · by_contra hq
    have hq' : Q ω ≠ 0 := fun h0 => hq (by simp [h0])
    exact h ω hq' (hf ▸ hc)
  · rfl

/-- Abbreviation for the revealed auxiliary data at coordinate `i`. -/
def l43W {n : ℕ} (e : Extraction X Y A B n) (i : Fin n) (z : Extraction.Inputs X Y n) :
    Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace :=
  (Extraction.pre z i, Extraction.suf z i, e.trace z)

def l43Fq {n : ℕ} (e : Extraction X Y A B n) (iw : Fin n × Extraction.Inputs X Y n) :
    Record X Y A B e.Auxiliary :=
  ⟨iw.2.1 iw.1, iw.2.2 iw.1, e.outputA iw.2 iw.1, e.outputB iw.2 iw.1, ⟨iw.1, l43W e iw.1 iw.2⟩⟩

theorem l43_q_eq {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) :
    e.q hn = (l43Mix e.Q n hn).map (l43Fq e) := by
  rw [l43_mix_map]; unfold Extraction.q Extraction.coordinate
  congr 1; funext i; rw [PMF.map_comp]; rfl

theorem l43_xy_eq {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) :
    (e.q hn).map (fun z => (z.x, z.y)) =
      (Extraction.uniformIndex n hn).bind (fun i => e.Q.map (fun z => (z.1 i, z.2 i))) := by
  rw [l43_q_eq, PMF.map_comp, l43_mix_map]; rfl

theorem l43_PW {n : ℕ} (e : Extraction X Y A B n) (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    0 < prob e.P (e.winsSet e.selected) :=
  lt_of_lt_of_le hsetup.2.1 hsetup.2.2.2.2.2.2.2.2.1

theorem l43_QP {n : ℕ} (e : Extraction X Y A B n) (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    ∀ z, e.P z = 0 → e.Q z = 0 := by
  intro z hz
  have := (mem_support_condition e.P _ (l43_PW e R p ε hsetup) z).not.2
    (fun h => (PMF.mem_support_iff _ _).1 h.1 hz)
  simpa [PMF.mem_support_iff, Extraction.Q] using this

theorem l43_P_toReal {n : ℕ} (e : Extraction X Y A B n) (z : Extraction.Inputs X Y n) :
    (e.P z).toReal = ∏ i, (e.μ (z.1 i, z.2 i)).toReal := by
  rw [Extraction.P, l43_inputPower_apply, ENNReal.toReal_prod]

theorem l43_pos {n : ℕ} (e : Extraction X Y A B n) (R p ε : ℝ) (hsetup : e.Setup R p ε)
    (z : Extraction.Inputs X Y n) (hz : e.Q z ≠ 0) (i : Fin n) : e.μ (z.1 i, z.2 i) ≠ 0 := by
  have hP : e.P z ≠ 0 := fun h => hz (l43_QP e R p ε hsetup z h)
  rw [Extraction.P, l43_inputPower_apply] at hP
  exact Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)

theorem l43_divSum_QP {n : ℕ} (e : Extraction X Y A B n) (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    divSum e.Q e.P ≤ Real.logb 2 (1 / p) := by
  have hPW := l43_PW e R p ε hsetup
  have h := divergence_condition e.P (e.winsSet e.selected) hPW
  rw [show condition e.P (e.winsSet e.selected) = e.Q from rfl,
    divergence_eq_divSum _ _ (l43_QP e R p ε hsetup)] at h
  have h' : divSum e.Q e.P = Real.logb 2 (1 / prob e.P (e.winsSet e.selected)) := by
    exact_mod_cast h
  rw [h']
  apply Real.logb_le_logb_of_le (by norm_num) (by have := hsetup.2.1; positivity)
  exact one_div_le_one_div_of_le hsetup.2.1 hsetup.2.2.2.2.2.2.2.2.1

theorem l43_swap_apply (μ : PMF (X × Y)) (x : X) (y : Y) :
    (μ.map Prod.swap) (y, x) = μ (x, y) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
  · simp
  · intro c _ hc; rw [if_neg]; intro h; apply hc; rw [← Prod.swap_swap c, ← h]; rfl
  · simp

/-- Conjunct (1). -/
theorem l43_conj1 {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) (R p ε : ℝ)
    (hsetup : e.Setup R p ε) : lawError e.g (e.q hn) ≤ ε := by
  unfold lawError
  rw [l43_q_eq, l43_mix_prob]
  have hPW := l43_PW e R p ε hsetup
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : ∀ i, prob e.Q (fun z => ¬ e.g.accepts (l43Fq e (i, z)).x (l43Fq e (i, z)).y
      (l43Fq e (i, z)).a (l43Fq e (i, z)).b) ≤ ε := by
    intro i
    have h1 := prob_not e.Q (e.wins i)
    have h2 := prob_condition e.P (e.wins i) (e.winsSet e.selected) hPW
    have h3 := hsetup.2.2.2.2.2.2.2.2.2 i
    change prob e.Q (fun z => ¬ e.wins i z) ≤ ε
    rw [h1]; unfold Extraction.Q; rw [h2]; linarith
  calc (1 / (n : ℝ)) * ∑ i, _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by positivity)
    _ = ε := by simp; field_simp

/-- Conjunct (2). -/
theorem l43_conj2 {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) (R p ε : ℝ)
    (hsetup : e.Setup R p ε) :
    divergence ((e.q hn).map (fun z => (z.x, z.y))) e.μ ≤
      ((Real.logb 2 (1 / p) / n : ℝ) : EReal) := by
  rw [l43_xy_eq]
  have hac : ∀ i, ∀ c, e.μ c = 0 → (e.Q.map (fun z => (z.1 i, z.2 i))) c = 0 := fun i =>
    l43_map_ac e.Q _ e.μ (fun z hz => l43_pos e R p ε hsetup z hz i)
  refine (divergence_bind_le _ _ e.μ (fun i => divSum (e.Q.map (fun z => (z.1 i, z.2 i))) e.μ)
    (fun i _ => le_of_eq (divergence_eq_divSum _ _ (hac i)))).trans ?_
  rw [EReal.coe_le_coe_iff]
  simp_rw [l43_uniform_toReal]
  rw [← Finset.mul_sum]
  have hsum := l43_sum_divSum_le e.Q e.P e.μ (fun i z => z.1 i) (fun i z => z.2 i)
    (l43_QP e R p ε hsetup) (fun z _ => l43_P_toReal e z)
    (fun z hz i => l43_pos e R p ε hsetup z hz i)
    (fun z z' h1 h2 => Prod.ext (funext h1) (funext h2))
  have hD := l43_divSum_QP e R p ε hsetup
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_mul_one_div (Real.logb 2 (1 / p)), mul_comm (Real.logb 2 (1 / p))]
  exact mul_le_mul_of_nonneg_left (hsum.trans hD) (by positivity)

end L43Extraction


section L43Info
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

def l43Psi {U V : Type} {n : ℕ} {K : Fin n → Type} (s : Σ i, U × V × K i) :
    U × (V × Σ i, K i) := (s.2.1, (s.2.2.1, ⟨s.1, s.2.2.2⟩))

theorem l43_Psi_inj {U V : Type} {n : ℕ} {K : Fin n → Type} :
    Function.Injective (l43Psi (U := U) (V := V) (K := K)) := by
  rintro ⟨i, x, y, w⟩ ⟨i', x', y', w'⟩ h
  simp only [l43Psi, Prod.mk.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  cases h; rfl

def l43Psi2 {V : Type} {n : ℕ} {K : Fin n → Type} (s : Σ i, V × K i) : V × Σ i, K i :=
  (s.2.1, ⟨s.1, s.2.2⟩)

theorem l43_Psi2_inj {V : Type} {n : ℕ} {K : Fin n → Type} :
    Function.Injective (l43Psi2 (V := V) (K := K)) := by
  rintro ⟨i, y, w⟩ ⟨i', y', w'⟩ h
  simp only [l43Psi2, Prod.mk.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, rfl, h⟩ := h
  cases h; rfl

theorem l43_condX_slice {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) :
    condEntropy (e.q hn) Record.x (fun z => (z.y, z.v)) =
      (1 / n) * ∑ i, condEntropy e.Q (fun z => z.1 i) (fun z => (z.2 i, l43W e i z)) := by
  unfold condEntropy
  rw [l43_q_eq, entropy_map, entropy_map]
  have h1 : entropy (l43Mix e.Q n hn) (fun iw => ((l43Fq e iw).x, ((l43Fq e iw).y, (l43Fq e iw).v)))
      = entropy (l43Mix e.Q n hn) (fun iw => l43Psi
          (⟨iw.1, (iw.2.1 iw.1, iw.2.2 iw.1, l43W e iw.1 iw.2)⟩ :
            Σ i, X × Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) := rfl
  have h2 : entropy (l43Mix e.Q n hn) (fun iw => ((l43Fq e iw).y, (l43Fq e iw).v))
      = entropy (l43Mix e.Q n hn) (fun iw => l43Psi2
          (⟨iw.1, (iw.2.2 iw.1, l43W e iw.1 iw.2)⟩ :
            Σ i, Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) := rfl
  have m1 : entropy (l43Mix e.Q n hn) (fun iw => (⟨iw.1, (iw.2.1 iw.1, iw.2.2 iw.1, l43W e iw.1 iw.2)⟩ :
      Σ i, X × Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) =
      Real.logb 2 n + (1 / n) * ∑ i, entropy e.Q (fun z => (z.1 i, z.2 i, l43W e i z)) :=
    l43_entropy_mix (K := fun i => X × Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))
      e.Q hn (fun i z => (z.1 i, z.2 i, l43W e i z))
  have m2 : entropy (l43Mix e.Q n hn) (fun iw => (⟨iw.1, (iw.2.2 iw.1, l43W e iw.1 iw.2)⟩ :
      Σ i, Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) =
      Real.logb 2 n + (1 / n) * ∑ i, entropy e.Q (fun z => (z.2 i, l43W e i z)) :=
    l43_entropy_mix (K := fun i => Y × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))
      e.Q hn (fun i z => (z.2 i, l43W e i z))
  rw [h1, h2, entropy_comp_inj _ _ _ l43_Psi_inj, entropy_comp_inj _ _ _ l43_Psi2_inj, m1, m2,
]
  beta_reduce
  rw [Finset.sum_sub_distrib]
  ring

theorem l43_condY_slice {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) :
    condEntropy (e.q hn) Record.y (fun z => (z.x, z.v)) =
      (1 / n) * ∑ i, condEntropy e.Q (fun z => z.2 i) (fun z => (z.1 i, l43W e i z)) := by
  unfold condEntropy
  rw [l43_q_eq, entropy_map, entropy_map]
  have h1 : entropy (l43Mix e.Q n hn) (fun iw => ((l43Fq e iw).y, ((l43Fq e iw).x, (l43Fq e iw).v)))
      = entropy (l43Mix e.Q n hn) (fun iw => l43Psi
          (⟨iw.1, (iw.2.2 iw.1, iw.2.1 iw.1, l43W e iw.1 iw.2)⟩ :
            Σ i, Y × X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) := rfl
  have h2 : entropy (l43Mix e.Q n hn) (fun iw => ((l43Fq e iw).x, (l43Fq e iw).v))
      = entropy (l43Mix e.Q n hn) (fun iw => l43Psi2
          (⟨iw.1, (iw.2.1 iw.1, l43W e iw.1 iw.2)⟩ :
            Σ i, X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) := rfl
  have m1 : entropy (l43Mix e.Q n hn) (fun iw => (⟨iw.1, (iw.2.2 iw.1, iw.2.1 iw.1, l43W e iw.1 iw.2)⟩ :
      Σ i, Y × X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) =
      Real.logb 2 n + (1 / n) * ∑ i, entropy e.Q (fun z => (z.2 i, z.1 i, l43W e i z)) :=
    l43_entropy_mix (K := fun i => Y × X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))
      e.Q hn (fun i z => (z.2 i, z.1 i, l43W e i z))
  have m2 : entropy (l43Mix e.Q n hn) (fun iw => (⟨iw.1, (iw.2.1 iw.1, l43W e iw.1 iw.2)⟩ :
      Σ i, X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))) =
      Real.logb 2 n + (1 / n) * ∑ i, entropy e.Q (fun z => (z.1 i, l43W e i z)) :=
    l43_entropy_mix (K := fun i => X × (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace))
      e.Q hn (fun i z => (z.1 i, l43W e i z))
  rw [h1, h2, entropy_comp_inj _ _ _ l43_Psi_inj, entropy_comp_inj _ _ _ l43_Psi2_inj, m1, m2,
]
  beta_reduce
  rw [Finset.sum_sub_distrib]
  ring

theorem l43_condX_lower {n : ℕ} (e : Extraction X Y A B n) (i : Fin n) :
    condEntropy e.Q (fun z => z.1 i) (fun z => ((z.2, e.trace z),
        l43Mask (fun j : Fin n => j.val) (fun j z => z.1 j) i.val z)) ≤
      condEntropy e.Q (fun z => z.1 i) (fun z => (z.2 i, l43W e i z)) := by
  refine le_of_eq_of_le ?_ (condEntropy_anti e.Q (fun z => z.1 i)
    (fun z => (z.2 i, l43W e i z)) (fun z => z.2))
  refine l43_condEntropy_congr e.Q _ _ _
    (fun w => ((w.2, w.1.2.2.2), fun j => if h : j < i then some (w.1.2.1 ⟨j, h⟩) else none))
    (fun w => ((w.1.1 i, (fun jj => (w.2 jj.1).getD (Classical.arbitrary X),
      fun jj => w.1.1 jj.1, w.1.2)), w.1.1)) ?_ ?_
  · intro z _
    refine Prod.ext rfl ?_
    funext j; dsimp only; unfold l43Mask
    by_cases h : j < i
    · simp [h, Fin.lt_def.mp h, l43W, Extraction.pre]
    · have h' : ¬ j.val < i.val := fun h' => h (Fin.lt_def.mpr h')
      simp [h, h']
  · intro z _
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext jj
    simp [l43Mask, l43W, Extraction.pre, Fin.lt_def.mp jj.2]

theorem l43_condY_lower {n : ℕ} (e : Extraction X Y A B n) (i : Fin n) :
    condEntropy e.Q (fun z => z.2 i) (fun z => ((z.1, e.trace z),
        l43Mask (fun j : Fin n => n - j.val) (fun j z => z.2 j) (n - i.val) z)) ≤
      condEntropy e.Q (fun z => z.2 i) (fun z => (z.1 i, l43W e i z)) := by
  refine le_of_eq_of_le ?_ (condEntropy_anti e.Q (fun z => z.2 i)
    (fun z => (z.1 i, l43W e i z)) (fun z => z.1))
  refine l43_condEntropy_congr e.Q _ _ _
    (fun w => ((w.2, w.1.2.2.2), fun j => if h : i < j then some (w.1.2.2.1 ⟨j, h⟩) else none))
    (fun w => ((w.1.1 i, (fun jj => w.1.1 jj.1,
      fun jj => (w.2 jj.1).getD (Classical.arbitrary Y), w.1.2)), w.1.1)) ?_ ?_
  · intro z _
    refine Prod.ext rfl ?_
    funext j; dsimp only; unfold l43Mask
    have hj := j.isLt; have hi := i.isLt
    by_cases h : i < j
    · have h' : n - j.val < n - i.val := by have := Fin.lt_def.mp h; omega
      simp [h, h', l43W, Extraction.suf]
    · have h' : ¬ n - j.val < n - i.val := by
        intro h'; apply h; apply Fin.lt_def.mpr; omega
      simp [h, h']
  · intro z _
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))) rfl
    funext jj
    have hj := jj.1.isLt
    have h' : n - jj.1.val < n - i.val := by have := Fin.lt_def.mp jj.2; omega
    simp [l43Mask, l43W, Extraction.suf, h']

theorem l43_rev_inj (n : ℕ) : Function.Injective (fun j : Fin n => n - j.val) := by
  intro a b h
  have := a.isLt; have := b.isLt
  simp only at h
  exact Fin.ext (by omega)

/-- The (32)-type bound for both information terms. -/
theorem l43_info_q {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) (R p ε : ℝ)
    (hsetup : e.Setup R p ε) :
    (n : ℝ) * infoSum (e.q hn) ≤ 2 * divSum e.Q e.P +
      (cmi e.Q Prod.fst e.trace Prod.snd + cmi e.Q Prod.snd e.trace Prod.fst) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQP := l43_QP e R p ε hsetup
  -- X side: Step A
  have hAX : (n : ℝ) * condEntropy (e.q hn) Record.x Record.y ≤
      divSum e.Q e.P + condEntropy e.Q Prod.fst Prod.snd := by
    rw [l43_q_eq, condEntropy_map]
    have := l43_stepA hn e.Q e.P e.μ (fun i z => z.1 i) (fun i z => z.2 i) hQP
      (fun z _ => l43_P_toReal e z) (fun z hz i => l43_pos e R p ε hsetup z hz i)
      (fun z z' h1 h2 => Prod.ext (funext h1) (funext h2))
    rw [condEntropy_map] at this
    exact this
  have hAY : (n : ℝ) * condEntropy (e.q hn) Record.y Record.x ≤
      divSum e.Q e.P + condEntropy e.Q Prod.snd Prod.fst := by
    rw [l43_q_eq, condEntropy_map]
    have := l43_stepA hn e.Q e.P (e.μ.map Prod.swap) (fun i z => z.2 i) (fun i z => z.1 i) hQP
      (fun z _ => by rw [l43_P_toReal]; simp only [l43_swap_apply])
      (fun z hz i => by simp only [l43_swap_apply]; exact l43_pos e R p ε hsetup z hz i)
      (fun z z' h1 h2 => Prod.ext (funext h2) (funext h1))
    rw [condEntropy_map] at this
    exact this
  -- Step B
  have hBX : condEntropy e.Q Prod.fst (fun z => (z.2, e.trace z)) ≤
      (n : ℝ) * condEntropy (e.q hn) Record.x (fun z => (z.y, z.v)) := by
    rw [l43_condX_slice, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
    have hc := l43_chain e.Q (fun j : Fin n => j.val) Fin.val_injective (fun j z => z.1 j)
      (fun z => (z.2, e.trace z))
    have : condEntropy e.Q Prod.fst (fun z => (z.2, e.trace z)) =
        condEntropy e.Q (fun ω j => ω.1 j) (fun z => (z.2, e.trace z)) := rfl
    rw [this, hc]
    exact Finset.sum_le_sum fun i _ => l43_condX_lower e i
  have hBY : condEntropy e.Q Prod.snd (fun z => (z.1, e.trace z)) ≤
      (n : ℝ) * condEntropy (e.q hn) Record.y (fun z => (z.x, z.v)) := by
    rw [l43_condY_slice, ← mul_assoc, mul_one_div_cancel hn'.ne', one_mul]
    have hc := l43_chain e.Q (fun j : Fin n => n - j.val) (l43_rev_inj n) (fun j z => z.2 j)
      (fun z => (z.1, e.trace z))
    have : condEntropy e.Q Prod.snd (fun z => (z.1, e.trace z)) =
        condEntropy e.Q (fun ω j => ω.2 j) (fun z => (z.1, e.trace z)) := rfl
    rw [this, hc]
    exact Finset.sum_le_sum fun i _ => l43_condY_lower e i
  have e1 : infoSum (e.q hn) =
      (condEntropy (e.q hn) Record.x Record.y - condEntropy (e.q hn) Record.x (fun z => (z.y, z.v)))
      + (condEntropy (e.q hn) Record.y Record.x -
          condEntropy (e.q hn) Record.y (fun z => (z.x, z.v))) := rfl
  have e2 : cmi e.Q Prod.fst e.trace Prod.snd =
      condEntropy e.Q Prod.fst Prod.snd - condEntropy e.Q Prod.fst (fun z => (z.2, e.trace z)) :=
    rfl
  have e3 : cmi e.Q Prod.snd e.trace Prod.fst =
      condEntropy e.Q Prod.snd Prod.fst - condEntropy e.Q Prod.snd (fun z => (z.1, e.trace z)) :=
    rfl
  rw [e1, e2, e3]
  nlinarith

/-- Arithmetic closing of conjunct (3). -/
theorem l43_conj3_of {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) (R p ε : ℝ)
    (hsetup : e.Setup R p ε)
    (hpad : cmi e.Q Prod.fst (l43Pad e) Prod.snd + cmi e.Q Prod.snd (l43Pad e) Prod.fst ≤ n * R) :
    infoSum (e.q hn) ≤ R + Real.logb 2 (1 / p) / n *
      (2 + logOutput A B / (-Real.logb 2 (1 - ε))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := l43_info_q hn e R p ε hsetup
  have h2 := l43_transcript e e.Q
  have h3 := l43_divSum_QP e R p ε hsetup
  obtain ⟨_, hp, hp1, hε, hε1, _, _, hS, _, _⟩ := hsetup
  set L := Real.logb 2 (1 / p) with hL
  set c := -Real.logb 2 (1 - ε) with hc
  have hcpos : 0 < c := by
    have : Real.logb 2 (1 - ε) < 0 := Real.logb_neg (by norm_num) (by linarith) (by linarith)
    linarith
  have hLnn : 0 ≤ L := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hLout : 0 ≤ logOutput A B := by
    unfold logOutput
    apply Real.logb_nonneg (by norm_num)
    have : 1 ≤ Fintype.card A * Fintype.card B :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero Fintype.card_ne_zero Fintype.card_ne_zero)
    exact_mod_cast this
  have hSL : (e.selected.card : ℝ) * logOutput A B ≤ L / c * logOutput A B :=
    mul_le_mul_of_nonneg_right hS hLout
  have key : (n : ℝ) * infoSum (e.q hn) ≤
      (n : ℝ) * (R + L / n * (2 + logOutput A B / c)) := by
    have : (n : ℝ) * (R + L / n * (2 + logOutput A B / c)) =
        n * R + 2 * L + L / c * logOutput A B := by
      have := hn'.ne'; have := hcpos.ne'; field_simp; ring
    rw [this]; linarith
  exact le_of_mul_le_mul_left key hn'

/-- Event transfer from `q` to a fixed coordinate law. -/
theorem l43_q_prob {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n) (i : Fin n)
    (w : Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace)
    (G : X → Y → A → B → Prop) (E : Record X Y A B e.Auxiliary → Prop)
    (E' : Record X Y A B (Extraction.Prefix X i × Extraction.Suffix Y i × e.AugTrace) → Prop)
    (hE : ∀ z, E z ↔ G z.x z.y z.a z.b ∧ z.v = ⟨i, w⟩)
    (hE' : ∀ z, E' z ↔ G z.x z.y z.a z.b ∧ z.v = w) :
    prob (e.q hn) E = (1 / n) * prob (e.coordinate i) E' := by
  unfold Extraction.q
  rw [prob_bind]
  simp_rw [prob_map, l43_uniform_toReal]
  rw [Finset.sum_eq_single i]
  · congr 1
    refine prob_congr _ fun z _ => ?_
    rw [hE, hE']
    simp
  · intro j _ hj
    rw [prob_eq_zero_of_forall, mul_zero]
    intro z _ h
    rw [hE] at h
    have := congrArg Sigma.fst h.2
    exact hj this
  · simp

theorem l43_conj4_of {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (hloc : ∀ i, localOutputs (e.coordinate i)) : localOutputs (e.q hn) := by
  intro x y v hpos a b
  obtain ⟨i, w⟩ := v
  have hn' : (1 / (n : ℝ)) ≠ 0 := by have : (0:ℝ) < n := by exact_mod_cast hn
                                     positivity
  have p1 := l43_q_prob hn e i w (fun x' y' _ _ => x' = x ∧ y' = y)
    (fun z => z.x = x ∧ z.y = y ∧ z.v = ⟨i, w⟩) (fun z => z.x = x ∧ z.y = y ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have p2 := l43_q_prob hn e i w (fun x' y' a' b' => (a' = a ∧ b' = b) ∧ x' = x ∧ y' = y)
    (fun z => (z.a = a ∧ z.b = b) ∧ z.x = x ∧ z.y = y ∧ z.v = ⟨i, w⟩)
    (fun z => (z.a = a ∧ z.b = b) ∧ z.x = x ∧ z.y = y ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have p3 := l43_q_prob hn e i w (fun x' _ _ _ => x' = x)
    (fun z => z.x = x ∧ z.v = ⟨i, w⟩) (fun z => z.x = x ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have p4 := l43_q_prob hn e i w (fun x' _ a' _ => a' = a ∧ x' = x)
    (fun z => z.a = a ∧ z.x = x ∧ z.v = ⟨i, w⟩) (fun z => z.a = a ∧ z.x = x ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have p5 := l43_q_prob hn e i w (fun _ y' _ _ => y' = y)
    (fun z => z.y = y ∧ z.v = ⟨i, w⟩) (fun z => z.y = y ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have p6 := l43_q_prob hn e i w (fun _ y' _ b' => b' = b ∧ y' = y)
    (fun z => z.b = b ∧ z.y = y ∧ z.v = ⟨i, w⟩) (fun z => z.b = b ∧ z.y = y ∧ z.v = w)
    (fun z => by tauto) (fun z => by tauto)
  have hpos' : 0 < prob (e.coordinate i) (fun z => z.x = x ∧ z.y = y ∧ z.v = w) := by
    rw [p1] at hpos
    rcases (mul_pos_iff.1 hpos) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 (by have : (0:ℝ) < n := by exact_mod_cast hn
                                     positivity))
  have hl := hloc i x y w hpos' a b
  unfold cprob at hl ⊢
  rw [p1, p2, p3, p4, p5, p6, mul_div_mul_left _ _ hn', mul_div_mul_left _ _ hn',
    mul_div_mul_left _ _ hn']
  exact hl

end L43Info




variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n) (e : Extraction X Y A B n)
    (R p ε : ℝ) (hsetup : e.Setup R p ε) :
    lawError e.g (e.q hn) ≤ ε ∧
    divergence ((e.q hn).map (fun z => (z.x,z.y))) e.μ ≤
      ((Real.logb 2 (1 / p) / n : ℝ) : EReal) ∧
    infoSum (e.q hn) ≤ R + Real.logb 2 (1 / p) / n *
      (2 + logOutput A B / (-Real.logb 2 (1 - ε))) ∧
    localOutputs (e.q hn) := by
  refine ⟨l43_conj1 hn e R p ε hsetup, l43_conj2 hn e R p ε hsetup, ?_,
    l43_conj4_of hn e (lemma_4_2 hn e R p ε hsetup)⟩
  apply l43_conj3_of hn e R p ε hsetup
  have h1 := decision_info e.tree e.Q
  have h2 := proposition_2_5 e.Q e.tree.protocol
  have h3 := hsetup.2.2.2.2.2.1
  have h4 : cmi e.Q Prod.fst (l43Pad e) Prod.snd + cmi e.Q Prod.snd (l43Pad e) Prod.fst =
      e.tree.protocol.info e.Q := by rw [h1]; rfl
  linarith

