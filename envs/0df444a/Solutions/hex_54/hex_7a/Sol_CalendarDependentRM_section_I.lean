-- Prove2me | solution 1 for CalendarDependentRM.section_I
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T16:09:31.253562+00:00
-- url     : https://prove2.me/submissions/a4b3744e-da81-487b-adb8-0ce3a89c1555

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun
import Theorems.hex_63.hex_03.Thm_CalendarDependentRM_theorem_3_1
import Theorems.hex_cf.hex_cb.Thm_CalendarDependentRM_display_3
import Theorems.hex_cc.hex_57.Thm_CalendarDependentRM_display_4

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace SectionIAux

section DemandChainMarkov

variable {K T : ℕ} (C : DemandChain K T)

lemma prev_congr {k : Fin K} {d₁ d₂ : Fin K → Fin T}
    (h : ∀ m : Fin K, m < k → d₁ m = d₂ m) : C.prev d₁ k = C.prev d₂ k := by
  unfold DemandChain.prev
  split_ifs with h0
  · rfl
  · exact h ⟨(k : ℕ) - 1, by omega⟩ (by show (k : ℕ) - 1 < (k : ℕ); omega)

noncomputable def truncProb (n : ℕ) (d : Fin K → Fin T) : ℝ :=
  (∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n), C.trans m (C.prev d m) (d m)) *
  (∏ m ∈ Finset.univ.filter (fun m : Fin K => n ≤ (m : ℕ)), if d m = C.D0 then 1 else 0)

lemma truncProb_K (d : Fin K → Fin T) : truncProb C K d = C.pathProb d := by
  unfold truncProb DemandChain.pathProb
  have h1 : Finset.univ.filter (fun m : Fin K => (m : ℕ) < K) = Finset.univ :=
    Finset.filter_true_of_mem (fun m _ => m.isLt)
  have h2 : Finset.univ.filter (fun m : Fin K => K ≤ (m : ℕ)) = ∅ :=
    Finset.filter_false_of_mem (fun m _ => not_le.mpr m.isLt)
  rw [h1, h2, Finset.prod_empty, mul_one]

lemma sum_truncProb_step (n : ℕ) (hn : n < K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂)
    (g : Fin T → Fin T → ℝ) :
    ∑ d, f d * g (C.prev d ⟨n, hn⟩) (d ⟨n, hn⟩) * truncProb C (n + 1) d =
    ∑ d, f d * (∑ x, g (C.prev d ⟨n, hn⟩) x * C.trans ⟨n, hn⟩ (C.prev d ⟨n, hn⟩) x) *
      truncProb C n d := by
  let m₀ : Fin K := ⟨n, hn⟩
  have hsplit := @Fintype.sum_equiv _ _ ℝ _ _ _ (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T))
  rw [hsplit _ (fun p =>
      let d := (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm p
      f d * g (C.prev d m₀) (d m₀) * truncProb C (n + 1) d)
      (fun d => by dsimp only; rw [Equiv.symm_apply_apply])]
  rw [hsplit _ (fun p =>
      let d := (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm p
      f d * (∑ x, g (C.prev d m₀) x * C.trans m₀ (C.prev d m₀) x) * truncProb C n d)
      (fun d => by dsimp only; rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d' _ => ?_
  let mk : Fin T → (Fin K → Fin T) := fun x =>
    (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm (x, d')
  have hmk_eq : ∀ x, mk x m₀ = x := fun x => by simp [mk, Equiv.piSplitAt_symm_apply]
  have hmk_ne : ∀ x (m : Fin K) (hm : m ≠ m₀), mk x m = d' ⟨m, hm⟩ := fun x m hm => by
    simp [mk, Equiv.piSplitAt_symm_apply, hm]
  have hf_const : ∀ x, f (mk x) = f (mk C.D0) := fun x =>
    hf _ _ (fun m hm => by
      have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
      rw [hmk_ne x m hne, hmk_ne C.D0 m hne])
  have hprev_const : ∀ x, C.prev (mk x) m₀ = C.prev (mk C.D0) m₀ := fun x =>
    prev_congr C (fun m hm => by
      have hne : m ≠ m₀ := ne_of_lt hm
      rw [hmk_ne x m hne, hmk_ne C.D0 m hne])
  have hS1 : Finset.univ.filter (fun m : Fin K => (m : ℕ) < n + 1) =
      insert m₀ (Finset.univ.filter (fun m : Fin K => (m : ℕ) < n)) := by
    ext m; simp [m₀, Fin.ext_iff]; omega
  have hS1_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n) := by simp [m₀]
  have hS2 : Finset.univ.filter (fun m : Fin K => n ≤ (m : ℕ)) =
      insert m₀ (Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ))) := by
    ext m; simp [m₀, Fin.ext_iff]; omega
  have hS2_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)) := by simp [m₀]
  have hP1 : ∀ x,
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
        C.trans m (C.prev (mk x) m) (mk x m) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
        C.trans m (C.prev (mk C.D0) m) (mk C.D0 m) := fun x => by
    refine Finset.prod_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
    rw [hmk_ne x m hne, hmk_ne C.D0 m hne]
    congr 1
    exact prev_congr C (fun m' hm' => by
      have hne' : m' ≠ m₀ := fun h => by
        have h1 := congrArg Fin.val h; dsimp [m₀] at h1
        have h2 : (m' : ℕ) < (m : ℕ) := hm'
        omega
      rw [hmk_ne x m' hne', hmk_ne C.D0 m' hne'])
  have hP2 : ∀ x,
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
        (if mk x m = C.D0 then (1 : ℝ) else 0) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
        (if mk C.D0 m = C.D0 then (1 : ℝ) else 0) := fun x => by
    refine Finset.prod_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
    rw [hmk_ne x m hne, hmk_ne C.D0 m hne]
  let P1 := ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
    C.trans m (C.prev (mk C.D0) m) (mk C.D0 m)
  let P2 := ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
    (if mk C.D0 m = C.D0 then (1 : ℝ) else 0)
  have hLHS : ∀ x, f (mk x) * g (C.prev (mk x) m₀) (mk x m₀) * truncProb C (n + 1) (mk x) =
      (f (mk C.D0) * P1 * P2) * (g (C.prev (mk C.D0) m₀) x * C.trans m₀ (C.prev (mk C.D0) m₀) x) := by
    intro x
    unfold truncProb
    rw [hS1, Finset.prod_insert hS1_not, hP1 x, hP2 x, hf_const x, hprev_const x, hmk_eq x]
    ring
  have hRHS : ∀ x,
      f (mk x) * (∑ y, g (C.prev (mk x) m₀) y * C.trans m₀ (C.prev (mk x) m₀) y) *
        truncProb C n (mk x) =
      (if x = C.D0 then (1 : ℝ) else 0) *
        ((f (mk C.D0) * P1 * P2) *
          (∑ y, g (C.prev (mk C.D0) m₀) y * C.trans m₀ (C.prev (mk C.D0) m₀) y)) := by
    intro x
    unfold truncProb
    rw [hS2, Finset.prod_insert hS2_not, hP1 x, hP2 x, hf_const x, hprev_const x, hmk_eq x]
    ring
  change ∑ x, f (mk x) * g (C.prev (mk x) m₀) (mk x m₀) * truncProb C (n + 1) (mk x) =
      ∑ x, f (mk x) * (∑ y, g (C.prev (mk x) m₀) y * C.trans m₀ (C.prev (mk x) m₀) y) *
        truncProb C n (mk x)
  simp_rw [hLHS, hRHS, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : ∑ x : Fin T, (if x = C.D0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single C.D0]
    · rw [if_pos rfl]
    · intro x _ hx; rw [if_neg hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, one_mul]

lemma sum_truncProb_const (n : ℕ) (hn : n < K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂) :
    ∑ d, f d * truncProb C (n + 1) d = ∑ d, f d * truncProb C n d := by
  have h := sum_truncProb_step C n hn hf (fun _ _ => 1)
  simp only [mul_one, one_mul, C.trans_sum] at h
  exact h

lemma sum_truncProb_eq_pathProb (n : ℕ) (hn : n ≤ K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂) :
    ∑ d, f d * C.pathProb d = ∑ d, f d * truncProb C n d := by
  have key : ∀ m, n ≤ m → m ≤ K → ∑ d, f d * truncProb C m d = ∑ d, f d * truncProb C n d := by
    intro m hnm hmK
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases hnm' : n ≤ m
      · rw [sum_truncProb_const C m (by omega) (fun d₁ d₂ h => hf d₁ d₂ (fun r hr => h r (by omega)))]
        exact ih hnm' (by omega)
      · have : m + 1 = n := by omega
        rw [this]
  calc ∑ d, f d * C.pathProb d
      = ∑ d, f d * truncProb C K d := by simp_rw [truncProb_K]
    _ = ∑ d, f d * truncProb C n d := key K hn le_rfl

lemma sum_pathProb_stage (k : Fin K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f d₁ = f d₂)
    (g : Fin T → Fin T → ℝ) :
    ∑ d, f d * g (C.prev d k) (d k) * C.pathProb d =
    ∑ d, f d * (∑ x, g (C.prev d k) x * C.trans k (C.prev d k) x) * C.pathProb d := by
  have h1 : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < (k : ℕ) + 1 → d₁ m = d₂ m) →
      f d₁ * g (C.prev d₁ k) (d₁ k) = f d₂ * g (C.prev d₂ k) (d₂ k) := by
    intro d₁ d₂ h
    rw [hf d₁ d₂ (fun m hm => h m (by omega)),
      prev_congr C (fun m hm => h m (by omega)), h k (by omega)]
  have h2 : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < (k : ℕ) → d₁ m = d₂ m) →
      f d₁ * (∑ x, g (C.prev d₁ k) x * C.trans k (C.prev d₁ k) x) =
      f d₂ * (∑ x, g (C.prev d₂ k) x * C.trans k (C.prev d₂ k) x) := by
    intro d₁ d₂ h
    rw [hf d₁ d₂ (fun m hm => h m hm), prev_congr C (fun m hm => h m hm)]
  rw [sum_truncProb_eq_pathProb C ((k : ℕ) + 1) k.isLt h1]
  rw [sum_truncProb_step C (k : ℕ) k.isLt (fun d₁ d₂ h => hf d₁ d₂ (fun m hm => h m hm)) g]
  rw [← sum_truncProb_eq_pathProb C (k : ℕ) (Nat.le_of_lt k.isLt) h2]

lemma prob_and_stage_ge (k : Fin K) (q t : Fin T)
    {A : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → (A d₁ ↔ A d₂)) :
    C.prob (fun d => A d ∧ C.reach k t q d) =
    C.prob (fun d => A d ∧ C.prev d k = q) * C.tail k q (t : ℕ) := by
  let f : (Fin K → Fin T) → ℝ := fun d => if A d ∧ C.prev d k = q then 1 else 0
  have hf : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f d₁ = f d₂ := by
    intro d₁ d₂ h; simp only [f, hA d₁ d₂ h, prev_congr C h]
  have hstep := sum_pathProb_stage C k hf (fun _ x => if t ≤ x then 1 else 0)
  have hL : C.prob (fun d => A d ∧ C.reach k t q d) =
      ∑ d, f d * (if t ≤ d k then (1 : ℝ) else 0) * C.pathProb d := by
    unfold DemandChain.prob DemandChain.reach
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f]
    by_cases h1 : A d ∧ C.prev d k = q <;> by_cases h2 : t ≤ d k <;> simp [h1, h2]
  have htail : (∑ x : Fin T, (if t ≤ x then (1 : ℝ) else 0) * C.trans k q x) =
      C.tail k q (t : ℕ) := by
    unfold DemandChain.tail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (t : ℕ) ≤ (x : ℕ)
    · rw [if_pos (Fin.le_def.mpr h), if_pos h, one_mul]
    · have h' : ¬ t ≤ x := fun hle => h (Fin.le_def.mp hle)
      rw [if_neg h', if_neg h, zero_mul]
  have hR : ∑ d, f d * (∑ x, (if t ≤ x then (1 : ℝ) else 0) * C.trans k (C.prev d k) x) *
        C.pathProb d =
      C.prob (fun d => A d ∧ C.prev d k = q) * C.tail k q (t : ℕ) := by
    unfold DemandChain.prob
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f]
    split_ifs with h1
    · rw [h1.2, htail]; ring
    · ring
  rw [hL, hstep, hR]

lemma condProb_earlier_eq {ε : ℝ} (hε : 0 < ε) (hmin : C.Minorized ε)
    {ℓ k : Fin K} (hℓk : ℓ < k) (s p t q : Fin T) :
    C.condProb (C.reach ℓ s p) (fun d => C.prev d k = q) =
    C.condProb (C.reach ℓ s p) (C.reach k t q) := by
  have hk0 : (k : ℕ) ≠ 0 := by have : (ℓ : ℕ) < (k : ℕ) := hℓk; omega
  have htail_pos : 0 < C.tail k q (t : ℕ) := by
    have hmem : t ∈ Finset.univ.filter (fun r : Fin T => (t : ℕ) ≤ (r : ℕ)) := by simp
    have hle : C.trans k q t ≤ C.tail k q (t : ℕ) :=
      Finset.single_le_sum (fun r _ => C.trans_nonneg k q r) hmem
    linarith [hmin k hk0 q t]
  have hdep : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) →
      (C.reach ℓ s p d₁ ↔ C.reach ℓ s p d₂) := by
    intro d₁ d₂ h
    unfold DemandChain.reach
    rw [h ℓ hℓk, prev_congr C (fun m hm => h m (lt_trans hm hℓk))]
  have hnum := prob_and_stage_ge C k q t hdep
  have hden := prob_and_stage_ge C k q t (A := fun _ => True) (fun _ _ _ => Iff.rfl)
  have hden1 : C.prob (fun d => True ∧ C.reach k t q d) = C.prob (C.reach k t q) := by
    unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
  have hden2 : C.prob (fun d => True ∧ C.prev d k = q) = C.prob (fun d => C.prev d k = q) := by
    unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
  rw [hden1, hden2] at hden
  unfold DemandChain.condProb
  rw [hnum, hden, mul_div_mul_right _ _ (ne_of_gt htail_pos)]

lemma prob_nonneg (E : (Fin K → Fin T) → Prop) : 0 ≤ C.prob E :=
  Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact Finset.prod_nonneg fun m _ => C.trans_nonneg m _ _
    · exact le_rfl

end DemandChainMarkov

section MarkovBound

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (run : PolicyRun I γ x P)

lemma discrete_J : DiscreteMeasurableSpace J :=
  ⟨fun s => s.to_countable.measurableSet⟩

def X_D (ω : Ω) : Fin K → Fin T := fun m => run.D m ω

def X_S_all (ω : Ω) : Fin K × Fin T → J × (J → Fin T → Bool) :=
  fun s => (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)

omit [MeasurableSingletonClass J] in
lemma measurable_X_D : Measurable (X_D run) :=
  measurable_pi_lambda _ fun m => run.measurable_D m

omit [MeasurableSingletonClass J] in
lemma measurable_X_S_all : Measurable (X_S_all run) :=
  measurable_pi_lambda _ fun s =>
    (run.measurable_req s.1 s.2).prodMk
      (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun q => run.measurable_will s.1 s.2 j q)

omit [MeasurableSingletonClass J] in
lemma measureReal_D_event (A : (Fin K → Fin T) → Prop) :
    P.real {ω | A (X_D run ω)} = I.chain.prob A := by
  let S : Finset (Fin K → Fin T) := Finset.univ.filter A
  have hEq : {ω | A (X_D run ω)} = ⋃ d ∈ S, {ω | ∀ m, run.D m ω = d m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨X_D run ω, h, fun _ => rfl⟩
    · rintro ⟨d, hd, hEq⟩; rwa [show X_D run ω = d from funext hEq]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin K → Fin T))
      (fun d => {ω | ∀ m, run.D m ω = d m}) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun m => (h1 m).symm.trans (h2 m))
  have hmeas : ∀ d ∈ S, MeasurableSet {ω | ∀ m, run.D m ω = d m} := fun d _ => by
    have : {ω | ∀ m, run.D m ω = d m} = (X_D run) ⁻¹' {d} := by ext ω; simp [X_D, funext_iff]
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  rw [hEq, measureReal_biUnion_finset hdisj hmeas]
  unfold DemandChain.prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp [run.law_D d]

omit [MeasurableSingletonClass J] in
lemma N_eq_sum_indicator (i : R) (k : Fin K) (t q : Fin T) (ω : Ω) :
    run.N i k t q ω =
      ∑ j : J, ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true}).indicator
        (fun _ => (I.a i j : ℝ)) ω := by
  rw [Finset.sum_eq_single (run.req k t ω)]
  · unfold PolicyRun.N Instance.a
    by_cases hw : run.will k t (run.req k t ω) q ω = true
    · have hmem : ω ∈ {ω' | run.req k t ω' = run.req k t ω} ∩
          {ω' | run.will k t (run.req k t ω) q ω' = true} := ⟨rfl, hw⟩
      rw [Set.indicator_of_mem hmem]
      by_cases hi : i ∈ I.A (run.req k t ω) <;> simp [hi, hw]
    · rw [Set.indicator_of_notMem (fun h => hw h.2)]
      simp [hw]
  · intro j _ hj
    rw [Set.indicator_of_notMem (fun h => hj h.1.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma measureReal_req_will (hx : I.Feasible x) (k : Fin K) (t q : Fin T) (j : J) :
    P.real ({ω | run.req k t ω = j} ∩ {ω | run.will k t j q ω = true}) = γ * x k j t q := by
  have : DiscreteMeasurableSpace J := discrete_J
  have hpre1 : {ω | run.req k t ω = j} = (run.req k t) ⁻¹' {j} := rfl
  have hpre2 : {ω | run.will k t j q ω = true} =
      (fun ω j' q' => run.will k t j' q' ω) ⁻¹' {w | w j q = true} := rfl
  rw [hpre1, hpre2]
  unfold Measure.real
  rw [(run.indep_req_will k t).measure_inter_preimage_eq_mul _ _
    (MeasurableSet.of_discrete) (MeasurableSet.of_discrete), ENNReal.toReal_mul]
  change P.real {ω | run.req k t ω = j} * P.real {ω | run.will k t j q ω = true} = γ * x k j t q
  rw [run.law_req, run.law_will]
  by_cases hlam : I.lam k t j = 0
  · have hx0 : x k j t q = 0 := le_antisymm (hlam ▸ hx.le_lam k j t q) (hx.nonneg k j t q)
    simp [hlam, hx0]
  · field_simp [hlam]

lemma integral_ind_N_cond (hx : I.Feasible x)
    (k ℓ : Fin K) (q s p : Fin T) (i : R)
    (A : (Fin K → Fin T) → Prop) (hprev_ne : P {ω | run.Dprev k ω = q} ≠ 0) :
    ∫ ω, ({ω | A (X_D run ω)}).indicator (run.N i ℓ s p) ω
        ∂(ProbabilityTheory.cond P {ω | run.Dprev k ω = q}) =
      I.chain.condProb A (fun d => I.chain.prev d k = q) *
        ∑ j : J, (I.a i j : ℝ) * (γ * x ℓ j s p) := by
  have : DiscreteMeasurableSpace J := discrete_J
  let Eprev : Set Ω := {ω | run.Dprev k ω = q}
  let Q := ProbabilityTheory.cond P Eprev
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hprev_ne
  have hmeas_prev : MeasurableSet Eprev := by
    have : Eprev = (X_D run) ⁻¹' {d | I.chain.prev d k = q} := by ext ω; rfl
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  have hmeas_A : MeasurableSet {ω | A (X_D run ω)} := by
    have : {ω | A (X_D run ω)} = (X_D run) ⁻¹' {d | A d} := rfl
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  have hmeas_rw : ∀ j : J,
      MeasurableSet ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}) := fun j =>
    (run.measurable_req ℓ s (MeasurableSet.of_discrete (s := {j}))).inter
      (run.measurable_will ℓ s j p (MeasurableSet.of_discrete (s := {true})))
  have hfn : ∀ ω, ({ω | A (X_D run ω)}).indicator (run.N i ℓ s p) ω =
      ∑ j : J, ({ω | A (X_D run ω)} ∩
          ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true})).indicator
        (fun _ => (I.a i j : ℝ)) ω := by
    intro ω
    by_cases hA : ω ∈ {ω' | A (X_D run ω')}
    · rw [Set.indicator_of_mem hA, N_eq_sum_indicator run i ℓ s p ω]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hS : ω ∈ {ω' | run.req ℓ s ω' = j} ∩ {ω' | run.will ℓ s j p ω' = true}
      · rw [Set.indicator_of_mem hS, Set.indicator_of_mem (Set.mem_inter hA hS)]
      · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem (fun h => hS h.2)]
    · rw [Set.indicator_of_notMem hA]
      symm
      exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun h => hA h.1) _
  simp_rw [hfn]
  rw [integral_finsetSum _ (fun j _ =>
    (integrable_const _).indicator (hmeas_A.inter (hmeas_rw j)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (hmeas_A.inter (hmeas_rw j)), smul_eq_mul]
  -- Evaluate Q.real (A_D ∩ S_rw)
  have hQreal : Q.real ({ω | A (X_D run ω)} ∩
        ({ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true})) =
      I.chain.condProb A (fun d => I.chain.prev d k = q) * (γ * x ℓ j s p) := by
    let S_rw : Set Ω := {ω | run.req ℓ s ω = j} ∩ {ω | run.will ℓ s j p ω = true}
    have hpre_rw : S_rw = (X_S_all run) ⁻¹' {sl | (sl (ℓ, s)).1 = j ∧ (sl (ℓ, s)).2 j p = true} := by
      ext ω; rfl
    have hpre_D : Eprev ∩ {ω | A (X_D run ω)} =
        (X_D run) ⁻¹' {d | I.chain.prev d k = q ∧ A d} := by
      ext ω; rfl
    have hind : P ((Eprev ∩ {ω | A (X_D run ω)}) ∩ S_rw) =
        P (Eprev ∩ {ω | A (X_D run ω)}) * P S_rw := by
      rw [hpre_D, hpre_rw]
      exact run.indep_D.measure_inter_preimage_eq_mul _ _
        (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)
    simp only [Q, Measure.real]
    rw [ProbabilityTheory.cond_apply hmeas_prev, ← Set.inter_assoc, hind,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (P.real Eprev)⁻¹ * (P.real (Eprev ∩ {ω | A (X_D run ω)}) * P.real S_rw) = _
    have hE1 : Eprev = {ω | I.chain.prev (X_D run ω) k = q} := by ext ω; rfl
    have hE2 : Eprev ∩ {ω | A (X_D run ω)} =
        {ω | A (X_D run ω) ∧ I.chain.prev (X_D run ω) k = q} := by
      ext ω; exact and_comm
    rw [hE2, measureReal_D_event run (fun d => A d ∧ I.chain.prev d k = q),
        hE1, measureReal_D_event run (fun d => I.chain.prev d k = q),
        measureReal_req_will run hx ℓ s p j]
    unfold DemandChain.condProb
    ring
  rw [hQreal]; ring

lemma overBudget_le_gamma (hc : ∀ i, 1 ≤ I.c i) {ε : ℝ} (hε : 0 < ε) (hmin : I.chain.Minorized ε)
    (hx : I.Feasible x) (i : R) (k : Fin K) (t q : Fin T) :
    (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤ γ := by
  have : DiscreteMeasurableSpace J := discrete_J
  let Eprev : Set Ω := {ω | run.Dprev k ω = q}
  by_cases hprev0 : P Eprev = 0
  · have hQ0 : ProbabilityTheory.cond P Eprev = 0 := by
      unfold ProbabilityTheory.cond
      simp [hprev0]
    rw [hQ0]
    simp [Measure.real, run.gamma_mem.1]
  · let Q := ProbabilityTheory.cond P Eprev
    have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hprev0
    let Z : Ω → ℝ := fun ω => run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω
    have hN_nn : ∀ ℓ s p ω, 0 ≤ run.N i ℓ s p ω := fun ℓ s p ω => by
      unfold PolicyRun.N; split_ifs <;> norm_num
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω =>
      add_nonneg
        (Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun s _ =>
          Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hN_nn ℓ s p ω; exact le_rfl])
        (Finset.sum_nonneg fun s _ => hN_nn k s q ω)
    have hmeas_N : ∀ ℓ s p, Measurable (run.N i ℓ s p) := fun ℓ s p => by
      have h : run.N i ℓ s p =
          (fun sl : Fin K × Fin T → J × (J → Fin T → Bool) =>
            if i ∈ I.A (sl (ℓ, s)).1 ∧ (sl (ℓ, s)).2 (sl (ℓ, s)).1 p = true then (1 : ℝ) else 0) ∘
            X_S_all run := by ext ω; rfl
      rw [h]
      exact (measurable_of_countable _).comp (measurable_X_S_all run)
    have hmeas_psi : ∀ ℓ s p, MeasurableSet (run.Psi ℓ s p) := fun ℓ s p => by
      have : run.Psi ℓ s p = (X_D run) ⁻¹' {d | I.chain.reach ℓ s p d} := by ext ω; rfl
      rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
    have hint_N : ∀ ℓ s p, Integrable (run.N i ℓ s p) Q := fun ℓ s p => by
      refine Integrable.of_bound (hmeas_N ℓ s p).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
      unfold PolicyRun.N; split_ifs <;> norm_num
    have hint_psiN : ∀ ℓ s p, Integrable (fun ω => if ω ∈ run.Psi ℓ s p then run.N i ℓ s p ω else 0) Q :=
      fun ℓ s p => by
        have h : (fun ω => if ω ∈ run.Psi ℓ s p then run.N i ℓ s p ω else 0) =
            (run.Psi ℓ s p).indicator (run.N i ℓ s p) := by
          ext ω; unfold Set.indicator; rfl
        rw [h]
        exact (hint_N ℓ s p).indicator (hmeas_psi ℓ s p)
    have hint_Z : Integrable Z Q :=
      (integrable_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun s _ =>
        integrable_finsetSum _ fun p _ => hint_psiN ℓ s p).add
        (integrable_finsetSum _ fun s _ => hint_N k s q)
    have hmeas_ob : MeasurableSet (run.overBudget i k t q) := by
      have hmeas_U : Measurable (run.U i (k : ℕ)) :=
        Finset.measurable_sum _ fun ℓ _ => Finset.measurable_sum _ fun s _ =>
          Finset.measurable_sum _ fun p _ =>
            Measurable.ite (hmeas_psi ℓ s p) (hmeas_N ℓ s p) measurable_const
      have hmeas_Z : Measurable Z :=
        hmeas_U.add (Finset.measurable_sum _ fun s _ => hmeas_N k s q)
      exact measurableSet_le measurable_const hmeas_Z
    -- Markov inequality: c_i * Q.real (overBudget) ≤ ∫ Z dQ
    have hmarkov : (I.c i : ℝ) * Q.real (run.overBudget i k t q) ≤ ∫ ω, Z ω ∂Q := by
      have hle_pt : ∀ ω, (run.overBudget i k t q).indicator (fun _ => (I.c i : ℝ)) ω ≤ Z ω := by
        intro ω
        by_cases h : ω ∈ run.overBudget i k t q
        · rw [Set.indicator_of_mem h]; exact h
        · rw [Set.indicator_of_notMem h]; exact hZ_nn ω
      have hint_ind : Integrable ((run.overBudget i k t q).indicator (fun _ => (I.c i : ℝ))) Q :=
        (integrable_const _).indicator hmeas_ob
      have hmono := integral_mono hint_ind hint_Z hle_pt
      rw [integral_indicator_const _ hmeas_ob, smul_eq_mul, mul_comm] at hmono
      exact hmono
    -- Compute ∫ Z dQ
    have hint_U : ∫ ω, run.U i (k : ℕ) ω ∂Q =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s, ∑ p,
          I.chain.condProb (I.chain.reach ℓ s p) (fun d => I.chain.prev d k = q) *
            ∑ j : J, (I.a i j : ℝ) * (γ * x ℓ j s p) := by
      unfold PolicyRun.U
      rw [integral_finsetSum _ (fun ℓ _ => integrable_finsetSum _ fun s _ =>
        integrable_finsetSum _ fun p _ => hint_psiN ℓ s p)]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ fun p _ => hint_psiN ℓ s p)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ (fun p _ => hint_psiN ℓ s p)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hEq : (fun ω => if ω ∈ run.Psi ℓ s p then run.N i ℓ s p ω else 0) =
          ({ω | I.chain.reach ℓ s p (X_D run ω)}).indicator (run.N i ℓ s p) := by
        ext ω; rfl
      rw [hEq]
      exact integral_ind_N_cond run hx k ℓ q s p i (I.chain.reach ℓ s p) hprev0
    have hint_cur : ∫ ω, (∑ s ∈ Finset.Iic t, run.N i k s q ω) ∂Q =
        ∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * (γ * x k j s q) := by
      rw [integral_finsetSum _ (fun s _ => hint_N k s q)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hEq : run.N i k s q = ({ω | (fun _ => True) (X_D run ω)}).indicator (run.N i k s q) := by
        ext ω; simp
      rw [hEq, integral_ind_N_cond run hx k k q s q i (fun _ => True) hprev0]
      have hcond1 : I.chain.condProb (fun _ => True) (fun d => I.chain.prev d k = q) = 1 := by
        unfold DemandChain.condProb
        have hnum : I.chain.prob (fun d => True ∧ I.chain.prev d k = q) =
            I.chain.prob (fun d => I.chain.prev d k = q) := by
          unfold DemandChain.prob; refine Finset.sum_congr rfl fun d _ => by simp
        have hpos : I.chain.prob (fun d => I.chain.prev d k = q) ≠ 0 := by
          have h1 : Eprev = {ω | I.chain.prev (X_D run ω) k = q} := by ext ω; rfl
          rw [← measureReal_D_event run, ← h1]
          exact ENNReal.toReal_ne_zero.mpr ⟨hprev0, measure_ne_top P _⟩
        rw [hnum, div_self hpos]
      rw [hcond1, one_mul]
    have hEZ : ∫ ω, Z ω ∂Q ≤ γ * (I.c i : ℝ) := by
      have hadd : ∫ ω, Z ω ∂Q = (∫ ω, run.U i (k : ℕ) ω ∂Q) +
          ∫ ω, (∑ s ∈ Finset.Iic t, run.N i k s q ω) ∂Q :=
        integral_add
          (integrable_finsetSum _ fun ℓ _ => integrable_finsetSum _ fun s _ =>
            integrable_finsetSum _ fun p _ => hint_psiN ℓ s p)
          (integrable_finsetSum _ fun s _ => hint_N k s q)
      rw [hadd, hint_U, hint_cur]
      have hcap := hx.capacity i k t q
      have hfactor :
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s, ∑ p,
              I.chain.condProb (I.chain.reach ℓ s p) (fun d => I.chain.prev d k = q) *
                ∑ j : J, (I.a i j : ℝ) * (γ * x ℓ j s p)) +
            (∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * (γ * x k j s q)) =
          γ * ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j : J,
              (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
                x ℓ j s p) +
            ∑ s ∈ Finset.Iic t, ∑ j : J, (I.a i j : ℝ) * x k j s q) := by
        rw [mul_add]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr (by ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) fun ℓ hℓ => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
          have hℓk : ℓ < k := hℓ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [condProb_earlier_eq I.chain hε hmin hℓk s p t q, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left hcap run.gamma_mem.1
    have hc_pos : (0 : ℝ) < (I.c i : ℝ) := by
      have : (1 : ℝ) ≤ (I.c i : ℝ) := by exact_mod_cast hc i
      linarith
    have hmul : (I.c i : ℝ) * Q.real (run.overBudget i k t q) ≤ (I.c i : ℝ) * γ := by
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
lemma neg_revenue_zero_of_isOptimal (hx : I.IsOptimal x)
    (k : Fin K) (j : J) (t q : Fin T)
    (hpos : 0 < I.chain.prob (I.chain.reach k t q)) (hf : I.f j < 0) :
    x k j t q = 0 := by
  let x' : Fin K → J → Fin T → Fin T → ℝ :=
    fun k' j' t' q' => if k' = k ∧ j' = j ∧ t' = t ∧ q' = q then 0 else x k' j' t' q'
  have hx'_le : ∀ k' j' t' q', x' k' j' t' q' ≤ x k' j' t' q' := fun k' j' t' q' => by
    simp only [x']
    split_ifs
    · exact hx.1.nonneg k' j' t' q'
    · exact le_rfl
  have hx'_feas : I.Feasible x' := {
    nonneg := fun k' j' t' q' => by
      simp only [x']; split_ifs <;> [exact le_rfl; exact hx.1.nonneg k' j' t' q']
    le_lam := fun k' j' t' q' => le_trans (hx'_le k' j' t' q') (hx.1.le_lam k' j' t' q')
    capacity := fun i k' t' q' => by
      refine le_trans (add_le_add ?_ ?_) (hx.1.capacity i k' t' q')
      · refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j' _ => ?_
        refine mul_le_mul_of_nonneg_left (hx'_le ℓ j' s p) ?_
        exact mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (prob_nonneg I.chain _) (prob_nonneg I.chain _))
      · refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j' _ =>
          mul_le_mul_of_nonneg_left (hx'_le k' j' s q') (Nat.cast_nonneg _)
  }
  have hdiff : I.objective x - I.objective x' =
      I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q := by
    unfold Instance.objective
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q]
        · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [x']
          · intro j' _ hj'; simp [x', hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q' _ hq'
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', hq']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t' _ ht'
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun q' _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', ht']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun t' _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun q' _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j' _ => by simp [x', hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : I.objective x' ≤ I.objective x := hx.2 x' hx'_feas
  have hnn : 0 ≤ I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q := by linarith
  have hx_nn := hx.1.nonneg k j t q
  by_contra hne
  have hx_pos : 0 < x k j t q := lt_of_le_of_ne hx_nn (Ne.symm hne)
  have hneg : I.f j * I.chain.prob (I.chain.reach k t q) * x k j t q < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hf hpos) hx_pos
  linarith

end MarkovBound

end SectionIAux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} (hc : ∀ i, 1 ≤ I.c i) {ε : ℝ} (hε : 0 < ε)
    (hmin : I.chain.Minorized ε) {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ} (hx : I.IsOptimal x)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) :
    (∀ i k t q, (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤ γ) ∧
    γ * (1 - I.L * γ) * I.objective x ≤ run.APX ∧
    (1 ≤ I.L → γ = 1 / (2 * I.L) →
      1 / (4 * I.L) * I.objective x ≤ run.APX ∧
      (0 < I.OPT → 1 / (4 * I.L) ≤ run.APX / I.objective x ∧
        run.APX / I.objective x ≤ run.APX / I.OPT)) := by
  have h1 : ∀ i k t q,
      (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤ γ :=
    fun i k t q => SectionIAux.overBudget_le_gamma run hc hε hmin hx.1 i k t q
  have h2 : γ * (1 - I.L * γ) * I.objective x ≤ run.APX := by
    rw [CalendarDependentRM.display_3 hx.1 run]
    unfold Instance.objective
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hpos : 0 < I.chain.prob (I.chain.reach k t q)
    · by_cases hf : 0 ≤ I.f j
      · have hd4 := CalendarDependentRM.display_4 run k t q j hpos
        have hG_ge : 1 - I.L * γ ≤
            (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} := by
          have hsum_le : ∑ i ∈ I.A j,
              (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) ≤
              I.L * γ := by
            calc ∑ i ∈ I.A j,
                  (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q)
                ≤ ∑ _i ∈ I.A j, γ := Finset.sum_le_sum fun i _ => h1 i k t q
              _ = ((I.A j).card : ℝ) * γ := by simp
              _ ≤ I.L * γ := by
                refine mul_le_mul_of_nonneg_right ?_ run.gamma_mem.1
                unfold Instance.L
                exact_mod_cast Finset.le_sup (f := fun j' => (I.A j').card) (Finset.mem_univ j)
          linarith [hd4.1, hd4.2.1, hd4.2.2.1, hd4.2.2.2]
        have hcoef_nn : 0 ≤ I.f j * I.chain.prob (I.chain.reach k t q) * (γ * x k j t q) :=
          mul_nonneg (mul_nonneg hf (le_of_lt hpos))
            (mul_nonneg run.gamma_mem.1 (hx.1.nonneg k j t q))
        have hmul := mul_le_mul_of_nonneg_left hG_ge hcoef_nn
        linarith
      · push Not at hf
        have hx0 := SectionIAux.neg_revenue_zero_of_isOptimal hx k j t q hpos hf
        simp [hx0]
    · have hp0 : I.chain.prob (I.chain.reach k t q) = 0 :=
        le_antisymm (not_lt.mp hpos) (SectionIAux.prob_nonneg I.chain _)
      simp [hp0]
  refine ⟨h1, h2, fun hL hγ => ?_⟩
  have hL_pos : (0 : ℝ) < I.L := by linarith
  have hval : γ * (1 - I.L * γ) = 1 / (4 * I.L) := by
    rw [hγ]
    field_simp [ne_of_gt hL_pos]
    ring
  have h3 : 1 / (4 * I.L) * I.objective x ≤ run.APX := by
    rwa [hval] at h2
  refine ⟨h3, fun hOPT => ?_⟩
  have hOPT_le : I.OPT ≤ I.objective x := (CalendarDependentRM.theorem_3_1 I).2 x hx
  have hobj_pos : 0 < I.objective x := lt_of_lt_of_le hOPT hOPT_le
  have hratio1 : 1 / (4 * I.L) ≤ run.APX / I.objective x :=
    (le_div_iff₀ hobj_pos).mpr h3
  have hAPX_nn : 0 ≤ run.APX := by
    have h4L : (0 : ℝ) ≤ 1 / (4 * I.L) := by positivity
    exact le_trans (mul_nonneg h4L (le_of_lt hobj_pos)) h3
  have hratio2 : run.APX / I.objective x ≤ run.APX / I.OPT :=
    div_le_div_of_nonneg_left hAPX_nn hOPT hOPT_le
  exact ⟨hratio1, hratio2⟩
