-- Prove2me | solution 1 for GMCPBandit.Regret.whole_sample_azuma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:47:50.383305+00:00
-- url     : https://prove2.me/submissions/04ede708-f5fa-4007-ac0c-626d42df8bec

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_81.hex_83.Thm_GMCPBandit_Regret_cond_subgaussian_step
import Theorems.hex_16.hex_c1.Thm_GMCPBandit_Regret_measurable_armHistory

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma az_indep_rearrange {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (hA : Measurable A) (hB : Measurable B)
    (hC : Measurable C) (h1 : IndepFun A (fun ω => (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω => (A ω, C ω)) B P := by
  have hAC : IndepFun A C P := h1.comp measurable_id measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC).aemeasurable hB.aemeasurable]
  have m1 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable
    (hB.prodMk hC).aemeasurable).mp h1
  have m2 := (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable).mp h2
  have m3 := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hC.aemeasurable).mp hAC
  rw [m3]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  set e : α × β × γ → (α × γ) × β := fun p => ((p.1, p.2.2), p.2.1) with he
  have hem : Measurable e :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  have hW : MeasurableSet (e ⁻¹' (s ×ˢ t)) := hem (hs.prod ht)
  have hABC : Measurable (fun ω => (A ω, (B ω, C ω))) := hA.prodMk (hB.prodMk hC)
  rw [Measure.map_apply ((hA.prodMk hC).prodMk hB) (hs.prod ht)]
  have : (fun ω => ((A ω, C ω), B ω)) ⁻¹' (s ×ˢ t) =
      (fun ω => (A ω, (B ω, C ω))) ⁻¹' (e ⁻¹' (s ×ˢ t)) := by ext ω; simp [he]
  rw [this, ← Measure.map_apply hABC hW, m1, m2, Measure.prod_apply hW]
  have hslice : ∀ a, Prod.mk a ⁻¹' (e ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk a ⁻¹' s) := by
    intro a; ext ⟨b, c⟩; simp [he, and_comm]
  simp_rw [hslice, Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs, mul_comm]

/-- one time's primitives -/
abbrev AzZ (d K : ℕ) := (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K

/-- the past before `t` (times `1 ≤ s < t`), default elsewhere -/
private noncomputable def azPast {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ℕ → AzZ d K :=
  fun s => if 1 ≤ s ∧ s < t then (X s ω, R s ω, V s ω, A s ω) else (0, 0, 0, 0)

/-- the history at time `t`: the past and the current coins -/
private noncomputable def azHist {Ω : Type*} {d K : ℕ} [NeZero K] (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    (ℕ → AzZ d K) × ℝ × Fin K :=
  (azPast X R V A t ω, V t ω, A t ω)

private lemma az_measurable_past {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hX : ∀ t, 1 ≤ t → Measurable (X t)) (hR : ∀ t, 1 ≤ t → Measurable (R t))
    (hV : ∀ t, 1 ≤ t → Measurable (V t)) (hA : ∀ t, 1 ≤ t → Measurable (A t)) (t : ℕ) :
    Measurable (azPast X R V A t) := by
  refine measurable_pi_lambda _ fun s => ?_
  unfold azPast
  by_cases hs : 1 ≤ s ∧ s < t
  · simp only [hs, and_self, if_true]
    exact (hX s hs.1).prodMk ((hR s hs.1).prodMk ((hV s hs.1).prodMk (hA s hs.1)))
  · simp only [hs, if_false]
    exact measurable_const

private lemma az_indep_hist {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (t : ℕ) (ht : 1 ≤ t) :
    IndepFun (azHist X R V A t) (fun ω => (X t ω, R t ω)) P := by
  classical
  have hXm := hprim.measurable_X
  have hRm := hprim.measurable_R
  have hVm := hprim.coins.measurable_V
  have hAm := hprim.coins.measurable_A
  set Z : ℕ → Ω → AzZ d K := fun i ω => (X (i + 1) ω, R (i + 1) ω, V (i + 1) ω, A (i + 1) ω)
    with hZ
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    (hXm _ (by omega)).prodMk ((hRm _ (by omega)).prodMk ((hVm _ (by omega)).prodMk
      (hAm _ (by omega))))
  have hdis : Disjoint (Finset.range (t - 1)) {t - 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hind := hprim.iIndep_time.indepFun_finset (Finset.range (t - 1)) {t - 1} hdis hZm
  -- the past as a function of the times in `range (t - 1)`
  set Φ : (Finset.range (t - 1) → AzZ d K) → ℕ → AzZ d K := fun f s =>
    if h : 1 ≤ s ∧ s < t then f ⟨s - 1, Finset.mem_range.mpr (by omega)⟩ else (0, 0, 0, 0)
    with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_pi_lambda _ fun s => ?_
    by_cases h : 1 ≤ s ∧ s < t
    · simp only [hΦ, h, and_self, dif_pos]
      exact measurable_pi_apply _
    · simp only [hΦ, h, dif_neg, not_false_eq_true]
      exact measurable_const
  set Ψ : (({t - 1} : Finset ℕ) → AzZ d K) → ((Fin d → ℝ) × (Fin K → ℝ)) × (ℝ × Fin K) :=
    fun f => (((f ⟨t - 1, Finset.mem_singleton_self _⟩).1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.1),
      ((f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.1,
      (f ⟨t - 1, Finset.mem_singleton_self _⟩).2.2.2))
    with hΨ
  have hΨm : Measurable Ψ := by
    have h0 : Measurable (fun f : ({t - 1} : Finset ℕ) → AzZ d K =>
        f ⟨t - 1, Finset.mem_singleton_self _⟩) := measurable_pi_apply _
    exact (h0.fst.prodMk h0.snd.fst).prodMk (h0.snd.snd.fst.prodMk h0.snd.snd.snd)
  have h1 := hind.comp hΦm hΨm
  have hpast : (Φ ∘ fun ω (i : Finset.range (t - 1)) => Z i ω) = azPast X R V A t := by
    funext ω s
    simp only [Function.comp_apply, hΦ, azPast, hZ]
    by_cases h : 1 ≤ s ∧ s < t
    · rw [dif_pos h, if_pos h]
      simp only [Nat.sub_add_cancel h.1]
    · rw [dif_neg h, if_neg h]
  have hcur : (Ψ ∘ fun ω (i : ({t - 1} : Finset ℕ)) => Z i ω) =
      fun ω => ((X t ω, R t ω), (V t ω, A t ω)) := by
    funext ω
    simp only [Function.comp_apply, hΨ, hZ, Nat.sub_add_cancel ht]
  rw [hpast, hcur] at h1
  have h2 := az_indep_rearrange (az_measurable_past X R V A hXm hRm hVm hAm t)
    ((hXm t ht).prodMk (hRm t ht)) ((hVm t ht).prodMk (hAm t ht)) h1 (hprim.indep_XR_VA t ht)
  exact h2


private lemma az_randomSet_congr1 {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma az_wholeSet_congr1 {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma az_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma az_mem_randomSet {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma az_mem_wholeSet {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, 1 ≤ s ∧ s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1

private lemma az_banditStep_congr1 {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (ht : 1 ≤ t) (x x' : ℕ → Fin d → ℝ)
    (y y' : ℕ → ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hy : ∀ s, 1 ≤ s → s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s)
    (hp : ∀ s, 1 ≤ s → s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    az_randomSet_congr1 _ _ _ _ _ k _ (fun s h1 hs => ⟨hv s h1 (by omega), hu s h1 (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    az_wholeSet_congr1 _ _ k _ (fun s h1 hs => hp s h1 (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine az_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := az_mem_randomSet _ _ _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine az_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := az_mem_wholeSet _ _ _ s hs
    exact ⟨hx s h1.1 (by omega), hy s h1.1 (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t ht le_rfl, hu t ht le_rfl, hx t ht le_rfl]

private lemma az_arm_causal1 {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (t : ℕ)
    (hx : ∀ s, 1 ≤ s → s ≤ t → x s = x' s) (hr : ∀ s, 1 ≤ s → s + 1 ≤ t → r s = r' s)
    (hv : ∀ s, 1 ≤ s → s ≤ t → v s = v' s) (hu : ∀ s, 1 ≤ s → s ≤ t → u s = u' s) :
    armHistory ν g sel tb θ x r v u t = armHistory ν g sel tb θ x' r' v' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s h1 hs => hx s h1 (by omega)) (fun s h1 hs => hr s h1 (by omega))
      (fun s h1 hs => hv s h1 (by omega)) (fun s h1 hs => hu s h1 (by omega))
    rw [armHistory.eq_2, armHistory.eq_2, ih']
    congr 1
    refine az_banditStep_congr1 ν g sel tb θ (t + 1) (by omega) x x' _ _ v v' u u' _ _ hx ?_ hv hu
      (fun _ _ _ => rfl)
    intro s h1 hs
    rw [hr s h1 hs]

private lemma az_hist_stable {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x : ℕ → Fin d → ℝ) (r : ℕ → Fin K → ℝ)
    (v : ℕ → ℝ) (u : ℕ → Fin K) (t : ℕ) :
    ∀ s, s ≤ t → armHistory ν g sel tb θ x r v u t s = armHistory ν g sel tb θ x r v u s s := by
  induction t with
  | zero => intro s hs; rw [Nat.le_zero.mp hs]
  | succ t ih =>
    intro s hs
    by_cases h : s = t + 1
    · rw [h]
    · rw [armHistory.eq_2, Function.update_of_ne h]
      exact ih s (by omega)

/-- the input sequences rebuilt from a history at time `t` and a covariate at time `t` -/
private noncomputable def azRec {d K : ℕ} (t : ℕ) (p : ((ℕ → AzZ d K) × ℝ × Fin K) × (Fin d → ℝ)) :
    (ℕ → Fin d → ℝ) × (ℕ → Fin K → ℝ) × (ℕ → ℝ) × (ℕ → Fin K) :=
  (fun s => if s = t then p.2 else (p.1.1 s).1,
   fun s => (p.1.1 s).2.1,
   fun s => if s = t then p.1.2.1 else (p.1.1 s).2.2.1,
   fun s => if s = t then p.1.2.2 else (p.1.1 s).2.2.2)

private lemma az_measurable_rec {d K : ℕ} (t : ℕ) : Measurable (azRec (d := d) (K := K) t) := by
  have hh : ∀ s, Measurable (fun p : ((ℕ → AzZ d K) × ℝ × Fin K) × (Fin d → ℝ) => p.1.1 s) :=
    fun s => (measurable_pi_apply s).comp (measurable_fst.comp measurable_fst)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
  · refine measurable_pi_lambda _ fun s => ?_
    by_cases h : s = t
    · simp only [h, if_true]; exact measurable_snd
    · simp only [h, if_false]; exact (hh s).fst
  · exact measurable_pi_lambda _ fun s => (hh s).snd.fst
  · refine measurable_pi_lambda _ fun s => ?_
    by_cases h : s = t
    · simp only [h, if_true]; exact (measurable_snd.comp measurable_fst).fst
    · simp only [h, if_false]; exact (hh s).snd.snd.fst
  · refine measurable_pi_lambda _ fun s => ?_
    by_cases h : s = t
    · simp only [h, if_true]; exact (measurable_snd.comp measurable_fst).snd
    · simp only [h, if_false]; exact (hh s).snd.snd.snd

private lemma az_arm_past {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t s : ℕ) (h1 : 1 ≤ s) (hs : s ≤ t) :
    arm ν g sel tb θ X R V A ω s =
      armHistory ν g sel tb θ (azRec (t + 1) (azHist X R V A (t + 1) ω, 0)).1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, 0)).2.1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, 0)).2.2.1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, 0)).2.2.2 t s := by
  unfold arm
  rw [← az_hist_stable ν g sel tb θ _ _ _ _ t s hs]
  refine congrFun (az_arm_causal1 ν g sel tb θ _ _ _ _ _ _ _ _ t ?_ ?_ ?_ ?_) s <;>
  · intro s' h1' hs'
    have hne : s' ≠ t + 1 := by omega
    have hp : 1 ≤ s' ∧ s' < t + 1 := ⟨h1', by omega⟩
    have hle : s' ≤ t := by omega
    simp [azRec, azHist, azPast, hne, hp, hle, h1']

private lemma az_arm_now {Ω : Type*} {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (sel : WLSelector d) (tb : ArgmaxRule K) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) :
    arm ν g sel tb θ X R V A ω (t + 1) =
      armHistory ν g sel tb θ (azRec (t + 1) (azHist X R V A (t + 1) ω, X (t + 1) ω)).1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, X (t + 1) ω)).2.1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, X (t + 1) ω)).2.2.1
        (azRec (t + 1) (azHist X R V A (t + 1) ω, X (t + 1) ω)).2.2.2 (t + 1) (t + 1) := by
  unfold arm
  refine congrFun (az_arm_causal1 ν g sel tb θ _ _ _ _ _ _ _ _ (t + 1) ?_ ?_ ?_ ?_) (t + 1)
  · intro s' h1' hs'
    by_cases hne : s' = t + 1
    · subst hne; simp [azRec]
    · have hp : 1 ≤ s' ∧ s' < t + 1 := ⟨h1', by omega⟩
      have hle : s' ≤ t := by omega
      simp [azRec, azHist, azPast, hne, hp, hle, h1']
  · intro s' h1' hs'
    have hp : 1 ≤ s' ∧ s' < t + 1 := ⟨h1', by omega⟩
    have hle : s' ≤ t := by omega
    simp [azRec, azHist, azPast, hp, hle, h1']
  · intro s' h1' hs'
    by_cases hne : s' = t + 1
    · subst hne; simp [azRec, azHist]
    · have hp : 1 ≤ s' ∧ s' < t + 1 := ⟨h1', by omega⟩
      have hle : s' ≤ t := by omega
      simp [azRec, azHist, azPast, hne, hp, hle, h1']
  · intro s' h1' hs'
    by_cases hne : s' = t + 1
    · subst hne; simp [azRec, azHist]
    · have hp : 1 ≤ s' ∧ s' < t + 1 := ⟨h1', by omega⟩
      have hle : s' ≤ t := by omega
      simp [azRec, azHist, azPast, hne, hp, hle, h1']


private lemma az_measurable_hist {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} [NeZero K]
    (P : Measure Ω) (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (t : ℕ) (ht : 1 ≤ t) :
    Measurable (azHist X R V A t) :=
  (az_measurable_past X R V A hprim.measurable_X hprim.measurable_R hprim.coins.measurable_V
    hprim.coins.measurable_A t).prodMk ((hprim.coins.measurable_V t ht).prodMk
    (hprim.coins.measurable_A t ht))

private lemma az_mgf {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ)
    (hglm : IsGLMFamily ν g Rmax) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (ψ : (Fin d → ℝ) → ℝ → ℝ)
    (hψ : Measurable (Function.uncurry ψ)) (c l : ℝ) (hc0 : 0 ≤ c)
    (hmgf : ∀ x ∈ 𝒳, ∫⁻ r, ENNReal.ofReal (Real.exp (l * ψ x r)) *
      ENNReal.ofReal (g r (x ⬝ᵥ β k)) ∂ν ≤ ENNReal.ofReal (Real.exp c)) :
    ∀ t : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ s ∈ Finset.Icc 1 t,
        (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * (l * ψ (X s ω) (R s ω k)))) ∂P ≤
      ENNReal.ofReal (Real.exp (t * c)) := by
  classical
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    set aA : ℕ → ℕ → ℕ → ((ℕ → AzZ d K) × ℝ × Fin K) × (Fin d → ℝ) → Fin K := fun m n s p =>
      armHistory ν g sel tb θ (azRec m p).1 (azRec m p).2.1 (azRec m p).2.2.1 (azRec m p).2.2.2 n s
      with haA
    have haAm : ∀ m n s, Measurable (aA m n s) := fun m n s =>
      (measurable_pi_apply s).comp ((measurable_armHistory ν g Rmax b hglm sel hsel tb htb θ
        n).comp (az_measurable_rec m))
    set φ : (ℕ → AzZ d K) × ℝ × Fin K → ℝ := fun h => ∑ s ∈ Finset.Icc 1 t,
      (if aA (t + 1) t s (h, 0) = k then (1 : ℝ) else 0) * (l * ψ (h.1 s).1 ((h.1 s).2.1 k)) with hφ
    -- note: aA (t+1) s uses the history up to `s`; we use stability to identify it
    have hφm : Measurable φ := by
      refine Finset.measurable_sum _ fun s _ => Measurable.mul ?_ ?_
      · refine Measurable.ite ?_ measurable_const measurable_const
        exact ((haAm (t + 1) t s).comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton k)
      · refine measurable_const.mul ?_
        have hs : Measurable (fun h : (ℕ → AzZ d K) × ℝ × Fin K => h.1 s) :=
          (measurable_pi_apply s).comp measurable_fst
        have := hψ.comp (hs.fst.prodMk ((measurable_pi_apply k).comp hs.snd.fst))
        exact this
    set E : Set (((ℕ → AzZ d K) × ℝ × Fin K) × (Fin d → ℝ)) :=
      {p | aA (t + 1) (t + 1) (t + 1) p = k} with hE
    have hEm : MeasurableSet E := (haAm (t + 1) (t + 1) (t + 1)) (measurableSet_singleton k)
    have ht1 : 1 ≤ t + 1 := by omega
    -- the sum up to t as a function of the history at time t+1
    have hpast : ∀ ω, φ (azHist X R V A (t + 1) ω) = ∑ s ∈ Finset.Icc 1 t,
        (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * (l * ψ (X s ω) (R s ω k)) := by
      intro ω
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have h1 : aA (t + 1) t s (azHist X R V A (t + 1) ω, 0) = arm ν g sel tb θ X R V A ω s :=
        (az_arm_past ν g sel tb θ X R V A ω t s hs'.1 hs'.2).symm
      have h2 : (azHist X R V A (t + 1) ω).1 s = (X s ω, R s ω, V s ω, A s ω) := by
        simp only [azHist, azPast]
        rw [if_pos ⟨hs'.1, by omega⟩]
      rw [h1, h2]
    have hnow : ∀ ω, E.indicator (fun _ => (1 : ℝ)) (azHist X R V A (t + 1) ω, X (t + 1) ω) =
        if arm ν g sel tb θ X R V A ω (t + 1) = k then 1 else 0 := by
      intro ω
      rw [az_arm_now ν g sel tb θ X R V A ω t]
      simp only [Set.indicator_apply, hE, Set.mem_ofPred_eq, haA]
    have hsum : ∀ ω, ∑ s ∈ Finset.Icc 1 (t + 1),
        (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * (l * ψ (X s ω) (R s ω k)) =
        φ (azHist X R V A (t + 1) ω) + E.indicator (fun _ => (1 : ℝ))
          (azHist X R V A (t + 1) ω, X (t + 1) ω) * (l * ψ (X (t + 1) ω) (R (t + 1) ω k)) := by
      intro ω
      rw [Finset.sum_Icc_succ_top (by omega), hpast, hnow]
    simp_rw [hsum]
    have hind : IndepFun (azHist X R V A (t + 1)) (fun ω => (X (t + 1) ω, R (t + 1) ω k)) P := by
      have := (az_indep_hist P 𝒳 PX ν g β Rmax X R V A hprim (t + 1) ht1).comp measurable_id
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
      exact this
    have hstep := cond_subgaussian_step P 𝒳 PX ν g Rmax hglm (β k) (azHist X R V A (t + 1))
      (X (t + 1)) (fun ω => R (t + 1) ω k)
      (az_measurable_hist P 𝒳 PX ν g β Rmax X R V A hprim (t + 1) ht1)
      (hprim.measurable_X (t + 1) ht1)
      ((measurable_pi_apply k).comp (hprim.measurable_R (t + 1) ht1)) hind
      (hprim.law_XR (t + 1) ht1 k) hprim.measurableSet_domain (hprim.mem_domain (t + 1) ht1)
      φ hφm E hEm (fun x r => l * ψ x r) (measurable_const.mul hψ) c hc0 hmgf
    refine hstep.trans ?_
    simp_rw [hpast]
    calc ENNReal.ofReal (Real.exp c) * ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ s ∈ Finset.Icc 1 t,
          (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * (l * ψ (X s ω) (R s ω k)))) ∂P
        ≤ ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (t * c)) := mul_le_mul_right ih _
      _ = ENNReal.ofReal (Real.exp (↑(t + 1) * c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; push_cast; ring

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax b : ℝ)
    (hglm : IsGLMFamily ν g Rmax) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (k : Fin K) (ψ : (Fin d → ℝ) → ℝ → ℝ)
    (hψ : Measurable (Function.uncurry ψ)) (M : ℝ) (hM : 0 < M)
    (hmgf : ∀ x ∈ 𝒳, ∀ l : ℝ, ∫⁻ r, ENNReal.ofReal (Real.exp (l * ψ x r)) *
      ENNReal.ofReal (g r (x ⬝ᵥ β k)) ∂ν ≤ ENNReal.ofReal (Real.exp (M ^ 2 * l ^ 2 / 2)))
    (T : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    P {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k)} ≤
      ENNReal.ofReal (Real.exp (-τ ^ 2 / (2 * T * M ^ 2))) := by
  classical
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · subst hT0
    simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
  set l : ℝ := τ / (T * M ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  set c : ℝ := M ^ 2 * l ^ 2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hmgfT := az_mgf 𝒳 PX ν g β Rmax b hglm P X R V A hprim sel hsel tb htb θ k ψ hψ c l hc0
    (fun x hx => hmgf x hx l) T
  -- the sum over the whole sample as a sum over times
  have hws : ∀ ω, ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k) =
      ∑ s ∈ Finset.Icc 1 T, (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) *
        ψ (X s ω) (R s ω k) := by
    intro ω
    unfold wholeSet
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  set F : Ω → ENNReal := fun ω => ENNReal.ofReal (Real.exp (∑ s ∈ Finset.Icc 1 T,
    (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * (l * ψ (X s ω) (R s ω k)))) with hF
  -- measurability of F through the history at time T+1
  have hFm : Measurable F := by
    set aA : ℕ → ℕ → ℕ → ((ℕ → AzZ d K) × ℝ × Fin K) × (Fin d → ℝ) → Fin K := fun m n s p =>
      armHistory ν g sel tb θ (azRec m p).1 (azRec m p).2.1 (azRec m p).2.2.1 (azRec m p).2.2.2 n s
      with haA
    have haAm : ∀ m n s, Measurable (aA m n s) := fun m n s =>
      (measurable_pi_apply s).comp ((measurable_armHistory ν g Rmax b hglm sel hsel tb htb θ
        n).comp (az_measurable_rec m))
    have hH := az_measurable_hist P 𝒳 PX ν g β Rmax X R V A hprim (T + 1) (by omega)
    have hF' : F = fun ω => ENNReal.ofReal (Real.exp (∑ s ∈ Finset.Icc 1 T,
        (if aA (T + 1) T s (azHist X R V A (T + 1) ω, 0) = k then (1 : ℝ) else 0) *
          (l * ψ ((azHist X R V A (T + 1) ω).1 s).1 (((azHist X R V A (T + 1) ω).1 s).2.1 k)))) := by
      funext ω
      simp only [hF]
      congr 2
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have h1 : aA (T + 1) T s (azHist X R V A (T + 1) ω, 0) = arm ν g sel tb θ X R V A ω s :=
        (az_arm_past ν g sel tb θ X R V A ω T s hs'.1 hs'.2).symm
      have h2 : (azHist X R V A (T + 1) ω).1 s = (X s ω, R s ω, V s ω, A s ω) := by
        simp only [azHist, azPast]
        rw [if_pos ⟨hs'.1, by omega⟩]
      rw [h1, h2]
    rw [hF']
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Finset.measurable_sum _ fun s _ => Measurable.mul ?_ ?_
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact ((haAm (T + 1) T s).comp (hH.prodMk measurable_const)) (measurableSet_singleton k)
    · refine measurable_const.mul ?_
      have hs : Measurable (fun ω => (azHist X R V A (T + 1) ω).1 s) :=
        (measurable_pi_apply s).comp (measurable_fst.comp hH)
      have := hψ.comp (hs.fst.prodMk ((measurable_pi_apply k).comp hs.snd.fst))
      exact this
  have hsub : {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k)} ⊆
      {ω | ENNReal.ofReal (Real.exp (l * τ)) ≤ F ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hws] at hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : ∑ s ∈ Finset.Icc 1 T, (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) *
        (l * ψ (X s ω) (R s ω k)) = l * ∑ s ∈ Finset.Icc 1 T,
          (if arm ν g sel tb θ X R V A ω s = k then (1 : ℝ) else 0) * ψ (X s ω) (R s ω k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hω hl0
  calc P {ω | τ ≤ ∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k T, ψ (X s ω) (R s ω k)}
      ≤ P {ω | ENNReal.ofReal (Real.exp (l * τ)) ≤ F ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (Real.exp (l * τ)) :=
        meas_ge_le_lintegral_div hFm.aemeasurable
          (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (T * c)) / ENNReal.ofReal (Real.exp (l * τ)) :=
        ENNReal.div_le_div_right hmgfT _
    _ = ENNReal.ofReal (Real.exp (-τ ^ 2 / (2 * T * M ^ 2))) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2
        rw [hc, hl]
        field_simp
        ring

