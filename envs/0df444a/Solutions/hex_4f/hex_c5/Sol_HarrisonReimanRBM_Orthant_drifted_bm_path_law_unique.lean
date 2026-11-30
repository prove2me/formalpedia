-- Prove2me | solution 1 for HarrisonReimanRBM.Orthant.drifted_bm_path_law_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:18.07917+00:00
-- url     : https://prove2.me/submissions/5c0a9e95-e363-45e6-bd59-88d951899828

import Mathlib
import Definitions.hex_17.hex_fa.Def_Reiman84_QueueLength_Paths
import Definitions.hex_4d.hex_23.Def_HarrisonReimanRBM_Orthant_Basic
import Definitions.hex_57.hex_0a.Def_HarrisonReimanRBM_Orthant_Process

open MeasureTheory ProbabilityTheory Reiman84.QueueLength Filter Topology
open scoped BoundedContinuousFunction

namespace RBMLaw

lemma dual_eq_dot {K : ℕ} (L : StrongDual ℝ (Fin K → ℝ)) (v : Fin K → ℝ) :
    L v = (fun j => L (Pi.single j 1)) ⬝ᵥ v := by
  conv_lhs => rw [show v = ∑ j, v j • Pi.single j (1 : ℝ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, dotProduct, mul_comm]

lemma incr_law {K : ℕ} {b : Fin K → ℝ} {A : Matrix (Fin K) (Fin K) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ → Fin K → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → ℝ → Fin K → ℝ}
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ')
    {a c a' c' : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (ha' : 0 ≤ a') (hac' : a' ≤ c')
    (h : c - a = c' - a') :
    P.map (fun ω => ξ ω c - ξ ω a) = P'.map (fun ω => ξ' ω c' - ξ' ω a') := by
  have := hξ.1; have := hξ'.1
  have m1 : Measurable (fun ω => ξ ω c - ξ ω a) := (hξ.2.1 c).sub (hξ.2.1 a)
  have m2 : Measurable (fun ω => ξ' ω c' - ξ' ω a') := (hξ'.2.1 c').sub (hξ'.2.1 a')
  have := Measure.isProbabilityMeasure_map (μ := P) m1.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P') m2.aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, charFunDual_apply, integral_map m1.aemeasurable (by fun_prop),
    integral_map m2.aemeasurable (by fun_prop)]
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin K → ℝ, ∀ v, L v = θ ⬝ᵥ v := ⟨_, dual_eq_dot L⟩
  simp_rw [hθ, mul_comm _ Complex.I]
  rw [hξ.2.2.2.2.2 a c ha hac, hξ'.2.2.2.2.2 a' c' ha' hac', h]


noncomputable def gt (n k : ℕ) : ℝ := (k : ℝ) / 2 ^ n

lemma gt_nonneg (n k : ℕ) : 0 ≤ gt n k := by unfold gt; positivity

lemma gt_mono (n : ℕ) : Monotone (gt n) := by
  intro a c h; unfold gt; gcongr

lemma incvec_law {K : ℕ} {b : Fin K → ℝ} {A : Matrix (Fin K) (Fin K) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ → Fin K → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → ℝ → Fin K → ℝ}
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') (n N : ℕ) :
    P.map (fun ω (i : Fin N) => ξ ω (gt n (i.succ : ℕ)) - ξ ω (gt n (i.castSucc : ℕ))) =
      P'.map (fun ω (i : Fin N) => ξ' ω (gt n (i.succ : ℕ)) - ξ' ω (gt n (i.castSucc : ℕ))) := by
  have := hξ.1; have := hξ'.1
  have hmono : Monotone (fun j : Fin (N + 1) => gt n (j : ℕ)) :=
    fun a c h => gt_mono n (by exact_mod_cast h)
  have h1 := hξ.2.2.2.2.1 N (fun j : Fin (N + 1) => gt n (j : ℕ)) (gt_nonneg n _) hmono
  have h2 := hξ'.2.2.2.2.1 N (fun j : Fin (N + 1) => gt n (j : ℕ)) (gt_nonneg n _) hmono
  have hm1 : ∀ i : Fin N, AEMeasurable
      (fun ω => ξ ω (gt n (i.succ : ℕ)) - ξ ω (gt n (i.castSucc : ℕ))) P :=
    fun i => ((hξ.2.1 _).sub (hξ.2.1 _)).aemeasurable
  have hm2 : ∀ i : Fin N, AEMeasurable
      (fun ω => ξ' ω (gt n (i.succ : ℕ)) - ξ' ω (gt n (i.castSucc : ℕ))) P' :=
    fun i => ((hξ'.2.1 _).sub (hξ'.2.1 _)).aemeasurable
  replace h1 := (iIndepFun_iff_map_fun_eq_pi_map hm1).1 h1
  replace h2 := (iIndepFun_iff_map_fun_eq_pi_map hm2).1 h2
  rw [h1, h2]
  congr 1; funext i
  exact incr_law hξ hξ' (gt_nonneg _ _) (gt_mono n (by simp)) (gt_nonneg _ _)
    (gt_mono n (by simp)) rfl

def Lsum {K N : ℕ} (d : Fin N → Fin K → ℝ) (k : Fin (N + 1)) : Fin K → ℝ :=
  ∑ i : Fin N, if (i : ℕ) < (k : ℕ) then d i else 0

lemma measurable_Lsum {K N : ℕ} : Measurable (@Lsum K N) := by
  apply measurable_pi_lambda
  intro k
  apply Finset.measurable_sum
  intro i _
  by_cases h : (i : ℕ) < (k : ℕ)
  · simp only [h, if_true]; exact measurable_pi_apply i
  · simp only [h, if_false]; exact measurable_const

lemma grid_eq_Lsum {K : ℕ} (w : ℝ → Fin K → ℝ) (hw : w 0 = 0) (n N : ℕ) (k : Fin (N + 1)) :
    w (gt n k) = Lsum (fun i : Fin N => w (gt n (i.succ : ℕ)) - w (gt n (i.castSucc : ℕ))) k := by
  have hk : (k : ℕ) ≤ N := Nat.lt_succ_iff.1 k.2
  have hf : (Finset.range N).filter (fun i => i < (k : ℕ)) = Finset.range k := by
    ext i; simp; omega
  calc w (gt n k) = ∑ i ∈ Finset.range k, (w (gt n (i + 1)) - w (gt n i)) := by
        rw [Finset.sum_range_sub (fun i => w (gt n i))]; simp [gt, hw]
    _ = ∑ i ∈ Finset.range N, (if i < (k : ℕ) then w (gt n (i + 1)) - w (gt n i) else 0) := by
        rw [← Finset.sum_filter, hf]
    _ = ∑ i : Fin N, (if (i : ℕ) < (k : ℕ) then w (gt n ((i : ℕ) + 1)) - w (gt n i) else 0) :=
        (Fin.sum_univ_eq_sum_range
          (fun i => if i < (k : ℕ) then w (gt n (i + 1)) - w (gt n i) else 0) N).symm
    _ = _ := rfl

lemma grid_law {K : ℕ} {b : Fin K → ℝ} {A : Matrix (Fin K) (Fin K) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ → Fin K → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → ℝ → Fin K → ℝ}
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') (n N : ℕ) :
    P.map (fun ω (k : Fin (N + 1)) => ξ ω (gt n k)) =
      P'.map (fun ω (k : Fin (N + 1)) => ξ' ω (gt n k)) := by
  have e1 : (fun ω (k : Fin (N + 1)) => ξ ω (gt n k)) = Lsum ∘
      (fun ω (i : Fin N) => ξ ω (gt n (i.succ : ℕ)) - ξ ω (gt n (i.castSucc : ℕ))) := by
    funext ω k; exact grid_eq_Lsum (ξ ω) (hξ.2.2.1 ω) n N k
  have e2 : (fun ω (k : Fin (N + 1)) => ξ' ω (gt n k)) = Lsum ∘
      (fun ω (i : Fin N) => ξ' ω (gt n (i.succ : ℕ)) - ξ' ω (gt n (i.castSucc : ℕ))) := by
    funext ω k; exact grid_eq_Lsum (ξ' ω) (hξ'.2.2.1 ω) n N k
  have hm1 : Measurable
      (fun ω (i : Fin N) => ξ ω (gt n (i.succ : ℕ)) - ξ ω (gt n (i.castSucc : ℕ))) :=
    measurable_pi_lambda _ fun i => (hξ.2.1 _).sub (hξ.2.1 _)
  have hm2 : Measurable
      (fun ω (i : Fin N) => ξ' ω (gt n (i.succ : ℕ)) - ξ' ω (gt n (i.castSucc : ℕ))) :=
    measurable_pi_lambda _ fun i => (hξ'.2.1 _).sub (hξ'.2.1 _)
  rw [e1, e2, ← Measure.map_map measurable_Lsum hm1, ← Measure.map_map measurable_Lsum hm2,
    incvec_law hξ hξ' n N]


noncomputable def kr (n : ℕ) (x : ℝ) : ℕ := ⌊max x 0 * 2 ^ n⌋₊

lemma dy_tendsto {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ => gt n ⌊v * 2 ^ n⌋₊) atTop (𝓝 v) := by
  have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hg : Tendsto (fun n : ℕ => v - (1 / 2 : ℝ) ^ n) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hg tendsto_const_nhds
  · intro n
    simp only [gt]
    rw [le_div_iff₀ (h2 n)]
    have h3 := Nat.lt_floor_add_one (v * 2 ^ n)
    have h4 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    nlinarith
  · intro n
    simp only [gt]
    rw [div_le_iff₀ (h2 n)]
    exact Nat.floor_le (by positivity)

lemma path_tendsto {K : ℕ} {w : ℝ → Fin K → ℝ} (hw : ContinuousOn w (Set.Ici 0)) {v : ℝ}
    (hv : 0 ≤ v) : Tendsto (fun n : ℕ => w (gt n ⌊v * 2 ^ n⌋₊)) atTop (𝓝 (w v)) :=
  ((hw v (Set.mem_Ici.2 hv)).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨dy_tendsto hv, Eventually.of_forall fun n => gt_nonneg _ _⟩)

lemma tend_int {K : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ → Fin K → ℝ} (hm : ∀ t, Measurable fun ω => ξ ω t)
    (hc : ∀ ω, ContinuousOn (ξ ω) (Set.Ici 0)) (I : Finset ℝ)
    (f : (I → Fin K → ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, f (fun i : I => ξ ω (gt n (kr n i))) ∂P) atTop
      (𝓝 (∫ ω, f (fun i : I => ξ ω (max (i : ℝ) 0)) ∂P)) := by
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (f.continuous.measurable.comp
      (measurable_pi_lambda _ fun i => hm _)).aestronglyMeasurable
  · exact integrable_const _
  · intro n; exact Eventually.of_forall fun ω => f.norm_coe_le_norm _
  · exact Eventually.of_forall fun ω => (f.continuous.tendsto _).comp
      (tendsto_pi_nhds.2 fun i => path_tendsto (hc ω) (le_max_right _ _))

lemma int_eq {K : ℕ} {b : Fin K → ℝ} {A : Matrix (Fin K) (Fin K) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ → Fin K → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → ℝ → Fin K → ℝ}
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') (I : Finset ℝ)
    (f : (I → Fin K → ℝ) →ᵇ ℝ) (n : ℕ) :
    ∫ ω, f (fun i : I => ξ ω (gt n (kr n i))) ∂P =
      ∫ ω, f (fun i : I => ξ' ω (gt n (kr n i))) ∂P' := by
  set N := I.sup (kr n) with hN
  let Sel : (Fin (N + 1) → Fin K → ℝ) → (I → Fin K → ℝ) := fun g i =>
    g ⟨kr n i, Nat.lt_succ_of_le (Finset.le_sup (f := kr n) i.2)⟩
  have hSel : Measurable Sel := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hG : Measurable (fun ω (k : Fin (N + 1)) => ξ ω (gt n k)) :=
    measurable_pi_lambda _ fun k => hξ.2.1 _
  have hG' : Measurable (fun ω (k : Fin (N + 1)) => ξ' ω (gt n k)) :=
    measurable_pi_lambda _ fun k => hξ'.2.1 _
  have hfs : StronglyMeasurable (fun g => f (Sel g)) :=
    (f.continuous.measurable.comp hSel).stronglyMeasurable
  have h1 := integral_map (μ := P) hG.aemeasurable hfs.aestronglyMeasurable
  have h2 := integral_map (μ := P') hG'.aemeasurable hfs.aestronglyMeasurable
  rw [grid_law hξ hξ' n N] at h1
  exact h1.symm.trans h2

lemma fdd_clamp {K : ℕ} {b : Fin K → ℝ} {A : Matrix (Fin K) (Fin K) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ → Fin K → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → ℝ → Fin K → ℝ}
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') (I : Finset ℝ) :
    P.map (fun ω (i : I) => ξ ω (max (i : ℝ) 0)) =
      P'.map (fun ω (i : I) => ξ' ω (max (i : ℝ) 0)) := by
  have := hξ.1; have := hξ'.1
  have hV : Measurable (fun ω (i : I) => ξ ω (max (i : ℝ) 0)) :=
    measurable_pi_lambda _ fun i => hξ.2.1 _
  have hV' : Measurable (fun ω (i : I) => ξ' ω (max (i : ℝ) 0)) :=
    measurable_pi_lambda _ fun i => hξ'.2.1 _
  have := Measure.isProbabilityMeasure_map (μ := P) hV.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P') hV'.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hV.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hV'.aemeasurable f.continuous.aestronglyMeasurable]
  have T := tend_int (P := P) hξ.2.1 hξ.2.2.2.1 I f
  have T' := tend_int (P := P') hξ'.2.1 hξ'.2.2.2.1 I f
  simp_rw [int_eq hξ hξ' I f] at T
  exact tendsto_nhds_unique T T'

end RBMLaw

open RBMLaw in
theorem solution {K : ℕ} (b : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ → Fin K → ℝ)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (ξ' : Ω' → ℝ → Fin K → ℝ)
    (hξ : IsDriftedBM b A P ξ) (hξ' : IsDriftedBM b A P' ξ') :
    P.map (fun ω u => ξ ω (max u 0)) = P'.map (fun ω u => ξ' ω (max u 0)) := by
  have := hξ.1; have := hξ'.1
  have hm : Measurable (fun ω (u : ℝ) => ξ ω (max u 0)) :=
    measurable_pi_lambda _ fun u => hξ.2.1 _
  have hm' : Measurable (fun ω (u : ℝ) => ξ' ω (max u 0)) :=
    measurable_pi_lambda _ fun u => hξ'.2.1 _
  have := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P') hm'.aemeasurable
  refine MeasureTheory.ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
  have hc := MeasurableSet.cylinder (α := fun _ : ℝ => Fin K → ℝ) I hS
  rw [Measure.map_apply hm hc, Measure.map_apply hm' hc]
  have h := congrArg (fun μ : Measure (I → Fin K → ℝ) => μ S) (fdd_clamp hξ hξ' I)
  rw [Measure.map_apply (measurable_pi_lambda _ fun i => hξ.2.1 _) hS,
    Measure.map_apply (measurable_pi_lambda _ fun i => hξ'.2.1 _) hS] at h
  exact h
