-- Prove2me | solution 1 for GlobalTheory.TraceDiagonal.exists_partitions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:28.373884+00:00
-- url     : https://prove2.me/submissions/ce3e971b-9d87-4897-ab52-67a4c20614cc

import Mathlib
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Theorems.hex_07.hex_48.Thm_GlobalTheory_TraceDiagonal_norm_mean_sub_le
import Theorems.hex_a0.hex_48.Thm_GlobalTheory_TraceDiagonal_exists_partition
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ContinuousLinearMap Filter GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
open scoped InnerProductSpace Topology ComplexConjugate
open GlobalTheory GlobalTheory.TraceDiagonal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable [IsFiniteMeasure ν]
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : X → Y}
variable [SecondCountableTopology Y]
namespace GlobalTheory.TraceDiagonal
theorem _root_.solution (hs : Measurable s) {Ω : Set Y} (hΩ : IsCompact Ω) {E : Set X} (hE : MeasurableSet E)
    (hEΩ : E ⊆ s ⁻¹' Ω) :
    ∃ (n : ℕ → ℕ) (A : ∀ m, Fin (n m) → Set X), (∀ m i, MeasurableSet (A m i)) ∧
      (∀ m, Pairwise (Function.onFun Disjoint (A m))) ∧ ∀ k : Y × Y → ℂ, Continuous k →
        Tendsto (fun m => ∑ i, (ν.real (A m i) : ℂ)⁻¹ * ∫ x in A m i, ∫ y in A m i, k (s x, s y) ∂ν ∂ν) atTop
          (𝓝 (∫ x in E, k (s x, s x) ∂ν)) := by
  have hP : ∀ m : ℕ, ∃ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ ⋃ i, A i = E ∧
        ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist (s x) (s y) < 1 / ((m : ℝ) + 1) :=
    fun m => exists_partition hs hΩ hE hEΩ (by positivity)
  choose n A hAm hAd hAU hAδ using hP
  refine ⟨n, A, hAm, hAd, fun k hk => ?_⟩
  have hΩ2 : IsCompact (Ω ×ˢ Ω) := hΩ.prod hΩ
  obtain ⟨M, hM⟩ := hΩ2.exists_bound_of_continuousOn hk.continuousOn
  have huc := Metric.uniformContinuousOn_iff.1 (hΩ2.uniformContinuousOn_of_continuous hk.continuousOn)
  have hkm : Measurable k := hk.measurable
  have hFm : StronglyMeasurable (Function.uncurry fun x y => k (s x, s y)) :=
    (hkm.comp (hs.prodMap hs)).stronglyMeasurable
  have hdm : Measurable fun x => k (s x, s x) := hkm.comp (hs.prodMk hs)
  have hsub : ∀ m i, ∀ x ∈ A m i, s x ∈ Ω := fun m i x hx => by
    have : x ∈ E := by rw [← hAU m]; exact Set.mem_iUnion.2 ⟨i, hx⟩
    exact hEΩ this
  have hint : ∀ m i, IntegrableOn (fun x => k (s x, s x)) (A m i) ν := fun m i =>
    (integrable_const M).mono' hdm.aestronglyMeasurable
      (ae_restrict_of_forall_mem (hAm m i) fun x hx => hM _ ⟨hsub m i x hx, hsub m i x hx⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hV : 0 ≤ ν.real E := measureReal_nonneg
  obtain ⟨δ, hδ, hδk⟩ := huc (ε / (ν.real E + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun m hm => ?_⟩
  have hsmall : 1 / ((m : ℝ) + 1) < δ := lt_of_le_of_lt (Nat.one_div_le_one_div hm) hN
  have hE' : ∫ x in E, k (s x, s x) ∂ν = ∑ i, ∫ x in A m i, k (s x, s x) ∂ν := by
    conv_lhs => rw [← hAU m]
    exact integral_iUnion_fintype (hAm m) (hAd m) (hint m)
  have hVE : ν.real E = ∑ i, ν.real (A m i) := by
    rw [← hAU m]
    exact measureReal_iUnion_fintype (hAd m) (hAm m) (fun i => measure_ne_top _ _)
  rw [dist_eq_norm, hE', ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, ‖(ν.real (A m i) : ℂ)⁻¹ * ∫ x in A m i, ∫ y in A m i, k (s x, s y) ∂ν ∂ν -
          ∫ x in A m i, k (s x, s x) ∂ν‖ := norm_sum_le _ _
    _ ≤ ∑ i, ε / (ν.real E + 1) * ν.real (A m i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine norm_mean_sub_le (ν := ν) (F := fun x y => k (s x, s y)) hFm (hAm m i) (M := M)
        (fun x hx y hy => hM _ ⟨hsub m i x hx, hsub m i y hy⟩) (fun x hx y hy => ?_)
      have hd : dist (s x, s y) (s x, s x) < δ := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ (lt_trans (hAδ m i y hy x hx) hsmall)
      have := hδk (s x, s y) ⟨hsub m i x hx, hsub m i y hy⟩ (s x, s x) ⟨hsub m i x hx, hsub m i x hx⟩ hd
      rw [dist_eq_norm] at this
      exact this.le
    _ = ε / (ν.real E + 1) * ν.real E := by rw [← Finset.mul_sum, ← hVE]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
end GlobalTheory.TraceDiagonal
