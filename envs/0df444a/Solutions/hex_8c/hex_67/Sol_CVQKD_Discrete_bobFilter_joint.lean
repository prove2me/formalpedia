-- Prove2me | solution 1 for CVQKD.Discrete.bobFilter_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:35.684191+00:00
-- url     : https://prove2.me/submissions/33cd281a-a532-4cc8-93be-5374512fc0a8

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_75.hex_e2.Thm_CVQKD_Components_eveMarginal_aestronglyMeasurable
import Theorems.hex_e7.hex_fb.Thm_CVQKD_Discrete_bobAmplitude_joint
import Theorems.hex_1f.hex_eb.Thm_CVQKD_Discrete_joint_measurable

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
namespace CVQKD.Discrete

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}

private theorem joint_ae (hs : AEStronglyMeasurable S μ) (ha : AEStronglyMeasurable A μ)
    (hp : ∀ᵐ x ∂μ, (S x).IsPositive) :
    AEStronglyMeasurable
      (fun x => if h : (S x).IsPositive then jointAmplitude h (A x) else 0) μ := by
  borelize (H →L[ℂ] H)
  have he : ∀ᵐ x ∂μ, S x ∈ Set.Ici (0 : H →L[ℂ] H) := by
    filter_upwards [hp] with x hx
    rw [Set.mem_Ici,nonneg_iff_isPositive]
    exact hx
  obtain ⟨g,hg,hp',heq⟩ := hs.exists_stronglyMeasurable_range_subset
    measurableSet_Ici Set.nonempty_Ici he
  have hpos : ∀ x, (g x).IsPositive := fun x => by
    rw [← nonneg_iff_isPositive]
    exact hp' x
  let W := fun (T : H →L[ℂ] H) (B : G →L[ℂ] H) =>
    if h : T.IsPositive then jointAmplitude h B else 0
  have hW : StronglyMeasurable (fun x => W (g x) (ha.mk A x)) := by
    simp only [W,dif_pos (hpos _)]
    exact joint_measurable hpos hg ha.stronglyMeasurable_mk
  apply hW.aestronglyMeasurable.congr
  filter_upwards [heq,ha.ae_eq_mk] with x hx hy
  exact congrArg₂ W hx.symm hy.symm

variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open MeasureTheory.Measure
open CVQKD
open CVQKD.Discrete
variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {S : X → H →L[ℂ] H} {A : X → G →L[ℂ] H}
variable {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem solution {R : ParameterMatrix → ℝ}
    (hr : AEStronglyMeasurable R (normalizedMeasure n η))
    (hr0 : ∀ᵐ Λ ∂normalizedMeasure n η, 0 < R Λ) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n =>
      if h : (R p.1 • operator (eveMarginal n p.1)).IsPositive then
        jointAmplitude h (bobAmplitude n p.1 p.2) else 0)
      ((normalizedMeasure n η).prod volume) := by
  have hs := hr.smul (operatorCLM.continuous.comp_aestronglyMeasurable
    (eveMarginal_aestronglyMeasurable n hn h0 h1))
  refine joint_ae (hs.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)
    (bobAmplitude_joint hn h0 h1) ?_
  have hp : ∀ᵐ Λ ∂normalizedMeasure n η, (R Λ • operator (eveMarginal n Λ)).IsPositive := by
    filter_upwards [hr0,ae_parameter_posDef n h1] with Λ hr' hΛ
    exact scaled_marginal_positive hΛ (by omega : 0 < n) hr'
  exact quasiMeasurePreserving_fst.ae hp
