-- Prove2me | solution 1 for GlobalTheory.SgInf.BeForm.aesm_bint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:37:48.840366+00:00
-- url     : https://prove2.me/submissions/cd6b6bf4-d33f-4869-8462-6929e0a9e761

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselConstantBoundsOfGeTwoNPowFiveStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitian
import Theorems.hex_38.hex_1a.Thm_GlobalTheory_SgInf_BeForm_continuousOn_inv
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_SgInf_BeForm_continuous_of
import Theorems.hex_5c.hex_71.Thm_GlobalTheory_SgInf_BeForm_ae_mem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BeForm
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
variable {S : Set (Mat k r)} {σ : Mat k r → (H →L[ℂ] H)} {P : Mat k r → (Wp →L[ℂ] Wp)}
  {μ : Measure (Mt k r)} {a : ℝ}
namespace GlobalTheory.SgInf.BeForm
theorem _root_.solution (hS : IsClosedSub k r S) (hσ : IsURepOn (GG k r) σ) (hPc : ContinuousOn P S)
    (hμ : IsHaarOn S μ) (u u' : H) : AEStronglyMeasurable (bint σ P u u') μ := by
  have hSm : MeasurableSet {x : Mt k r | (Matrix.of x : Mat k r) ∈ S} :=
    (hS.2.1.preimage GlobalTheory.SgInf.BeForm.continuous_of).measurableSet
  have h1 : ContinuousOn (fun x : Mt k r => σ (Matrix.of x : Mat k r) u)
      {x : Mt k r | (Matrix.of x : Mat k r) ∈ S} :=
    ((hσ.2.2 u).mono hS.1).comp GlobalTheory.SgInf.BeForm.continuous_of.continuousOn (fun x hx => hx)
  have h2 : ContinuousOn (fun x : Mt k r => P (Matrix.of x : Mat k r)⁻¹)
      {x : Mt k r | (Matrix.of x : Mat k r) ∈ S} :=
    hPc.comp ((GlobalTheory.SgInf.BeForm.continuousOn_inv.mono hS.1).comp
      GlobalTheory.SgInf.BeForm.continuous_of.continuousOn (fun x hx => hx)) (fun x hx => hS.2.2.2.2 _ hx)
  have hcont : ContinuousOn (bint σ P u u') {x : Mt k r | (Matrix.of x : Mat k r) ∈ S} := by
    show ContinuousOn (fun x : Mt k r => ⟪u', σ (Matrix.of x : Mat k r) u⟫_ℂ • P (Matrix.of x : Mat k r)⁻¹) _
    exact (ContinuousOn.inner (𝕜 := ℂ) continuousOn_const h1).smul h2
  have h3 := hcont.aestronglyMeasurable (μ := μ) hSm
  rwa [Measure.restrict_eq_self_of_ae_mem (s := {x : Mt k r | (Matrix.of x : Mat k r) ∈ S}) (GlobalTheory.SgInf.BeForm.ae_mem hμ)] at h3
end GlobalTheory.SgInf.BeForm
