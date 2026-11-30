-- Prove2me | solution 1 for GlobalTheory.SgInf.BeForm.integrable_bint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:23.159084+00:00
-- url     : https://prove2.me/submissions/d7571b28-b7d5-4832-8341-c98a81c5502b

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
import Theorems.hex_18.hex_04.Thm_GlobalTheory_SgInf_BeForm_integrable_opn
import Theorems.hex_5c.hex_71.Thm_GlobalTheory_SgInf_BeForm_ae_mem
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_SgInf_BeForm_aesm_bint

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
    (hPb : ∀ s ∈ S, ‖P s‖ ≤ 1) (hμ : IsHaarOn S μ) (hint : normInt μ a < ⊤) {u u' : H} {C : ℝ}
    (hC : ∀ g ∈ GG k r, ‖coef σ u u' g‖ ≤ C * opn g ^ (-a)) : Integrable (bint σ P u u') μ := by
  refine Integrable.mono' ((GlobalTheory.SgInf.BeForm.integrable_opn hint).const_mul C)
    (GlobalTheory.SgInf.BeForm.aesm_bint hS hσ hPc hμ u u') ?_
  filter_upwards [GlobalTheory.SgInf.BeForm.ae_mem hμ] with x hx
  have hP := hPb _ (hS.2.2.2.2 _ hx)
  have hc := hC _ (hS.1 hx)
  calc ‖bint σ P u u' x‖ = ‖coef σ u u' (Matrix.of x)‖ * ‖P (Matrix.of x : Mat k r)⁻¹‖ := by
        rw [bint, norm_smul]
    _ ≤ ‖coef σ u u' (Matrix.of x)‖ * 1 := by gcongr
    _ ≤ C * opn (Matrix.of x : Mat k r) ^ (-a) := by rw [mul_one]; exact hc
end GlobalTheory.SgInf.BeForm
