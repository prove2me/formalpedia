-- Prove2me | solution 1 for GlobalTheory.SgInf.AmpJ.pis_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:41:06.757816+00:00
-- url     : https://prove2.me/submissions/a73cb8c1-c65f-407b-9996-2f4181123852

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
import Theorems.hex_60.hex_47.Thm_GlobalTheory_SgInf_AmpJ_unit_of_mem
import Theorems.hex_66.hex_df.Thm_GlobalTheory_SgInf_AmpJ_uw_inv
import Theorems.hex_0b.hex_b6.Thm_GlobalTheory_SgInf_AmpJ_psi_eq_psiGen
import Theorems.hex_6a.hex_9c.Thm_GlobalTheory_SgInf_AmpJ_psi_congr
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_a6.hex_4b.Thm_Formalism_QuantumDeterminants_uWNormal
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_T_besselSubgroupRepTwisted_isUnitaryRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
namespace GlobalTheory.SgInf.AmpJ
theorem _root_.solution {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [CompleteSpace Wp] {z : Fin (2 * r + k + 1) → ℂ} (c : ℂ) {π : Mat k r → (Wp →L[ℂ] Wp)}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : IsURepOn (UWset k r z) π)
    {h n : Mat k r} (hh : h ∈ UWset k r z) (hn : n ∈ Nset k r) :
    PiS (psi k r z c) π (h * n)⁻¹ = psi k r z c n⁻¹ • π h⁻¹ := by
  have hd := unit_of_mem hh.1
  have hni : n⁻¹ ∈ Nset k r := (nSubgroup k r).2.2 n hn
  have hm := uWNormal k r z hz h hh n⁻¹ hni
  have heq : (h * n)⁻¹ = h⁻¹ * (h * n⁻¹ * h⁻¹) := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd,
      Matrix.one_mul]
  rw [heq, psi_eq_psiGen, ((GlobalTheory.T.besselSubgroupRepTwisted_isUnitaryRep k r z (fun _ => c) π hz hT hπ).1 h⁻¹ (uw_inv hh) _ hm.1).2,
    ← psi_eq_psiGen, psi_congr hm.2]
end GlobalTheory.SgInf.AmpJ
