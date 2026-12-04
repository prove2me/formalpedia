-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.hilbert_schmidt_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:47:46.991356+00:00
-- url     : https://prove2.me/submissions/92f8a581-37d4-490d-aed0-c57bb5809d24

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_b0.hex_93.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_comp_left
import Theorems.hex_f2.hex_e7.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_comp_right
import Theorems.hex_9b.hex_f6.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_smul
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv
import Theorems.hex_67.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_apply
import Theorems.hex_12.hex_ee.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u u' : D.what₂.Word) (A : X.Vpi u' →L[ℂ] X.Vpi u) (s s' : X.B.I.Ginf)
    (hs : s ∈ X.SinfU u) (hs' : s' ∈ X.SinfU u') (c : ℂ) (hc : ‖c‖ = 1) :
    hs2 (c • ((X.piU u s).comp (A.comp (X.piU u' s'⁻¹)))) = hs2 A := by

  have hs'i := sinfU_inv X u' hs'
  have hT : ∀ x, ‖X.piU u s x‖ = ‖x‖ := fun x => by
    rw [← piIso_apply X u s hs x]
    exact (piIso X u s hs).norm_map x
  rw [hilbert_schmidt_smul, hc, one_pow, one_mul, hilbert_schmidt_comp_left _ _ hT, ← piIso_coe X u' s'⁻¹ hs'i, hilbert_schmidt_comp_right]
end Formalism.L2.SG.RealObj.InfCut
