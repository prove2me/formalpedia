-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH.crd_syn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:13:25.273869+00:00
-- url     : https://prove2.me/submissions/28e44399-16f1-48ee-a6b2-c699bab271a2

import Mathlib
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
import Definitions.hex_3a.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SynthesizedVectorZPairing
import Theorems.hex_42.hex_ef.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_syn_p
import Theorems.hex_37.hex_49.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_syn_e
import Theorems.hex_bc.hex_73.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_synthesized_vector_z_pairing
import Theorems.hex_c0.hex_f6.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_syn_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
variable {n r k : ℕ} (ε : Fin n → Bool)
variable {ε}
variable {e p : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ} {T : ℝ}
namespace Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
theorem _root_.solution (F : Frm ε e p z w T) α β γ δ :
    crd (ε := ε) e p z w (syn e p z w T α β γ δ) = (α, β, γ, δ) := by
  ext c
  · exact syn_p F c α β γ δ
  · exact syn_e F c α β γ δ
  · exact synthesized_vector_z_pairing F α β γ δ
  · exact syn_w F c α β γ δ
end Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
