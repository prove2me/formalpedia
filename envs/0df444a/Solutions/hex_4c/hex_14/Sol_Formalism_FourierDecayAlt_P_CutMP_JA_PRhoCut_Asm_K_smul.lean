-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm.K_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:40:08.563047+00:00
-- url     : https://prove2.me/submissions/fc45a908-a640-48cf-bbff-c8b6a3436723

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_6f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasMain
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_92.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoAssembly
import Theorems.hex_48.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_Asm_Kset_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm
theorem _root_.solution {z b : Fin (2 * r + k + 1) → ℂ} {c : ℂ} (hc : c ≠ 0) (π : Mx k r → (Wp →L[ℂ] Wp)) (f : ℂ → ℂ) :
    K k r z (c • b) π f = K k r z b π f := by
  unfold K; rw [Kset_smul hc]
end Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.Asm
