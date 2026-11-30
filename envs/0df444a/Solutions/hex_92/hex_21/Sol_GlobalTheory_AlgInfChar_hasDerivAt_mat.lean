-- Prove2me | solution 1 for GlobalTheory.AlgInfChar.hasDerivAt_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:08.586233+00:00
-- url     : https://prove2.me/submissions/d68e4cbc-4316-4564-9111-d1f360b5c190

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_26.hex_54.Thm_GlobalTheory_CuspRep_hasDerivAt_curve
import Theorems.hex_d1.hex_49.Thm_GlobalTheory_GKCoh_AlgRep_hasDerivAt_curve
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped Matrix.Norms.Operator
namespace GlobalTheory.AlgInfChar
theorem _root_.solution (Ξ : AlgRep E a) (c : ℝ → GL (Fin a) (Cinf E)) (X : Lie E a) (h0 : c 0 = 1)
    (hc : HasDerivAt (fun t => toL (c t).val) X 0) : HasDerivAt (fun t => Ξ.mat (c t)) (Ξ.dmat X) 0 :=
  (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => Ξ.hasDerivAt_curve c X h0 hc i j :
    HasDerivAt (fun t => Matrix.of.symm (Ξ.mat (c t))) (Matrix.of.symm (Ξ.dmat X)) 0)
end GlobalTheory.AlgInfChar
