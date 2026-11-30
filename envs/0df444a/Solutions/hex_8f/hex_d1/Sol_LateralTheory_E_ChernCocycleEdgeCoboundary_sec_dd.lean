-- Prove2me | solution 1 for LateralTheory.E.ChernCocycleEdgeCoboundary.sec_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:55:05.894335+00:00
-- url     : https://prove2.me/submissions/3c845238-703d-4d15-8356-a911cce273b1

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleEdgeCoboundary
open LateralTheory.E.ChernClassRootLocalization
namespace LateralTheory.E.ChernCocycleEdgeCoboundary
theorem _root_.solution (q : ℕ) {V : Scheme.{0}} (y : Sec ((res _ (tw q 1)).X 0) V) :
    Sec.map ((res _ (tw q 1)).d 1 2) (Sec.map ((res _ (tw q 1)).d 0 1) y) = 0 := by
  have h : (res _ (tw q 1)).d 0 1 ≫ (res _ (tw q 1)).d 1 2 = 0 := HomologicalComplex.d_comp_d _ _ _ _
  change ((((res _ (tw q 1)).d 0 1 ≫ (res _ (tw q 1)).d 1 2).hom.app (op V)).hom y) = 0
  rw [h]
  rfl
end LateralTheory.E.ChernCocycleEdgeCoboundary
