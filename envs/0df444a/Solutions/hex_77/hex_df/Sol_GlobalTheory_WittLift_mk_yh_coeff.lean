-- Prove2me | solution 1 for GlobalTheory.WittLift.mk_yh_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:30.872908+00:00
-- url     : https://prove2.me/submissions/0330ced6-7b90-4668-a549-8e60794c9755

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_b7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorLiftOfIsAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.WittLift
variable (l : ℕ) [hl : Fact l.Prime] {C : Type} [CommRing C] (J : Ideal C)
variable (k : Type) [CommRing k] [CharP k l] [PerfectRing k l]
variable {k} (ψ : k →+* C ⧸ J)
namespace GlobalTheory.WittLift
theorem _root_.solution (n : ℕ) (w : _root_.WittVector l k) (i : ℕ) :
    Ideal.Quotient.mk J ((yh l J ψ n w).coeff i) = ψ ((iterateFrobeniusEquiv k l n).symm (w.coeff i)) := by
  rw [← _root_.WittVector.map_coeff, yh, map_liftW, wn, _root_.WittVector.map_coeff]
  rfl
end GlobalTheory.WittLift
