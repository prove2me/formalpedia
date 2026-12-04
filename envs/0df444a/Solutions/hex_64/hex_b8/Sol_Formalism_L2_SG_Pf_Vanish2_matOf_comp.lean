-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Vanish2.matOf_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:29:08.744323+00:00
-- url     : https://prove2.me/submissions/ea881877-2b98-4aba-a174-5133961530bc

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_87.hex_7d.Thm_Formalism_L2_SG_Pf_Vanish2_crd_matOf
import Theorems.hex_e0.hex_64.Thm_Formalism_L2_SG_Pf_crd_surj
import Theorems.hex_0d.hex_1f.Thm_Formalism_L2_SG_TermOp_Vanish_crd_surj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Vanish2
open Formalism.L2.SG.Pf.Vanish2
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.Vanish2
theorem _root_.solution (n m : (VS D).V ≃ₗ[D.host.E] (VS D).V) (l : Fin X.B.I.n → X.B.I.E)
    (h : ∀ y, n (m y) = y) : (matOf X n * matOf X m) *ᵥ l = l := by
  obtain ⟨y, rfl⟩ := crd_surj X l
  rw [← Matrix.mulVec_mulVec, ← crd_matOf, ← crd_matOf, h]
end Formalism.L2.SG.Pf.Vanish2
