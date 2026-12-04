-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Vanish2.fl_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:51:07.076486+00:00
-- url     : https://prove2.me/submissions/21978f13-455c-4be3-9876-b481a6082b51

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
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
variable {n r : ℕ}
namespace Formalism.L2.SG.Pf.Vanish2
theorem _root_.solution {e : Fin r → Fin n → ℂ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ a : Fin r, (g - 1) *ᵥ e a ∈ spanLt e a.1) (k : ℕ) {y : Fin n → ℂ} (hy : y ∈ spanLt e (k + 1)) :
    (g - 1) *ᵥ y ∈ spanLt e k := by
  have : spanLt e (k + 1) ≤ (spanLt e k).comap (Matrix.mulVecLin (g - 1)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    exact spL_mono e (Nat.lt_succ_iff.1 hb) (hg b)
  exact this hy
end Formalism.L2.SG.Pf.Vanish2
