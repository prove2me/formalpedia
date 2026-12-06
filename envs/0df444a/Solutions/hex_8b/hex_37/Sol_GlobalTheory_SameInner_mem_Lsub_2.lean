-- Prove2me | solution 2 for GlobalTheory.SameInner.mem_Lsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:44:54.66674+00:00
-- url     : https://prove2.me/submissions/0454644e-a4e4-447a-ba85-0d44dabeaa28

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_c2.hex_bc.Thm_GlobalTheory_SameInner_perp_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T : E} (F0 : FlagG S r T)
namespace GlobalTheory.SameInner
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {v : S.V} (hv : v ∈ Λ) (hp : ∀ a, S.hT (F0.e a) v = 0) :
    v ∈ Lsub Λ (⟨F0, F0.z⟩ : LFlag S r T) := by
  have hp' : v ∈ orth S F0.X := (perp_iff F0).2 hp
  unfold Lsub Lrep
  exact Submodule.mem_inf.2 ⟨Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hv, hp'⟩), hp'⟩
end GlobalTheory.SameInner
