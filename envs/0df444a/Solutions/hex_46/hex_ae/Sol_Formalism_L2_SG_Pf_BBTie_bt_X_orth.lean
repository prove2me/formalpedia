-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_X_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:25.285815+00:00
-- url     : https://prove2.me/submissions/3a8ffd18-324e-46a5-aacd-8f3f71f46d1e

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution {T : E} (F : FlagG S r T) {x y : S.V} (hx : x ∈ F.X) (hy : y ∈ F.Xplus) :
    S.hT x y = 0 := by
  have h1 : ∀ a, F.Xplus ≤ LinearMap.ker (S.hT (F.e a)) := by
    intro a
    refine sup_le ?_ ?_
    · rw [FlagG.X, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact F.e_iso a b
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact F.z_orth a
  have h2 : F.X ≤ LinearMap.ker (S.hT.flip y) := by
    rw [FlagG.X, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact h1 a hy
  exact h2 hx
end Formalism.L2.SG.Pf.BBTie
