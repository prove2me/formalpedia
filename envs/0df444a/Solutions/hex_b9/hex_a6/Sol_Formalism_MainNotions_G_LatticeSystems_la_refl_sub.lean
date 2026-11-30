-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_refl_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:38.111039+00:00
-- url     : https://prove2.me/submissions/1dc45a59-b554-4338-b3c4-28f79d7a509f

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_fd.hex_59.Thm_Formalism_MainNotions_G_LatticeSystems_la_refl_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] {I : Type} [Finite I] (P : I → X) (hli : LinearIndependent Kf P)
    (Vs : Submodule Kf X) (hsp : Submodule.span Kf (Set.range P) = Vs)
    (A : Submodule O X) (hA : Submodule.span O (Set.range P) = A) :
    predual (dualLat O Kf (A.comap (Vs.subtype.restrictScalars O))) ≤
      A.comap (Vs.subtype.restrictScalars O) := by
  subst hsp
  subst hA
  have hb : (Submodule.span O (Set.range P)).comap
      ((Submodule.span Kf (Set.range P)).subtype.restrictScalars O) =
      Submodule.span O (Set.range (Module.Basis.span hli)) := by
    have h1 : (Submodule.span O (Set.range (Module.Basis.span hli))).map
        ((Submodule.span Kf (Set.range P)).subtype.restrictScalars O) = Submodule.span O (Set.range P) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      funext i
      exact congrArg Subtype.val (Module.Basis.span_apply hli i)
    rw [← h1, Submodule.comap_map_eq_of_injective]
    exact Subtype.val_injective
  rw [hb]
  exact la_refl_basis _
end Formalism.MainNotions.G.LatticeSystems
