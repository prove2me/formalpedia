-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.invFun_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:18.253694+00:00
-- url     : https://prove2.me/submissions/358c4154-90f7-44e2-934a-225a1714041e

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {X N Q : Type} [AddCommGroup X] [AddCommGroup N] [AddCommGroup Q]
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (M : Submodule R (N → C)) (ψ : N →+ Q) (hψ : Function.Surjective ψ)
    (K : AddSubgroup N) (hK : ∀ x, x ∈ K ↔ ψ x = 0) :
    invFun M K = (M.comap (LinearMap.funLeft R C ψ)).map (LinearMap.funLeft R C ψ) := by
  ext g
  constructor
  · rintro ⟨hg, hinv⟩
    have h : LinearMap.funLeft R C ψ (fun c => g (Function.surjInv hψ c)) = g := by
      funext x
      show g (Function.surjInv hψ (ψ x)) = g x
      have hk : Function.surjInv hψ (ψ x) - x ∈ K := by
        rw [hK, map_sub, Function.surjInv_eq hψ, sub_self]
      have := hinv x _ hk
      rwa [add_sub_cancel] at this
    exact ⟨_, by show LinearMap.funLeft R C ψ _ ∈ M; rw [h]; exact hg, h⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hq, fun x k hk => ?_⟩
    show q (ψ (x + k)) = q (ψ x)
    rw [map_add, (hK k).1 hk, add_zero]
end PositivityTheory.HtPt.Rc
