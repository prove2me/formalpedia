-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.comap_quo_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:43:28.147873+00:00
-- url     : https://prove2.me/submissions/a1610712-592c-4928-89fd-52c4efe3804c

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
theorem _root_.solution (M : Submodule R (N → C)) (ψ : N →+ Q) (K : AddSubgroup N) (e : Q ≃+ N ⧸ K)
    (he : ∀ x, e (ψ x) = (x : N ⧸ K)) :
    M.comap (LinearMap.funLeft R C ψ) =
      (M.comap (pullQ (R := R) K)).map (pbE (C := C) (R := R) e : (N ⧸ K → C) →ₗ[R] (Q → C)) := by
  ext g
  rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap]
  have : pullQ (R := R) K ((pbE (C := C) (R := R) e).symm g) = LinearMap.funLeft R C ψ g := by
    funext x
    show (pbE (C := C) (R := R) e).symm g (x : N ⧸ K) = g (ψ x)
    rw [LinearEquiv.funCongrLeft_symm]
    show g (e.symm (x : N ⧸ K)) = g (ψ x)
    rw [← he, AddEquiv.symm_apply_apply]
  rw [this]
end PositivityTheory.HtPt.Rc
