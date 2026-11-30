-- Prove2me | solution 1 for Formalism.L2.G.Model.latBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:38:33.556053+00:00
-- url     : https://prove2.me/submissions/2e67dea0-7012-4947-9200-c0f13f057336

import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_20.Thm_Formalism_MainNotions_G_LatticeSystems_la_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution {O Kf : Type} [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf]
    (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hM : IsUnit M.det) :
    ∃ Z : Module.Basis ↥(ssIdx (m + 1) (m + 1) (nuOf lam)) Kf ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)),
      Submodule.span O (Set.range fun i => ((Z i : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam))) :
        MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf)) = nablaLTw O Kf m lam M := by
  obtain ⟨B, -, b2, b3, b4⟩ := la_basis hinj m lam M hM
  refine ⟨(Module.Basis.span b3).map (LinearEquiv.ofEq _ _ b4), ?_⟩
  rw [← b2]
  congr 2
  funext i
  show (((LinearEquiv.ofEq _ _ b4) (Module.Basis.span b3 i) : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam))) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) = _
  rw [LinearEquiv.coe_ofEq_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply b3 i)
end Formalism.L2.G.Model
