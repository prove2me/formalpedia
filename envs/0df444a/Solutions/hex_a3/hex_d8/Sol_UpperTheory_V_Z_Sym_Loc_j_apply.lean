-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.j_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:46.374238+00:00
-- url     : https://prove2.me/submissions/afcc4963-2122-4e3a-93b6-922fc1012aa9

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) (x : Etau K τ) : j x = x.re • (1 : Matrix (Fin 2) (Fin 2) K) + x.im • j ω := by
  conv_lhs => rw [show x = algebraMap K (Etau K τ) x.re + x.im • ω by ext <;> simp]
  rw [map_add, map_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
end UpperTheory.V.Z.Sym.Loc
