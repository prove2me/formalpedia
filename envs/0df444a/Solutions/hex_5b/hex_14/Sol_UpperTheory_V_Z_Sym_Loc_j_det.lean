-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.j_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:28.293009+00:00
-- url     : https://prove2.me/submissions/af178f66-9d0b-429f-9d53-9a0160d26797

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Theorems.hex_a3.hex_d8.Thm_UpperTheory_V_Z_Sym_Loc_j_apply
import Theorems.hex_3a.hex_83.Thm_UpperTheory_V_Z_Sym_Loc_j_det_omega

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
theorem _root_.solution (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) (hj : (j ω).trace = τ) (x : Etau K τ) : (j x).det = QuadraticAlgebra.norm x := by
  have h := j_det_omega j hj
  rw [Matrix.det_fin_two] at h
  rw [Matrix.trace_fin_two] at hj
  rw [j_apply, Matrix.det_fin_two, QuadraticAlgebra.norm_def]
  simp
  linear_combination (x.re * x.im) * hj + x.im ^ 2 * h
end UpperTheory.V.Z.Sym.Loc
