-- Prove2me | solution 1 for GlobalTheory.CuspRep.CsdUnitary.thetaOp_scL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:22:41.553834+00:00
-- url     : https://prove2.me/submissions/6ead6f31-9e6b-493c-9c81-98a2b6ce4a7c

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdUnitary
open Central
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.CuspRep.CsdUnitary
theorem _root_.solution (z : Cinf L) : thetaOp (.lie (scL a z)) = (.lie (scL a (-star z)) : Op L a) := by
  refine congrArg (fun X => Op.lie (toL X)) ?_
  change -(GlobalTheory.Tw.Phi a (Cinf L) * (Matrix.diagonal fun _ => z)ᴴ * (GlobalTheory.Tw.Phi a (Cinf L))ᵀ) = _
  have e : (Matrix.diagonal fun _ : Fin a => z)ᴴ = star z • (1 : Matrix (Fin a) (Fin a) (Cinf L)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Phi_mul_transpose, ← neg_smul,
    Matrix.smul_one_eq_diagonal]
end GlobalTheory.CuspRep.CsdUnitary
