-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.JQ.prj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:08:34.207152+00:00
-- url     : https://prove2.me/submissions/fc1820a2-e5ec-4dec-92ec-768fcecdd453

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ
variable {L : Type} [Field L] {a : ℕ} (c : Fin a → ℕ)
namespace UpperTheory.Ru.crystallineComparison.JQ
theorem _root_.solution (m : ℕ) (x : Fin a → L) (i : Fin a) : (prj c m x : Fin a → L) i = if c i = m then x i else 0 := rfl
end UpperTheory.Ru.crystallineComparison.JQ
