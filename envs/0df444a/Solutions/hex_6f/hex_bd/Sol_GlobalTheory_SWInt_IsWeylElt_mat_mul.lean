-- Prove2me | solution 1 for GlobalTheory.SWInt.IsWeylElt.mat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:44:50.98391+00:00
-- url     : https://prove2.me/submissions/d4c95fb1-95de-46f9-92fb-6682d69c06d0

import Mathlib
import Definitions.hex_61.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRangeOfSteps
import Definitions.hex_89.hex_7f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GramOfIsWittBasis_5c6d7892aa1717e7
import Definitions.hex_4d.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsotropicComplGram
import Theorems.hex_8f.hex_04.Thm_GlobalTheory_SWInt_incM_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWInt
open GlobalTheory.SWLit GlobalTheory.SWWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ}
variable {T : GL (Fin (n + n)) E} {w w' : UA σ J₂}
omit [NumberField E]
namespace GlobalTheory.SWInt
namespace IsWeylElt
theorem _root_.solution (h : IsWeylElt σ T w) : mat w * incM F T.1 = incM F T.1 * blk 0 1 (-1) 0 := by
  rw [← h, inBasis, ← Matrix.mul_assoc, ← Matrix.mul_assoc, incM_mul_inv, Matrix.one_mul]
end IsWeylElt
end GlobalTheory.SWInt
