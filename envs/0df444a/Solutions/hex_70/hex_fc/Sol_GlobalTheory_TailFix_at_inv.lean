-- Prove2me | solution 1 for GlobalTheory.TailFix.at_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:55:49.267765+00:00
-- url     : https://prove2.me/submissions/445ff471-5670-4ef3-b163-38172907a3b8

import Mathlib
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
import Definitions.hex_de.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryIdempotentTendsto
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.TailFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TailFix
theorem _root_.solution {g : UA σ J} (hg : At (fun u : AF F => u.2) (mat g - 1)) : At (fun u : AF F => u.2) (mat g⁻¹ - 1) := by
  intro u hu
  have e : mat g⁻¹ - 1 = -((mat g - 1) * mat g⁻¹) := by
    rw [Matrix.sub_mul, mat_mul_inv', Matrix.one_mul, neg_sub]
  rw [e, smul_neg, ← Matrix.smul_mul, hg u hu, Matrix.zero_mul, neg_zero]
end GlobalTheory.TailFix
