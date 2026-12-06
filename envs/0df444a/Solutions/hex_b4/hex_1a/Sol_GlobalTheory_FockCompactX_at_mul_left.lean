-- Prove2me | solution 1 for GlobalTheory.FockCompactX.at_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:01:54.343598+00:00
-- url     : https://prove2.me/submissions/3dafb0a8-5dcf-43ce-8682-220192bf861a

import Mathlib
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_7c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberMaximalCompactPreservesPolynomialFock
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.FockCompactX
open GlobalTheory.RealLift GlobalTheory.FockCompactW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.FockCompactX
theorem _root_.solution {m p q : Type} [Fintype p] {z : Matrix p q (AE F E)} (hz : At (evI F) z)
    (A : Matrix m p (AE F E)) : At (evI F) (A * z) := by
  intro u hu; rw [← Matrix.mul_smul, hz u hu, Matrix.mul_zero]
end GlobalTheory.FockCompactX
