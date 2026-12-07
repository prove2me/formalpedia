-- Prove2me | solution 1 for GlobalTheory.T.fixed_part_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:46.850762+00:00
-- url     : https://prove2.me/submissions/999135ab-3265-4625-82c6-f5e96f4f5da6

import Mathlib
import Definitions.hex_e7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedPartIrreducible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_0d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedPartIrreducibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_80.hex_8c.Thm_GlobalTheory_KFixIrr_fixPart_irreducible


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ m : ℕ, m ≤ fixDeg B G.M om → ∀ H : Submodule ℂ (SInf F (Fin a × Fin (a + a'))),
      H ≤ fixPart B G.M om m → KStabUp B om H → H = ⊥ ∨ H = fixPart B G.M om m := by
  first | exact @GlobalTheory.KFixIrr.fixPart_irreducible | exact GlobalTheory.KFixIrr.fixPart_irreducible | (intros; apply GlobalTheory.KFixIrr.fixPart_irreducible <;> assumption)
end _root_.GlobalTheory.T
