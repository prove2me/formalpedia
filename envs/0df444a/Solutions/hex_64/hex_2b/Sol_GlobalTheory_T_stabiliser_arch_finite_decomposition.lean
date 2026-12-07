-- Prove2me | solution 1 for GlobalTheory.T.stabiliser_arch_finite_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:14.686173+00:00
-- url     : https://prove2.me/submissions/0b9b4c58-08f7-4f21-b67a-81ea81bfe870

import Mathlib
import Definitions.hex_42.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecomposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_ca.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecompositionStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e1.hex_7c.Thm_GlobalTheory_DblDatum_StabDec_exists_kInf_mul_fin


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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n : ℕ) (X : Spc F E n) (K : Subgroup (UA σ X.J)), IsStab B K →
    ∀ k ∈ K, ∃ a ∈ KInf σ X B.emb, ∃ f ∈ K, f ∈ UAt σ X (sndA F) ∧ k = a * f := by
  first | exact @GlobalTheory.DblDatum.StabDec.exists_kInf_mul_fin | exact GlobalTheory.DblDatum.StabDec.exists_kInf_mul_fin | (intros; apply GlobalTheory.DblDatum.StabDec.exists_kInf_mul_fin <;> assumption)
end _root_.GlobalTheory.T
