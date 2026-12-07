-- Prove2me | solution 1 for GlobalTheory.T.symplectic_pair_rank_one_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:16.029315+00:00
-- url     : https://prove2.me/submissions/910f3376-1d96-405b-8d96-a2716dc1666b

import Mathlib
import Definitions.hex_b1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairRankOneTrace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairRankOneTraceStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_03.hex_37.Thm_GlobalTheory_SympPure_symp_pure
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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n d : ℕ} (J : Matrix (Fin n) (Fin n) E) (K : Matrix (Fin d) (Fin d) E)
    (ξ β : Fin n → E) (x y : Fin d → E) (t : AF F),
    symp (cA σ) (-1) (incM F J) (incM F K) (Matrix.vecMulVec (incV F ξ) (incV F y))
      (Matrix.vecMulVec (t • incV F β) (incV F x)) =
      t * algebraMap F (AF F) (Algebra.trace F E (-(form σ J ξ β * form σ K y x))) := by
  first | exact @GlobalTheory.SympPure.symp_pure | exact GlobalTheory.SympPure.symp_pure | (intros; apply GlobalTheory.SympPure.symp_pure <;> assumption)
end _root_.GlobalTheory.T
