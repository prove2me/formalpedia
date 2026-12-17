-- Prove2me | solution 1 for GlobalTheory.T.matched_theta_q_zero_real_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:20.564219+00:00
-- url     : https://prove2.me/submissions/17a043af-0244-4008-8b13-06cd89ea6a8d

import Mathlib
import Definitions.hex_00.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaQZeroRealMatrix
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftCompatible
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_59.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLocalFactorStatement
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleEquivStatement
import Definitions.hex_33.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviLiftMaximalCompact
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_bb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompaStatement
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaQZeroRealMatrixStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_58.hex_70.Thm_GlobalTheory_LowCoef_exists_low_coef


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
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 →
    ∀ C : InfinitePlace F → Matrix (Fin (a + a')) (Formalism.BasicNotions.TH.Ix (a + a' - (G.p + G.q)) (G.p + G.q)) ℂ,
      (∀ w, GlobalTheory.ThK.RealK.IsAdapted B.emb w G.W (C w)) →
      ∃ x ∈ lowPartInf B G.M R.p, ∃ ξ : R.Pi →ₗ[ℂ] ℂ, ξ x = 1 ∧
        ∀ k ∈ KInf σ G.W B.emb, ∀ g, GlobalTheory.HwCoef.IsReading B.emb C k g → ∀ f ∈ G.M.Pol B.ψ B.emb, R.p f = x →
          ∀ f₁ : SInf F (Fin a × Fin (a + a')), Acts (evI F) (om (1, k)) f f₁ →
            ξ (R.p f₁) = GlobalTheory.HwCoef.hwCoef B a a' G.p g := by
  first | exact @GlobalTheory.LowCoef.exists_low_coef | exact GlobalTheory.LowCoef.exists_low_coef | (intros; apply GlobalTheory.LowCoef.exists_low_coef <;> assumption)
end _root_.GlobalTheory.T
