-- Prove2me | solution 1 for GlobalTheory.T.darboux_doubled_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:43:44.808486+00:00
-- url     : https://prove2.me/submissions/2581d10b-7837-4022-a3d7-21e504737c3e

import Mathlib
import Definitions.hex_62.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedInUnionAnalytic
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedInUnionAnalyticStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_7f.hex_95.Thm_GlobalTheory_DblBox_eq_smul_integral_bx
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (ψ : AddChar (AF F) ℂ), IsStd ψ →
    ∀ (n d : ℕ) (J : Matrix (Fin n) (Fin n) E) (J' : Matrix (Fin d) (Fin d) E) (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E)
      (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J) (incM F J')) (Fin n × Fin d))
      (cb : Darboux (symp (R := AF F) (cA σ) (-1) (incM F J₂) (incM F J')) (Fin (n + n) × Fin d)), IsBoxCo co cb →
    ∀ [MeasurableSpace (Fin n × Fin d → AF F)] [BorelSpace (Fin n × Fin d → AF F)] (m : Measure (Fin n × Fin d → AF F)), m.IsAddHaarMeasure →
    ∀ l ∈ (adeleClass F).adm (Fin (n + n) × Fin d), (∃ φ ∈ schA F (Fin (n + n) × Fin d), l φ ≠ 0) →
    (∀ u : Matrix (Fin (n + n)) (Fin d) (AE F E), (∀ j, uᵀ j ∈ diagSub (AE F E) finSumFinEquiv) →
      ∀ φ ∈ schA F (Fin (n + n) × Fin d), l (cb.rho ψ u φ) = l φ) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ φ₁ ∈ schA F (Fin n × Fin d), ∀ φ₂ ∈ schA F (Fin n × Fin d), l (bx φ₁ φ₂) = c * ∫ x, φ₁ x * φ₂ x ∂m := by
  first | exact @GlobalTheory.DblBox.eq_smul_integral_bx | exact GlobalTheory.DblBox.eq_smul_integral_bx | (intros; apply GlobalTheory.DblBox.eq_smul_integral_bx <;> assumption)
end _root_.GlobalTheory.T
