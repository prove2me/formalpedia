-- Prove2me | solution 1 for GlobalTheory.T.unipotent_action_finite_set_schwartz_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:26:36.554876+00:00
-- url     : https://prove2.me/submissions/99368eae-950f-42b1-8a9c-dee5940d51ff

import Mathlib
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_6f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariantStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_bf.hex_74.Thm_GlobalTheory_TruncFixOm_om_archtriv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (χX χW : Chr F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) (r s r' s' : ℕ), GlobalTheory.ThK.ActsEx → GlobalTheory.ThK.IsPair B M χX χW om r s r' s' → ∀ k : UA σ X.J, (∀ u : AF F, At (evI F) u → u • (mat k - 1) = 0) → ∀ (S : Finset (Pl F)) (f : SInf F (Fin n × Fin d)) (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ), (∀ v, φ v ∈ SB (Fin n × Fin d → Fv F v)) → (∀ v ∉ S, φ v = M.vac v) → (∀ v ∉ S, Acts (evFin F v) (om (GlobalTheory.TruncFix.truncU {v} k, 1)) (M.vac v) (M.vac v)) → om (k, 1) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f (fun v => locOp v (om (GlobalTheory.TruncFix.truncU {v} k, 1)) (φ v)) := by
  first | exact @GlobalTheory.TruncFixOm.om_archtriv | exact GlobalTheory.TruncFixOm.om_archtriv | (intros; apply GlobalTheory.TruncFixOm.om_archtriv <;> assumption)
end _root_.GlobalTheory.T
