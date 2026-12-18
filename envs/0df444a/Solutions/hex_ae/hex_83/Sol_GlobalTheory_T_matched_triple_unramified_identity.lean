-- Prove2me | solution 1 for GlobalTheory.T.matched_triple_unramified_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T05:09:34.493129+00:00
-- url     : https://prove2.me/submissions/64705fdf-fa25-467e-af40-16df632ae6b7

import Mathlib
import Definitions.hex_1f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleUnramifiedIdentity
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_d5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleUnramifiedIdentityStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ba.hex_41.Thm_GlobalTheory_ThetaCplV_exists_stable_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ N : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a')), (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → N ≤ GlobalTheory.ThK.PolData B G.M → GlobalTheory.ThetaFac.WStable B om (GlobalTheory.ThK.PolData B G.M) N → ∃ N' : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a')), (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N') ∧ N' ≤ GlobalTheory.ThK.PolData B G.M ∧ GlobalTheory.ThetaFac.WStable B om (GlobalTheory.ThK.PolData B G.M) N' ∧ (∀ Ψ ∈ N, Ψ ∈ N' → G.M.I om Ψ = 0) ∧ GlobalTheory.ThK.PolData B G.M ≤ N ⊔ N' := by
  first | exact @GlobalTheory.ThetaCplV.exists_stable_compl | exact GlobalTheory.ThetaCplV.exists_stable_compl | (intros; apply GlobalTheory.ThetaCplV.exists_stable_compl <;> assumption)
end _root_.GlobalTheory.T
