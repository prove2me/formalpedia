-- Prove2me | solution 1 for GlobalTheory.ThKSoKill.pure_update_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:18.000637+00:00
-- url     : https://prove2.me/submissions/fa851e1f-eef7-4bd3-ae8e-f98e6c55b6fa

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_18.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverageStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLinearBarVectorStatement
import Definitions.hex_73.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFunctionalNonvanishing
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_ThK_LocalOps_pure_split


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKSoKill
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open Classical
namespace GlobalTheory.ThKSoKill
theorem _root_.solution (v : Pl F) (f : SInf F κ) (φ : ∀ w : Pl F, (κ → Fv F w) → ℂ)
    (hfin : ∀ x : κ → AF F, (Function.mulSupport fun w => φ w fun i => evFin F w (x i)).Finite)
    {N : ℕ} (a : Fin N → ℂ) (g : Fin N → (κ → Fv F v) → ℂ) :
    pure f (Function.update φ v (∑ m, a m • g m)) = ∑ m, a m • pure f (Function.update φ v (g m)) := by
  funext x
  rw [GlobalTheory.ThK.LocalOps.pure_split v f φ _ x (hfin x) (fun w hw => Function.update_of_ne hw _ _),
    Function.update_self, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := GlobalTheory.ThK.LocalOps.pure_split v f φ (Function.update φ v (g m)) x (hfin x)
    (fun w hw => Function.update_of_ne hw _ _)
  rw [Function.update_self] at h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h, mul_assoc]
end GlobalTheory.ThKSoKill
