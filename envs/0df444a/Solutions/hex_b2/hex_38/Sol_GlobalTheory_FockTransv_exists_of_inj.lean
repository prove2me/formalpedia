-- Prove2me | solution 1 for GlobalTheory.FockTransv.exists_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:26:37.899486+00:00
-- url     : https://prove2.me/submissions/1f08a61c-b826-4330-9b3b-7f76666cfac0

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_00.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFrames
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_44.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairExistsArchimedeanTranslates
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockTransv
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.FockVacuum
namespace GlobalTheory.FockTransv
theorem _root_.solution {V C : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup C] [Module ℝ C]
    (p q : C →ₗ[ℝ] V) (J : C →ₗ[ℝ] C) (hz : ∀ c, p c = 0 → p (J c) = 0 → c = 0) (hs : Function.Surjective (p.prod q))
    (v : V) : ∃ c, p c = 0 ∧ p (J c) = v := by
  have hi : Function.Injective (p.prod (p ∘ₗ J)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact hz c (congrArg Prod.fst hc) (congrArg Prod.snd hc)
  haveI : FiniteDimensional ℝ C := FiniteDimensional.of_injective _ hi
  have hsurj : Function.Surjective (p.prod (p ∘ₗ J)) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (LinearMap.finrank_le_finrank_of_surjective hs)
  obtain ⟨c, hc⟩ := hsurj (0, v)
  exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
end GlobalTheory.FockTransv
