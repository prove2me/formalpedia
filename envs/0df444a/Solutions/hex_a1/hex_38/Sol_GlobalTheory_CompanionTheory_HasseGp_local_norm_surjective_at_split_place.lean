-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HasseGp.local_norm_surjective_at_split_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:28.886835+00:00
-- url     : https://prove2.me/submissions/c4c9cecf-8fe5-47cf-bb79-22a8d5dcf54a

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_finrank_eq
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_46.hex_10.Thm_GroundTheory_Global_IdeleNorm_finiteLocalNorm_mulSingle
import Theorems.hex_7f.hex_ec.Thm_GroundTheory_Global_SUnit_finrank_eq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.HasseGp
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F K] (h2 : Module.finrank F K = 2)
    (v : HeightOneSpectrum (𝓞 F)) (w₁ w₂ : SemiLocal.PlacesOver K v) (hne : w₁ ≠ w₂)
    (x : (v.adicCompletion F)ˣ) : x ∈ (IdeleNorm.finiteLocalNorm K v).range := by
  classical
  have hs : Module.finrank (v.adicCompletion F) (SemiLocal.CompletionsOver K v) = 2 := by
    rw [← (SemiLocal.tensorEquiv K v).toLinearEquiv.finrank_eq, Module.finrank_baseChange, h2]
  have hsum : ∑ w : SemiLocal.PlacesOver K v, Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) = 2 := by
    rw [← hs]
    exact (Module.finrank_pi_fintype (v.adicCompletion F)).symm
  have hpos : ∀ w : SemiLocal.PlacesOver K v, 0 < Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) :=
    fun w => Module.finrank_pos
  have h1 : Module.finrank (v.adicCompletion F) (w₁.1.adicCompletion K) = 1 := by
    have hle : ∑ w ∈ ({w₁, w₂} : Finset _), Module.finrank (v.adicCompletion F) (w.1.adicCompletion K) ≤ 2 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hne] at hle
    have := hpos w₁
    have := hpos w₂
    omega
  refine ⟨Pi.mulSingle w₁ (Units.map (algebraMap (v.adicCompletion F) (w₁.1.adicCompletion K)).toMonoidHom x), Units.ext ?_⟩
  rw [IdeleNorm.finiteLocalNorm_mulSingle]
  show Algebra.norm (v.adicCompletion F) (algebraMap (v.adicCompletion F) (w₁.1.adicCompletion K) x) = x
  rw [Algebra.norm_algebraMap, h1, pow_one]
end GlobalTheory.CompanionTheory.HasseGp
