-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HasseGp.fin_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:53:23.016754+00:00
-- url     : https://prove2.me/submissions/e22d1907-6663-4be4-b001-b5d29dcb63a5

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Theorems.hex_a1.hex_fd.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_86.hex_4c.Thm_GroundTheory_Automorphic_mem_range_finiteLocalNorm_of_eq_norm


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
variable (e : Module.Basis (Fin 2) ℚ K) (h0 : e 0 = 1) {δ : ℚ} (h1 : e 1 * e 1 = algebraMap ℚ K δ)
include h0 h1
namespace GlobalTheory.CompanionTheory.HasseGp
theorem _root_.solution (v : Pl) (x : (Qv v)ˣ) (a b : Qv v)
    (h : (x : Qv v) = a ^ 2 - (δ : Qv v) * b ^ 2) :
    x ∈ (IdeleNorm.finiteLocalNorm K v).range := by
  letI : Algebra ℚ (Qv v) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  obtain ⟨z, hz⟩ := mem_normGroup_iff.1 ((mem_normGroup_iff_form e h0 h1 (A := Qv v) (x := x)).2
    ⟨a, b, by rw [eq_ratCast (algebraMap ℚ (Qv v)) δ]; exact h⟩)
  exact mem_range_finiteLocalNorm_of_eq_norm K v x z hz.symm
end GlobalTheory.CompanionTheory.HasseGp
