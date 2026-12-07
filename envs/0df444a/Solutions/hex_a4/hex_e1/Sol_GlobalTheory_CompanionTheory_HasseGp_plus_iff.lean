-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HasseGp.plus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:07.67337+00:00
-- url     : https://prove2.me/submissions/ed3c1266-2f98-466f-8715-1a2f6edd65d3

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_CompanionTheory_HasseGp_local_unique
import Theorems.hex_a1.hex_38.Thm_GlobalTheory_CompanionTheory_HasseGp_local_norm_surjective_at_split_place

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
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) {c : HeckeCharacter K} {v : Pl} (m : LM c v) (hm : m.ok)
    (g : GL (Fin 2) (Qv v)) (x : (Qv v)ˣ) (hx : (x : Qv v) = (g.val).det) :
    m.plus g ↔ x ∈ (IdeleNorm.finiteLocalNorm K v).range := by
  cases m with
  | @sp w₁ w₂ h₁ h₂ Φ =>
    refine iff_of_true trivial (local_norm_surjective_at_split_place h2 v ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ?_ x)
    intro h
    exact hm.1 (congrArg Subtype.val h)
  | @ns w h σ η Φ =>
    rw [local_unique v w hm.1 x, hx]
    rfl
end GlobalTheory.CompanionTheory.HasseGp
