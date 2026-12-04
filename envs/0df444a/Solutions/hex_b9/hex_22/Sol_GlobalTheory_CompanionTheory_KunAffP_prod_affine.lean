-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.prod_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:50.703198+00:00
-- url     : https://prove2.me/submissions/49f17569-2901-4bd4-b1bb-f6d5c6d27c78

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_e2.hex_6e.Thm_GlobalTheory_isPullback_opens_inf
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K] {X X' P : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution (q : X ⟶ Spec (CommRingCat.of K)) (q' : X' ⟶ Spec (CommRingCat.of K)) (p₁ : P ⟶ X) (p₂ : P ⟶ X')
    (hP : IsPullback p₁ p₂ q q') (V : X.Opens) (V' : X'.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') :
    IsAffineOpen (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') := by
  have H := GlobalTheory.isPullback_opens_inf hP V V' _ rfl
  haveI : IsAffine (V : Scheme.{0}) := hV
  haveI : IsAffine (V' : Scheme.{0}) := hV'
  haveI : IsAffineHom (V'.ι ≫ q') := isAffineHom_of_isAffine _
  haveI : IsAffineHom (Scheme.Hom.resLE p₁ V (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') inf_le_left) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  exact isAffine_of_isAffineHom (Scheme.Hom.resLE p₁ V (p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ V') inf_le_left)
end GlobalTheory.CompanionTheory.KunAffP
