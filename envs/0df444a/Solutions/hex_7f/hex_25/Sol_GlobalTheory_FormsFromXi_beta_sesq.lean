-- Prove2me | solution 1 for GlobalTheory.FormsFromXi.beta_sesq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:34.917348+00:00
-- url     : https://prove2.me/submissions/e7e4595d-f6e8-4573-a042-bb0046a48652

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
import Theorems.hex_25.hex_3f.Thm_Formalism_FourierDecayAlt_P_BXiAsm_any_of
import Theorems.hex_cb.hex_08.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_add
import Theorems.hex_8d.hex_8a.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_mono
import Theorems.hex_92.hex_29.Thm_Formalism_FourierDecayAlt_P_JCx2_sq_inCC_smul
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_aa.hex_96.Thm_Formalism_FourierDecayAlt_P_regularized_beta_bound_continuity_sesquilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormsFromXi
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
variable (hXi : B.XiExists)
include hXi
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2 Formalism.FourierDecayAlt.P.JCx4
open scoped ComplexConjugate
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.FormsFromXi
theorem _root_.solution (D : RealPlaceData k r Wp Wq) {A : ℝ} (hA : AB k r ≤ A) {F F' G : Mat k r → (Wq →L[ℂ] Wp)}
    (hF : InCC A 5 F) (hF' : InCC A 5 F') (hG : InCC A 5 G) (c : ℂ) :
    beta D (F + c • F') G = beta D F G + c * beta D F' G ∧
      beta D G (F + c • F') = beta D G F + conj c * beta D G F' := by
  obtain ⟨c0, -, -, -, hβ, -⟩ := BXiAsm.any_of hXi k r Wp Wq D A hA
  obtain ⟨Ξ, hCB, hXi⟩ := hXi k r Wp Wq D A hA
  have hS := (Formalism.FourierDecayAlt.P.regularized_beta_bound_continuity_sesquilinear k r Wp Wq D Ξ A hA hCB hXi).2.2 (1, 1)
    ⟨by norm_num, by norm_num⟩
  have h4 : ∀ {H : Mat k r → (Wq →L[ℂ] Wp)}, InCC A 5 H → InCC A 4 H :=
    fun h => sq_inCC_mono le_rfl (by norm_num) h
  have hcF' : InCC A 5 (c • F') := sq_inCC_smul c hF'
  have hsum : InCC A 5 (F + c • F') := sq_inCC_add hF hcF'
  rw [hβ _ _ hsum hG, hβ _ _ hF hG, hβ _ _ hF' hG, hβ _ _ hG hsum, hβ _ _ hG hF, hβ _ _ hG hF']
  unfold betaInf
  rw [hS.1 _ _ _ (h4 hF) (h4 hcF') (h4 hG), hS.2.2.1 c _ _ (h4 hF') (h4 hG),
    hS.2.1 _ _ _ (h4 hG) (h4 hF) (h4 hcF'), hS.2.2.2 c _ _ (h4 hG) (h4 hF')]
  constructor <;> ring
end GlobalTheory.FormsFromXi
