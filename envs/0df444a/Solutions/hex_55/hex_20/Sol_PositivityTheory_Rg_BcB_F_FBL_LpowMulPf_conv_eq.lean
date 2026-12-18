-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.conv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:36:02.519802+00:00
-- url     : https://prove2.me/submissions/fc9ecf54-d70c-459b-946e-c7be3312885f

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Definitions.hex_c9.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_LpowMulPf
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_CompanionTheory_HintLevel_hint_eq_level
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_44.hex_7d.Thm_PositivityTheory_Rg_BcB_F_FinConv_cv_hecke


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL
open PositivityTheory.Rg.BcB.F.FBL.LpowMulPf
open PositivityTheory.Rg.BcB.F.FinConv (cv cv_hecke)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K K' : Subgroup H)
variable {K K'}
namespace PositivityTheory.Rg.BcB.F.FBL.LpowMulPf
theorem _root_.solution (hKK : K' ≤ K) (hN : K'.relIndex K ≠ 0) (f₁ f₂ : H → ℂ) (h₁ : ∀ x, ∀ k ∈ K', f₁ (x * k) = f₁ x)
    (h₂ : ∀ k ∈ K', ∀ x, f₂ (k * x) = f₂ x) (y : H) :
    cv K f₁ f₂ y = ((K'.relIndex K : ℕ) : ℂ)⁻¹ * ∑ᶠ q : H ⧸ K', f₁ q.out * f₂ (q.out⁻¹ * y) := by
  unfold cv
  refine GlobalTheory.CompanionTheory.HintLevel.hint_eq_level _ K K' _ hKK (fun k hk x => ?_) hN
  show f₁ (x * k) * f₂ ((x * k)⁻¹ * y) = f₁ x * f₂ (x⁻¹ * y)
  rw [h₁ x k hk, mul_inv_rev, mul_assoc, h₂ _ (K'.inv_mem hk)]
end PositivityTheory.Rg.BcB.F.FBL.LpowMulPf
