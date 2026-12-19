-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices.memInd2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:53:50.09614+00:00
-- url     : https://prove2.me/submissions/f3ce7eaf-2a37-482d-ab16-f8fcc110f2dd

import Definitions.hex_d3.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksSl
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_e8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFiniteFormsGLSingleCharSpanMem
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_d5.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_ActFinApply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_47.hex_69.Thm_GlobalTheory_FiltrationEquivalenceRelation_expand
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_67.hex_93.Thm_GlobalTheory_LieONB_expand
import Theorems.hex_e1.hex_f3.Thm_GlobalTheory_ThetaLine_expand
import Theorems.hex_a7.hex_ae.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockDerivatives_lsF_sub_LS
import Theorems.hex_0b.hex_bc.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockDerivatives_rsF_sub_RS
import Theorems.hex_3a.hex_0b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_BlockSlices_expand
import Theorems.hex_af.hex_4c.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_sum_mem_tens2
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_16.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalPerpBasis_expand
import Theorems.hex_e9.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_expand
import Theorems.hex_0d.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_expand
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl PositivityTheory.Rg.Rs GlobalTheory.BlockCap
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockDerivatives
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r s : ℕ}
variable {U : Submodule ℂ (Sm E (r + s))} (hU : IsAutSt U) {c : ℂ} {T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s)}
  (hT : IsSliceMap U c T)
include hU hT
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
theorem _root_.solution : ∀ ψ ∈ U, MemInd2 (LS U T) (RS U T) (T ψ) := by
  intro ψ hψ
  refine ⟨hT.unipInv ψ hψ, fun k g => ?_⟩
  obtain ⟨n, b, q, hb, hq, he⟩ := expand hU hT ψ hψ k g
  have e : (fun m => (T ψ).1 (lev (Ad E) r s m * (infGL E (r + s) (Unitary.toUnits k) * finGL E (r + s) g))) =
      fun m => ∑ i, (b i).1 m.1 * (q i).1 m.2 := funext he
  rw [e]
  exact ParabolicProjection.sum_mem_tens2 (fun i => Submodule.span_le.2 (lsF_sub_LS hψ k g) (hb i))
    (fun i => rsF_sub_RS hψ k g (hq i))
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockSlices
