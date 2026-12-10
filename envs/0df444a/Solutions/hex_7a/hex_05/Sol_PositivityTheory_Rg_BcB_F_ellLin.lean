-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.ellLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:18:30.191514+00:00
-- url     : https://prove2.me/submissions/b05d989a-9ff3-477a-88ec-794e909a423f

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Definitions.hex_4e.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IntegrableCut
import Theorems.hex_57.hex_48.Thm_PositivityTheory_Rg_BcB_F_Ell_cutTrD_sum
import Theorems.hex_eb.hex_73.Thm_PositivityTheory_Rg_BcB_CG_isTest2J_smul
import Theorems.hex_cb.hex_95.Thm_PositivityTheory_Rg_BcB_CG_isTest2J_sum
import Theorems.hex_b0.hex_61.Thm_PositivityTheory_Rg_BcB_E1_bridge_holds
import Theorems.hex_66.hex_64.Thm_PositivityTheory_Rg_BcB_E1_domEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (h : D4.EllFormula2J) : EllLin := by
  intro E _ _ _ _ a b _ _ _ _ μ₁ _ μ₂ _ J s c φ r hr hφ
  obtain ⟨C, hC, hE⟩ := h E a b
  obtain ⟨F₁, hF₁⟩ := E1.domEx_holds E a μ₁
  obtain ⟨F₂, hF₂⟩ := E1.domEx_holds E b μ₂
  obtain ⟨D, -, hD⟩ := E1.bridge_holds E a b μ₁ μ₂ F₁ F₂ hF₁ hF₂
  have hτ : 0 ≤ C * (1 + r) := mul_nonneg hC (by linarith)
  have hs : D4.IsTest2J (∑ j ∈ s, c j • φ j) r := isTest2J_sum s fun j hj => isTest2J_smul (c j) (hφ j hj)
  rw [← hE μ₁ μ₂ F₁ F₂ (C * (1 + r)) r _ hF₁ hF₂ hs hr le_rfl, ← hD,
    Ell.cutTrD_sum D hτ s c φ fun j hj => ⟨(hφ j hj).cont, (hφ j hj).supp⟩]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hD, hE μ₁ μ₂ F₁ F₂ (C * (1 + r)) r _ hF₁ hF₂ (hφ j hj) hr le_rfl]
end PositivityTheory.Rg.BcB.F
