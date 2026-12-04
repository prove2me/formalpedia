-- Prove2me | solution 1 for GlobalTheory.CollapseCompare.weak_of_collapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:00.126657+00:00
-- url     : https://prove2.me/submissions/ad92d8ab-1e14-4bf8-af96-4936ebc319df

import Mathlib
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_3d.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_FlatOmegaSeries
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompBlocks
import Definitions.hex_82.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemNormalizerOfTri
import Definitions.hex_0a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulFrameMulFrameInvApply
import Definitions.hex_dc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoreIffCollapsesWith
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_CollapseCompare_Core_collapsesWith
import Theorems.hex_19.hex_33.Thm_GlobalTheory_CollapseCompare_isHaarMeasure_cj
import Theorems.hex_9b.hex_f9.Thm_GlobalTheory_CollapseCompare_hasConductor_mulShift
import Theorems.hex_6f.hex_6f.Thm_GlobalTheory_CollapseCompare_exists_reduction
import Theorems.hex_0d.hex_f2.Thm_GlobalTheory_CollapseCompare_isCO_cjJ
import Theorems.hex_fc.hex_d1.Thm_GlobalTheory_LatPair_hasConductor_mulShift
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_SplitWeil_Model_exists_isUnitVol
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_SplitWeil_exists_hasConductor_of_continuous
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_SplitWeil_exists_isUnitVol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.FlatOmegaSeries
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CollapseCompare
namespace GlobalTheory.CollapseCompare
theorem _root_.solution (H : SymChain.Collapse) : CollapseWeak := by
  intro k _ _ _ _ _ _ n _ _ c hc ν μX μG hν hX hG J ho hcp bas n' _ _ ψ hψ hψ1 μ lam Φ h1 h2
  obtain ⟨β, hβ⟩ := exists_hasConductor_of_continuous ψ hψ hψ1
  obtain ⟨ν₀, hν₀⟩ := exists_isUnitVol k
  have := hν₀.1
  obtain ⟨t, r, Φ₀, hΦ₀, -, hr, a1, a2, -, a3⟩ := exists_reduction β ν ν₀ ψ μ J lam bas Φ.2 h1 h2
  obtain ⟨κ, hκ, H'⟩ := H k _ ν₀ (hasConductor_mulShift hβ) hν₀ n n' c hc μ ⟨cjJ t J, cjLam t lam⟩ Φ₀ hΦ₀
    (isCO_cjJ t ho hcp) a1 a2 (t⁻¹ * bas) (r⁻¹ • μX) (Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hr)) _
    (isHaarMeasure_cj t μG)
  exact ⟨κ, hκ, (a3 μX μG κ H').collapsesWith⟩
end GlobalTheory.CollapseCompare
