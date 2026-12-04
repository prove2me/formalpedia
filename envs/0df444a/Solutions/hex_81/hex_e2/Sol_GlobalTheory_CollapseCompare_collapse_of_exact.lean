-- Prove2me | solution 1 for GlobalTheory.CollapseCompare.collapse_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:53:55.906754+00:00
-- url     : https://prove2.me/submissions/feba8496-8126-41d7-bb4c-bb78e335d370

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
import Theorems.hex_7d.hex_9f.Thm_GlobalTheory_CollapseCompare_Adapted_prX_cjJ
import Theorems.hex_19.hex_33.Thm_GlobalTheory_CollapseCompare_isHaarMeasure_cj
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_CollapseCompare_map_cjJ
import Theorems.hex_9b.hex_f9.Thm_GlobalTheory_CollapseCompare_hasConductor_mulShift
import Theorems.hex_6f.hex_6f.Thm_GlobalTheory_CollapseCompare_exists_reduction
import Theorems.hex_0d.hex_f2.Thm_GlobalTheory_CollapseCompare_isCO_cjJ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fc.hex_d1.Thm_GlobalTheory_LatPair_hasConductor_mulShift
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_SplitWeil_Model_exists_isUnitVol
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_SplitWeil_exists_hasConductor_of_continuous
import Theorems.hex_7c.hex_b3.Thm_GlobalTheory_SplitWeil_exists_hasConductor_one
import Theorems.hex_d5.hex_3f.Thm_GlobalTheory_SplitWeil_exists_isUnitVol
import Theorems.hex_42.hex_34.Thm_GlobalTheory_StepData_volN_stabLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.FlatOmegaSeries
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CollapseCompare
namespace GlobalTheory.CollapseCompare
theorem _root_.solution (H : SymChain.CollapseExact) : IndefiniteRowSideFullHecke.FlatOmegaSeries.Collapse := by
  intro k _ _ _ _ _ _ n _ _ c hc ν μX μG hν hX hG J ho hcp bas
  have hv := (ENNReal.toReal_pos_iff.1 (volN_stabLat ν bas))
  set m : Measure (GL n k) := volN ν n c 1 ((stabLat bas).subgroupOf (N k n c 1)) • μX with hmdef
  have hm : m.IsHaarMeasure := Measure.IsHaarMeasure.smul _ hv.1.ne' hv.2.ne
  have hres : IndefiniteRowSideFullHecke.FramePositiveSum.rescale ν bas m = μX := by
    rw [IndefiniteRowSideFullHecke.FramePositiveSum.rescale, hmdef, smul_smul, ENNReal.inv_mul_cancel hv.1.ne' hv.2.ne, one_smul]
  obtain ⟨ν₀, hν₀⟩ := exists_isUnitVol k
  have := hν₀.1
  obtain ⟨ψ₁, hψ₁⟩ := exists_hasConductor_one k
  obtain ⟨p1, p2, -⟩ := H k ψ₁ ν₀ hψ₁ hν₀ n n c hc 1 ⟨J, 1⟩ 0 (zero_mem _) ⟨ho, hcp⟩
    (fun h => funext fun x => by simp [om])
    (fun β ⟨h, _, hh⟩ => absurd (funext fun x => by simp [flat, opE, om]) hh) bas m hm μG hG
  refine ⟨_, div_pos p1 p2, fun n' _ _ ψ hψ hψ1 μ lam Φ h1 h2 => ?_⟩
  obtain ⟨β, hβ⟩ := exists_hasConductor_of_continuous ψ hψ hψ1
  obtain ⟨t, r, Φ₀, hΦ₀, ht, hr, a1, a2, a4, a3⟩ := exists_reduction β ν ν₀ ψ μ J lam bas Φ.2 h1 h2
  obtain ⟨-, -, H'⟩ := H k _ ν₀ (hasConductor_mulShift hβ) hν₀ n n' c hc μ ⟨cjJ t J, cjLam t lam⟩ Φ₀ hΦ₀
    (isCO_cjJ t ho hcp) a1 a2 (t⁻¹ * bas) m hm _ (isHaarMeasure_cj t μG)
  rw [a4, hres, map_cjJ, ht.prX_cjJ] at H'
  exact (a3 μX μG _ H').collapsesWith
end GlobalTheory.CollapseCompare
