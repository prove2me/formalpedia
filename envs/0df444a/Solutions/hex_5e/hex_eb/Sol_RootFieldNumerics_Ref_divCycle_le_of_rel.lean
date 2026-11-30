-- Prove2me | solution 1 for RootFieldNumerics.Ref.divCycle_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:39.00543+00:00
-- url     : https://prove2.me/submissions/42055d8b-f840-4d33-8b03-8c29fc2a1883

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_55.hex_35.Thm_RootFieldNumerics_Ref_multAt_eqZ
import Theorems.hex_1b.hex_09.Thm_RootFieldNumerics_Ref_divCycle_applyZ
import Theorems.hex_5d.hex_47.Thm_RootFieldNumerics_Ref_mem_of_mem_divSuppZ
import Theorems.hex_c8.hex_cd.Thm_RootFieldNumerics_Ref_mem_divSupp_of_memZ
import Theorems.hex_4b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95
import Theorems.hex_91.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mem_of_rel_485bc2d573ca
import Theorems.hex_42.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_ne_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
set_option linter.unusedSectionVars false
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace RootFieldNumerics.Ref
theorem _root_.solution {V W : Ideal (MRing ι)} (hV : V.IsPrime) {a b u : MRing ι} (ha : a ∉ V) (hb : b ∉ V)
    (hu : u ∉ W) {n : ℕ} (c : ℕ → MRing ι)
    (hrel : u * a ^ n + ∑ j ∈ Finset.range n, c j * a ^ j * b ^ (n - j) ∈ V) :
    divCycle V b W ≤ divCycle V a W := by
  classical
  by_cases h : W ∈ divSupp V b
  · have hWp := h.1.1.1
    have hVW : V ≤ W := le_sup_left.trans h.1.1.2
    have haW : a ∈ W := SectionOrderAtPoint.mem_of_rel hWp (mem_of_mem_divSuppZ h) hu c (hVW hrel)
    have h' := mem_divSupp_of_memZ hV ha h haW
    rw [divCycle_applyZ, divCycle_applyZ, if_pos h, if_pos h', multAt_eqZ _ _ hWp, multAt_eqZ _ _ hWp]
    exact ENat.toNat_le_toNat
      (SectionOrderAtPoint.locLen_le_of_rel hV ha hb ⟨W, hWp⟩ hVW hu c hrel (locLen_ne_top h.1))
      (locLen_ne_top h'.1)
  · rw [divCycle_applyZ, if_neg h]
    exact Nat.zero_le _
end RootFieldNumerics.Ref
