-- Prove2me | solution 1 for LevelTowerAlt.N1.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:25.463693+00:00
-- url     : https://prove2.me/submissions/07b9c9b0-0f27-4a74-aa15-20eae8bd9ce8

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_0e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEq
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_40.hex_77.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
import Theorems.hex_f9.hex_48.Thm_LevelTowerAlt_N1_homog_sub
import Theorems.hex_40.hex_71.Thm_LevelTowerAlt_N1_cMon_notMem
import Theorems.hex_b4.hex_dd.Thm_LevelTowerAlt_N1_aeval_cMon
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_d0.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_form_dh
import Theorems.hex_87.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_cMon
import Theorems.hex_9f.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_mul
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open LevelTowerAlt.N1
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace LevelTowerAlt.N1
theorem _root_.solution (y : (Σ k, J k) → Ω) (c : ∀ k, J k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (lam : Ω) (hl : lam ≠ 0) (b : K → ℤ)
    (h1 : lam * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ (dh y c).range) (h2 : (lam * ∏ k, y ⟨k, c k⟩ ^ (-b k))⁻¹ ∈ (dh y c).range) :
    ∃ (F G : MRing J) (dF dG : K → ℕ), IsMultiHomog F dF ∧ IsMultiHomog G dG ∧ (∀ k, (dF k : ℤ) = dG k + b k) ∧
      aeval y F = lam * aeval y G ∧
      ∀ W : Ideal (MRing J), W.IsPrime → mCoordIdeal y ≤ W → (∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) → F ∉ W ∧ G ∉ W := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨f', hf'⟩ := h2
  obtain ⟨D, g, hg, e⟩ := exists_form_dh hc f
  obtain ⟨D', g', hg', e'⟩ := exists_form_dh hc f'
  replace e : dh y c g = lam * ∏ k, y ⟨k, c k⟩ ^ (-b k) := e.trans hf
  replace e' : dh y c g' = (lam * ∏ k, y ⟨k, c k⟩ ^ (-b k))⁻¹ := e'.trans hf'
  have hw : lam * ∏ k, y ⟨k, c k⟩ ^ (-b k) ≠ 0 :=
    mul_ne_zero hl (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k))
  refine ⟨g * cMon c (fun k => (b k).toNat), cMon c (D + fun k => (-b k).toNat), D + fun k => (b k).toNat, _,
    homog_mul hg (homog_cMon _ _), homog_cMon _ _, fun k => ?_, ?_, fun W hW hP hX => ⟨fun h => ?_, cMon_notMem hW hX _⟩⟩
  · simp only [Pi.add_apply]; push_cast; omega
  · rw [map_mul, aeval_eq_dh_mul y c hc hg, e, aeval_cMon, aeval_cMon, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k), ← zpow_add₀ (hc k)]
    congr 1
    simp only [Pi.add_apply]; push_cast; omega
  · have hgW : g ∈ W := (hW.mem_or_mem h).resolve_right (cMon_notMem hW hX _)
    have hm : g * g' - cMon c (D + D') ∈ mCoordIdeal y := by
      rw [mem_coord_iff y (homog_sub (homog_mul hg hg') (homog_cMon _ _)), map_sub, map_mul,
        aeval_eq_dh_mul y c hc hg, aeval_eq_dh_mul y c hc hg', e, e', aeval_cMon, mul_mul_mul_comm,
        mul_inv_cancel₀ hw, one_mul, ← Finset.prod_mul_distrib]
      simp [pow_add]
    refine cMon_notMem hW hX (D + D') ?_
    have : cMon c (D + D') = g * g' - (g * g' - cMon c (D + D')) := by ring
    rw [this]
    exact W.sub_mem (W.mul_mem_right _ hgW) (hP hm)
end LevelTowerAlt.N1
