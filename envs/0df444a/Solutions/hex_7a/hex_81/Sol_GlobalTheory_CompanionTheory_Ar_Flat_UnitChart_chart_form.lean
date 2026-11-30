-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.chart_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:11.606485+00:00
-- url     : https://prove2.me/submissions/d1997260-09c6-4f74-8e54-4dac8ec8de0f

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Theorems.hex_91.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_mul
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_add
import Theorems.hex_c9.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_C
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_X
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_homog_cMon
import Theorems.hex_63.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_cMon

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {r : Ω}
    (hr : r ∈ chartRingZ y c) :
    ∃ (m : K → ℕ) (G : MRing ι), IsMultiHomog G m ∧ r * ∏ k, y ⟨k, c k⟩ ^ m k = aeval y G := by
  classical
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨Pi.single p.1 1, X p, homog_X p, ?_⟩
    rw [aeval_X, Finset.prod_eq_single p.1 (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
      (by simp), Pi.single_eq_same, pow_one, div_mul_cancel₀ _ (hc p.1)]
  | algebraMap z =>
    exact ⟨0, C z, homog_C z, by simp⟩
  | add x1 x2 _ _ ih1 ih2 =>
    obtain ⟨m1, G1, hG1, e1⟩ := ih1
    obtain ⟨m2, G2, hG2, e2⟩ := ih2
    refine ⟨m1 + m2, G1 * cMon c m2 + G2 * cMon c m1,
      homog_add (homog_mul hG1 (homog_cMon c m2))
        (by rw [add_comm m1 m2]; exact homog_mul hG2 (homog_cMon c m1)), ?_⟩
    rw [map_add, map_mul, map_mul, aeval_cMon, aeval_cMon, ← e1, ← e2]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
  | mul x1 x2 _ _ ih1 ih2 =>
    obtain ⟨m1, G1, hG1, e1⟩ := ih1
    obtain ⟨m2, G2, hG2, e2⟩ := ih2
    refine ⟨m1 + m2, G1 * G2, homog_mul hG1 hG2, ?_⟩
    rw [map_mul, ← e1, ← e2]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring
end GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
