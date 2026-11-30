-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ArchBd.chart_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:58.359852+00:00
-- url     : https://prove2.me/submissions/7b875b9a-b7db-43c5-a488-bb53aaf43ab6

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Theorems.hex_a6.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_aeval_chart_eq_zero
import Theorems.hex_d3.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_bound
import Theorems.hex_9a.hex_35.Thm_P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f
import Theorems.hex_d4.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_norm_root_le
import Theorems.hex_89.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_monic
import Theorems.hex_f0.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_chart_ratio
import Theorems.hex_47.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_prod_zpow_mul
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_aeval_scaled_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.ArchBd
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (q m : ℕ) (u : Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hI : (m : Ω) * u ^ q * ∏ k, y ⟨k, c k⟩ ^ (-((q : ℤ) * a k)) ∈ integralClosure (chartRingZ y c) Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k, z ⟨k, c k⟩ ≠ 0) → (∀ p, ‖z p‖ ≤ ‖z ⟨p.1, c p.1⟩‖) →
      (∀ f ∈ mCoordIdeal y, aeval z f = 0) → ∀ val : ℂ, HasVal y a u z val →
        ‖(m : ℂ) * val ^ q * ∏ k, z ⟨k, c k⟩ ^ (-((q : ℤ) * a k))‖ ≤ B := by
  obtain ⟨Q, hQ, hQt⟩ := exists_monic y c hI
  choose Bf hB0 hB using fun i => exists_bound (ι := ι) (Q.coeff i)
  have hT0 : 0 ≤ ∑ i ∈ Finset.range (Q.natDegree + 1), Bf i := Finset.sum_nonneg fun i _ => hB0 i
  refine ⟨1 + ∑ i ∈ Finset.range (Q.natDegree + 1), Bf i, by linarith, ?_⟩
  intro z hz hmax hP val hv
  obtain ⟨dg, dh, g, h, hg, hh, hd, e₁, hz0, e₂⟩ := hv
  have ry := chart_ratio y c hc a dg dh g h hg hh hd u e₁
  have rz := chart_ratio z c hz a dg dh g h hg hh hd val e₂
  let α : MRing ι →+* Ω := (aeval (chartVec y c) : MRing ι →ₐ[ℤ] Ω).toRingHom
  let β : MRing ι →+* ℂ := (aeval (chartVec z c) : MRing ι →ₐ[ℤ] ℂ).toRingHom
  have hα : ∀ f, α f = aeval (chartVec y c) f := fun _ => rfl
  have hβ : ∀ f, β f = aeval (chartVec z c) f := fun _ => rfl
  have hh0 : β h ≠ 0 := by
    have e : aeval (chartVec z c) h = aeval z h * ∏ k, (z ⟨k, c k⟩)⁻¹ ^ dh k :=
      aeval_scaled_homog z (fun k => (z ⟨k, c k⟩)⁻¹) hh
    rw [hβ, e]
    exact mul_ne_zero hz0 (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (inv_ne_zero (hz k)))
  have hroot := eval₂_div_eq_zero α β
    (fun f hf => aeval_chart_eq_zero y z c hc hz hP f hf) Q _ ((m : MRing ι) * g ^ q) (h ^ q) hQt
    (by
      rw [prod_zpow_mul (fun k => y ⟨k, c k⟩)]
      simp only [map_mul, map_pow, map_natCast, hα, ry]
      ring)
    (by rw [map_pow]; exact pow_ne_zero _ hh0)
  have hW : β ((m : MRing ι) * g ^ q) / β (h ^ q) = (m : ℂ) * val ^ q * ∏ k, z ⟨k, c k⟩ ^ (-((q : ℤ) * a k)) := by
    rw [prod_zpow_mul (fun k => z ⟨k, c k⟩)]
    simp only [map_mul, map_pow, map_natCast]
    rw [hβ g, rz, ← hβ h, div_eq_iff (pow_ne_zero _ hh0)]
    ring
  rw [hW] at hroot
  have hw1 : ∀ p, ‖chartVec z c p‖ ≤ 1 := by
    intro p
    have : ‖z ⟨p.1, c p.1⟩‖ ≠ 0 := norm_ne_zero_iff.2 (hz p.1)
    rw [chartVec, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (hmax p) (norm_nonneg _)
  refine norm_root_le (Q.map β) (hQ.map β) _ (by rwa [Polynomial.eval_map]) _ hT0 fun i => ?_
  rw [Polynomial.coeff_map]
  by_cases hi : i ∈ Finset.range (Q.natDegree + 1)
  · exact (hB i _ hw1).trans (Finset.single_le_sum (fun j _ => hB0 j) hi)
  · have : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hi)
    rw [this, map_zero, norm_zero]
    exact hT0
end GlobalTheory.CompanionTheory.Ar.ArchBd
