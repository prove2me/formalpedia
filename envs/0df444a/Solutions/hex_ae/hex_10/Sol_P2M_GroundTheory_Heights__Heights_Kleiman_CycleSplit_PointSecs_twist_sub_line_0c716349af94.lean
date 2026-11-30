-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_twist_sub_line_0c716349af94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:50.204134+00:00
-- url     : https://prove2.me/submissions/10b5ce7b-adfb-4331-be49-11a17ad0758d

import Mathlib
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Definitions.hex_46.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointSecsLen
import Theorems.hex_e0.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_mem_chartRing_iff_2375228b31d6
import Theorems.hex_93.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_PointSecs_chart_inv_mem_4c50d429412d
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
variable {S : Type u} [CommRing S] {K : Type w} [Field K] [Algebra S K] {N : ℕ} {y : Fin (N + 1) → K}
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
theorem _root_.solution (hdim : ringKrullDim (Poly S N ⧸ primeOf (S := S) y) ≤ 1) {j : Fin (N + 1)}
    (hj : y j ≠ 0) (Q : LineBundle S y) (c : ℤ) (I : Chart y) :
    ∃ f : K, f ≠ 0 ∧ ∀ z, z ∈ (Q.twist (twistSys S y c)).sub I ↔
      ∃ a ∈ chartRing S y (singleChart hj), z = a * f := by
  have hI := mem_chartRing_iff hdim hj I
  obtain ⟨Q', hQ'⟩ := Q.invertible I
  have h1 : (1 : K) ∈ Q.sub I * Q' := by
    rw [hQ', Submodule.mem_one]
    exact ⟨1, map_one _⟩
  have hex : ∃ m ∈ Q.sub I, ∃ n ∈ Q', m * n ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hle : Q.sub I * Q' ≤ ⊥ := Submodule.mul_le.mpr fun m hm n hn => by
      rw [Submodule.mem_bot]; exact hcon m hm n hn
    exact one_ne_zero ((Submodule.mem_bot _).mp (hle h1))
  obtain ⟨m0, hm0, n, hn, hmn⟩ := hex
  have hqn : ∀ q ∈ Q.sub I, q * n ∈ chartRing S y (singleChart hj) := by
    intro q hq
    have := Submodule.mul_mem_mul hq hn
    rw [hQ', Submodule.mem_one] at this
    obtain ⟨a, ha⟩ := this
    rw [← ha]
    exact (hI _).mp a.2
  obtain ⟨i, hi⟩ := I.2.1
  have hyi : y i ≠ 0 := (mem_support y).mp (I.2.2 hi)
  have hm0' : m0 ≠ 0 := left_ne_zero_of_mul hmn
  have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn
  have hinv := chart_inv_mem hdim hj (hqn m0 hm0)
  have hyic : y i ^ c ≠ 0 := zpow_ne_zero _ hyi
  refine ⟨y i ^ c * m0, mul_ne_zero hyic hm0', fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine Submodule.span_induction (p := fun z _ => ∃ a ∈ chartRing S y (singleChart hj), z = a * (y i ^ c * m0))
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨q, hq, x, hx, rfl⟩
      change q ∈ twistMod S y c I at hq
      rw [twistMod_eq_span c I hi, Submodule.mem_span_singleton] at hq
      obtain ⟨b, rfl⟩ := hq
      refine ⟨b * (x * n) * (m0 * n)⁻¹, mul_mem (mul_mem ((hI _).mp b.2) (hqn x hx)) hinv, ?_⟩
      rw [chartRing_smul_def, smul_eq_mul]
      field_simp
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, add_mem ha hb, by ring⟩
    · rintro b _ _ ⟨a, ha, rfl⟩
      exact ⟨b * a, mul_mem ((hI _).mp b.2) ha, by rw [chartRing_smul_def]; ring⟩
  · rintro ⟨a, ha, rfl⟩
    have hyc : y i ^ c ∈ (twistSys S y c).sub I := by
      change y i ^ c ∈ twistMod S y c I
      rw [twistMod_eq_span c I hi]
      exact Submodule.mem_span_singleton_self _
    have hgen : y i ^ c * m0 ∈ (Q.twist (twistSys S y c)).sub I :=
      Submodule.subset_span ⟨y i ^ c, hyc, m0, hm0, rfl⟩
    have := Submodule.smul_mem _ (⟨a, (hI a).mpr ha⟩ : chartRing S y I) hgen
    rwa [chartRing_smul_def] at this
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.PointSecs
