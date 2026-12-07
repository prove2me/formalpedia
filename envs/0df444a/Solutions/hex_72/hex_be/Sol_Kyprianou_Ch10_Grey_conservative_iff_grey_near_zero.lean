-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.conservative_iff_grey_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:27:12.662177+00:00
-- url     : https://prove2.me/submissions/c5cd9b99-c7cb-40b7-ba14-c559b7f73eb2

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_a1.hex_87.Thm_Kyprianou_Ch10_Grey_grey_from_conservative_on_negative_branch
import Theorems.hex_f9.hex_15.Thm_Kyprianou_Ch10_Grey_conservative_from_grey_on_negative_branch
import Theorems.hex_84.hex_2f.Thm_Kyprianou_Ch10_Grey_near_zero_divergence_implies_no_killing
import Theorems.hex_45.hex_a7.Thm_Kyprianou_Ch10_Grey_conservative_no_killing

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

private theorem inverse_lintegral_Ioo_top {b : ℝ} (hb : 0 < b) :
    (∫⁻ s in Ioo (0 : ℝ) b, ENNReal.ofReal (s⁻¹)) = ⊤ := by
  by_contra hn
  have hm : Measurable (fun s : ℝ => s⁻¹) := measurable_inv
  have hp : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) b)] (fun s : ℝ => s⁻¹) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs => inv_nonneg.mpr hs.1.le)
  have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Ioo (0 : ℝ) b) :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp hn
  have hh : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo (0 : ℝ) b) := by
    simpa only [Real.rpow_neg_one] using hi
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hh)

private theorem grey_of_linear_upper (T : Mechanism.Parameters) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, |Mechanism.psi T (Real.toNNReal r)| ≤ C * r) :
    GreyNearZeroDivergence T := by
  intro δ hδ
  let b := min (1 : ℝ) (δ : ℝ)
  have hb : 0 < b := lt_min zero_lt_one (by exact_mod_cast hδ)
  let k : Mass := ENNReal.ofReal C⁻¹
  have hk : k ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC))
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal (s⁻¹)) := measurable_inv.ennreal_ofReal
  have hLower : (∫⁻ s in Ioo (0 : ℝ) b, k * ENNReal.ofReal (s⁻¹)) = ⊤ := by
    rw [lintegral_const_mul k hm, inverse_lintegral_Ioo_top hb, ENNReal.mul_top hk]
  apply top_unique
  rw [← hLower]
  calc
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) b, reciprocalAbsMechanism T (Real.toNNReal s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hh := hbound s ⟨hs.1, hs.2.trans_le (min_le_left ..)⟩
      by_cases hz : Mechanism.psi T (Real.toNNReal s) = 0
      · simp [reciprocalAbsMechanism, hz]
      · rw [reciprocalAbsMechanism, if_neg hz]
        rw [show k * ENNReal.ofReal s⁻¹ = ENNReal.ofReal (1 / (C * s)) by
          rw [show 1 / (C * s) = C⁻¹ * s⁻¹ by simp [div_eq_mul_inv, mul_inv_rev, mul_comm]]
          exact (ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)).symm]
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (abs_pos.mpr hz) hh)
    _ ≤ _ := by
      apply lintegral_mono_set
      intro s hs
      exact ⟨hs.1,hs.2.le.trans (min_le_right ..)⟩

private theorem conservative_of_nonnegative {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T)
    (hn : ∀ θ : Time, 0 ≤ Mechanism.psi T θ) : ConservativePopulation Y := by
  obtain ⟨u,hu,hlap⟩ := hT
  intro x t
  let f : ℝ → ℝ := fun r => u r 0
  have hmono : AntitoneOn f (Icc 0 (t : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => -Mechanism.psi T (Real.toNNReal (u s 0))) (convex_Icc 0 (t : ℝ))
    · intro s hs
      exact ((hu.2 s hs.1 0).2.continuousWithinAt).mono fun _ hz => hz.1
    · rw [interior_Icc]
      intro s hs
      exact (hu.2 s hs.1.le 0).2.mono fun _ hz => hz.1.le
    · rw [interior_Icc]
      intro s _
      exact neg_nonpos.mpr (hn _)
  have hle := hmono ⟨le_rfl,t.coe_nonneg⟩ ⟨t.coe_nonneg,le_rfl⟩ t.coe_nonneg
  change u (t : ℝ) 0 ≤ u 0 0 at hle
  have hu0 : u (t : ℝ) 0 = 0 := le_antisymm
    (by simpa [hu.1 0] using hle) (hu.2 _ t.coe_nonneg 0).1
  have hv : laplace Y x t 0 = 1 := by
    rw [hlap,hu0]
    simp [expNegMass]
  have hm : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
    (Y.measurable_coordinate t (measurableSet_singleton (⊤ : Mass))).compl
  have hEq : (fun ω => expNegMass 0 (Y.process t ω)) =
      Set.indicator {ω | Y.process t ω ≠ ⊤} (1 : Ω → Mass) := by
    funext ω
    by_cases hfin : Y.process t ω = ⊤ <;> simp [hfin,expNegMass]
  rwa [laplace,hEq,lintegral_indicator_one hm] at hv

private theorem secant_le (p : ℝ → ℝ) (hc : ConvexOn ℝ (Ici 0) p)
    (h0 : p 0 = 0) {v ε : ℝ} (hv : 0 ≤ v) (hε : 0 < ε) (hve : v ≤ ε) :
    p v ≤ (v/ε) * p ε := by
  have hr : 0 ≤ v/ε := div_nonneg hv hε.le
  have hr1 : v/ε ≤ 1 := (div_le_iff₀ hε).mpr (by simpa using hve)
  have hh := hc.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show ε ∈ Ici 0 from hε.le)
    (sub_nonneg.mpr hr1) hr (show 1 - v/ε + v/ε = 1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,h0] at hh
  rwa [div_mul_cancel₀ v hε.ne'] at hh

/-- The full conservativeness criterion in Theorem 10.3, without a
finite-slope or no-killing assumption. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T) :
    ConservativePopulation Y ↔ GreyNearZeroDivergence T := by
  obtain ⟨_,hC,hconv⟩ := Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have hn : T.killing ≠ 0 → (ConservativePopulation Y ↔ GreyNearZeroDivergence T) := by
    intro hkill
    exact ⟨fun hc => False.elim (hkill (Kyprianou.Ch10.Grey.conservative_no_killing Y T hT hc)),
      fun hg => False.elim (hkill (Kyprianou.Ch10.Grey.near_zero_divergence_implies_no_killing T
        hC.continuousAt hg))⟩
  by_cases hk : T.killing = 0
  · let p := fun v : ℝ => Mechanism.psi T (Real.toNNReal v)
    have h0 : p 0 = 0 := by simp [p,Mechanism.psi,Mechanism.jumpIntegrand,hk]
    by_cases hneg : ∃ ε : ℝ, 0 < ε ∧ p ε < 0
    · obtain ⟨ε,hε,hnε⟩ := hneg
      have hcont : ContinuousOn p (Icc 0 ε) := (hC.comp continuous_real_toNNReal).continuousOn
      have hn' (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) ε) : p x < 0 :=
        (secant_le p hconv h0 hx.1.le hε hx.2).trans_lt
          (mul_neg_of_pos_of_neg (div_pos hx.1 hε) hnε)
      exact ⟨fun hc => Kyprianou.Ch10.Grey.grey_from_conservative_on_negative_branch Y T hT hc ε hε hcont hn',
        fun hg => Kyprianou.Ch10.Grey.conservative_from_grey_on_negative_branch Y T hT hg ε hε hcont hn'⟩
    · have hnon (v : ℝ) (hv : 0 ≤ v) : 0 ≤ p v := by
        rcases eq_or_lt_of_le hv with rfl | h
        · simp [h0]
        · exact le_of_not_gt (fun h' => hneg ⟨v,h,h'⟩)
      have hpop : ConservativePopulation Y :=
        conservative_of_nonnegative Y T hT (by
          intro θ
          simpa [p,Real.toNNReal_coe] using hnon (θ : ℝ) θ.coe_nonneg)
      have hGrey : GreyNearZeroDivergence T := by
        let C := max 1 (p 1)
        apply grey_of_linear_upper T C (lt_of_lt_of_le zero_lt_one (le_max_left ..))
        intro r hr
        change |p r| ≤ C*r
        rw [abs_of_nonneg (hnon r hr.1.le)]
        have h := secant_le p hconv h0 hr.1.le zero_lt_one hr.2.le
        rw [div_one,mul_comm r (p 1)] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le)
      exact ⟨fun _ => hGrey,fun _ => hpop⟩
  · exact hn hk
