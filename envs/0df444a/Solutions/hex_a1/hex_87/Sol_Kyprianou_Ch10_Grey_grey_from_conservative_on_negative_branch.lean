-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.grey_from_conservative_on_negative_branch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:24:21.726667+00:00
-- url     : https://prove2.me/submissions/9a3be148-8ae2-4954-bf7b-77347355d468

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_cd.hex_db.Thm_Kyprianou_Ch10_Grey_nonnegative_derivative_prevents_downcross
import Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip
import Theorems.hex_2a.hex_6a.Thm_Kyprianou_Ch10_Grey_cumulant_continuous_at_zero_parameter

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

private theorem barrier (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {s t a b ε : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ha : 0 < a) (hab : a < b) (hb : b ≤ ε)
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0)
    (hstart : b ≤ u s θ) : a < u t θ := by
  let f : ℝ → ℝ := fun r => u (s+r) θ
  let d : ℝ → ℝ := fun r => -Mechanism.psi T (Real.toNNReal (f r))
  have hf : ContinuousOn f (Icc 0 (t-s)) := by
    have hc : ContinuousOn (fun r => u r θ) (Ici (0 : ℝ)) :=
      fun r hr => (hu.2 r hr θ).2.continuousWithinAt
    exact hc.comp (continuous_const.add continuous_id).continuousOn
      (fun r hr => add_nonneg hs hr.1)
  have hd : ∀ r ∈ Ioo (0 : ℝ) (t-s), HasDerivAt f (d r) r := by
    intro r hr
    have hsr : 0 < s+r := add_pos_of_nonneg_of_pos hs hr.1
    have hu' := (hu.2 (s+r) hsr.le θ).2.hasDerivAt (Ici_mem_nhds hsr)
    exact (hu'.comp r ((hasDerivAt_id r).const_add s)).congr_deriv (by simp [d,f])
  have hsign : ∀ r ∈ Ioo (0 : ℝ) (t-s), f r ∈ Icc a b → 0 ≤ d r :=
    fun r _ h => neg_nonneg.mpr (hneg _ ⟨ha.trans_le h.1, h.2.trans hb⟩).le
  have h := Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross f d (sub_nonneg.mpr hst) hf hd hsign hab
    (by simpa [f] using hstart)
  simpa [f, add_sub_cancel_left] using h

/-- Conservativeness forces the near-zero Grey divergence on the
negative-mechanism branch: a finite reciprocal integral would bound
elapsed time uniformly for small positive initial Laplace parameters. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T)
    (hc : ConservativePopulation Y) (ε : ℝ) (hε : 0 < ε)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc 0 ε))
    (hneg : ∀ v ∈ Ioc (0 : ℝ) ε, Mechanism.psi T (Real.toNNReal v) < 0) :
    GreyNearZeroDivergence T := by
  intro δ hδ
  by_contra hfin
  obtain ⟨u,hu,hlap⟩ := hT
  let b := min ε (δ : ℝ)
  have hb : 0 < b := lt_min hε (by exact_mod_cast hδ)
  have hbε : b ≤ ε := min_le_left ..
  let g := fun v : ℝ => reciprocalAbsMechanism T (Real.toNNReal v)
  let L := ∫⁻ v in Ioc (0 : ℝ) b, g v
  have hLle : L ≤ ∫⁻ v in Ioc (0 : ℝ) (δ : ℝ), g v :=
    lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right ..))
  have hL : L ≠ ⊤ := ne_top_of_le_ne_top hfin hLle
  let t : Time := Real.toNNReal (L.toReal + 1)
  have ht : (t : ℝ) = L.toReal + 1 := Real.coe_toNNReal _ (by positivity)
  have hLaplace : laplace Y 1 t 0 = 1 := by
    unfold laplace
    have hm : MeasurableSet {ω | Y.process t ω ≠ ⊤} :=
      (Y.measurable_coordinate t (measurableSet_singleton (⊤ : Mass))).compl
    have hh : (fun ω => expNegMass 0 (Y.process t ω)) =
        Set.indicator {ω | Y.process t ω ≠ ⊤} (1 : Ω → Mass) := by
      funext ω
      by_cases hf : Y.process t ω = ⊤ <;> simp [hf,expNegMass]
    rw [hh,lintegral_indicator_one hm,hc 1 t]
  have hu0 : u (t : ℝ) 0 = 0 := by
    have h := hlap 1 t 0
    rw [hLaplace] at h
    have h' : ENNReal.ofReal (Real.exp (-(Real.toNNReal (u (t : ℝ) 0) : ℝ))) = 1 := by
      simpa [expNegMass] using h.symm
    have hh : -((Real.toNNReal (u (t : ℝ) 0) : ℝ)) = 0 :=
      Real.exp_injective (by simpa using ENNReal.ofReal_eq_one.mp h')
    rwa [Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg 0).1, neg_eq_zero] at hh
  have hlim := Kyprianou.Ch10.Grey.cumulant_continuous_at_zero_parameter Y T u hu hlap t
  have hsmall : ∀ᶠ θ : Time in nhdsWithin 0 (Ioi 0), u (t : ℝ) θ < b/2 :=
    (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rw [hu0]; positivity))
  have hθsmall : ∀ᶠ θ : Time in nhdsWithin 0 (Ioi 0), (θ : ℝ) < b/2 :=
    nhdsWithin_le_nhds (NNReal.continuous_coe.continuousAt.eventually
      (gt_mem_nhds (by simpa using (half_pos hb))))
  obtain ⟨θ,hθp,hθu,hθb⟩ :=
    (eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)).and (hsmall.and hθsmall) |>.exists
  have hθ : 0 < (θ : ℝ) := by exact_mod_cast hθp
  have hlow : 0 < (θ : ℝ)/2 := half_pos hθ
  have hstrip (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      u r θ ∈ Icc ((θ : ℝ)/2) b := by
    constructor
    · apply le_of_lt
      exact barrier T u hu θ le_rfl hr.1 hlow (by linarith) (le_of_lt (by linarith : (θ : ℝ) < ε))
        hneg (by rw [hu.1])
    · by_contra hnb
      have H := barrier T u hu θ hr.1 hr.2 (half_pos hb)
        (by linarith : b/2 < b) hbε hneg (le_of_lt (lt_of_not_ge hnb))
      exact (not_lt_of_ge H.le) hθu
  have hψ' := hψ.mono (Icc_subset_Icc hlow.le hbε)
  have hneg' (v : ℝ) (hv : v ∈ Icc ((θ : ℝ)/2) b) :=
    hneg v ⟨hlow.trans_le hv.1,hv.2.trans hbε⟩
  have hsep := Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip T u hu θ
    (by linarith : (θ : ℝ)/2 ≤ b) le_rfl t.coe_nonneg hψ' (fun v hv => (hneg' v hv).ne) hstrip
  rw [hu.1,sub_zero] at hsep
  have hmono : MonotoneOn (fun r => u r θ) (Icc (0 : ℝ) (t : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => -Mechanism.psi T (Real.toNNReal (u r θ))) (convex_Icc 0 (t : ℝ))
    · intro r hr
      exact ((hu.2 r hr.1 θ).2.continuousWithinAt).mono fun _ hz => hz.1
    · rw [interior_Icc]
      intro r hr
      exact (hu.2 r hr.1.le θ).2.mono fun _ hz => hz.1.le
    · rw [interior_Icc]
      intro r hr
      exact neg_nonneg.mpr (hneg' _ (hstrip r (Ioo_subset_Icc_self hr))).le
  have horder : (θ : ℝ) ≤ u (t : ℝ) θ := by
    have h := hmono ⟨le_rfl,t.coe_nonneg⟩ ⟨t.coe_nonneg,le_rfl⟩ t.coe_nonneg
    simpa only [hu.1] using h
  let f := fun v : ℝ => (-Mechanism.psi T (Real.toNNReal v))⁻¹
  let A := Ioc (θ : ℝ) (u (t : ℝ) θ)
  have hA : A ⊆ Icc ((θ : ℝ)/2) b := by
    intro v hv
    exact ⟨(by linarith : (θ : ℝ)/2 ≤ (θ : ℝ)).trans hv.1.le,
      hv.2.trans (hstrip _ ⟨t.coe_nonneg,le_rfl⟩).2⟩
  have hcont : ContinuousOn f (Icc ((θ : ℝ)/2) b) :=
    hψ'.neg.inv₀ fun v hv => neg_ne_zero.mpr (hneg' v hv).ne
  have hint : IntegrableOn f A := (hcont.integrableOn_compact isCompact_Icc).mono_set hA
  have hn : 0 ≤ᵐ[volume.restrict A] f := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet A)] with v hv
    exact inv_nonneg.mpr (neg_nonneg.mpr (hneg' v (hA hv)).le)
  have hAeq : (∫⁻ v in A, g v) = ENNReal.ofReal (t : ℝ) := by
    calc
      (∫⁻ v in A, g v) = ∫⁻ v in A, ENNReal.ofReal (f v) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro v hv
        have hnegv := hneg' v (hA hv)
        simp [g,f,reciprocalAbsMechanism, hnegv.ne,abs_of_neg hnegv,one_div]
      _ = ENNReal.ofReal (∫ v in A, f v) :=
        (ofReal_integral_eq_lintegral_ofReal hint hn).symm
      _ = ENNReal.ofReal (t : ℝ) := by
        rw [← intervalIntegral.integral_of_le horder]
        exact congrArg ENNReal.ofReal hsep
  have hle : ENNReal.ofReal (t : ℝ) ≤ L := by
    rw [← hAeq]
    exact lintegral_mono_set fun v (hv : v ∈ A) => ⟨hθ.trans hv.1,(hA hv).2⟩
  have hh := ENNReal.toReal_mono hL hle
  rw [ENNReal.toReal_ofReal t.coe_nonneg,ht] at hh
  linarith
