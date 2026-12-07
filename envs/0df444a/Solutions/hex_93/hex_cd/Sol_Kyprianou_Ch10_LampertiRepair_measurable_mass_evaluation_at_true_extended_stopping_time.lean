-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.measurable_mass_evaluation_at_true_extended_stopping_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:55:57.036237+00:00
-- url     : https://prove2.me/submissions/f4105b9a-2121-4e83-9c9f-e4b9a0c6effd

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (Y : Time → Ω → Mass)
    (hAd : ∀ t, Measurable[F.rightCont t] (Y t))
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F.rightCont θ) :
    ∃ V : Ω → Mass, Measurable[hθ.measurableSpace] V ∧
      ∀ᵐ w ∂P, V w = if θ w = ⊤ then 0 else Y (θ w).toNNReal w := by
  let G := F.rightCont
  let J (s : Time) (n : ℕ) : ℕ := Nat.ceil ((s : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let r (n : ℕ) (s : Time) := d n (J s n)
  have hθG : ∀ t : Time, MeasurableSet[G t] {w | θ w ≤ (t : Mass)} := fun t => hθ t
  have hθm : Measurable[⨆ t, G t] θ := by
    letI : MeasurableSpace Ω := ⨆ t, G t
    apply measurable_of_Iic
    intro u
    by_cases h : u = ⊤
    · simp [h]
    · have he := ENNReal.coe_toNNReal h
      rw [← he]
      exact le_iSup G u.toNNReal _ (hθG u.toNNReal)
  let V (w : Ω) : Mass :=
    if θ w = ⊤ then 0 else limsup (fun n => Y (r n (θ w).toNNReal) w) atTop
  have hm (n : ℕ) : Measurable[⨆ t, G t] (fun w : Ω => Y (r n (θ w).toNNReal) w) := by
    letI : MeasurableSpace Ω := ⨆ t, G t
    have hc : Measurable (fun w => J (θ w).toNNReal n) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp hθm.ennreal_toNNReal).mul_const _)
    have hD : Measurable (fun z : ℕ × Ω => Y (d n z.1) z.2) :=
      measurable_from_prod_countable_right (fun k => (hAd (d n k)).mono (le_iSup G _) le_rfl)
    exact hD.comp (hc.prodMk measurable_id)
  have hV : Measurable[⨆ t, G t] V := by
    letI : MeasurableSpace Ω := ⨆ t, G t
    exact measurable_const.piecewise (hθm (measurableSet_singleton ⊤)) (Measurable.limsup hm)
  let σ (b : Time) (w : Ω) : Time := (min (b : Mass) (θ w)).toNNReal
  have hFin (b : Time) (w : Ω) : min (b : Mass) (θ w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  have hCap (b : Time) (w : Ω) : σ b w ≤ b := by
    exact ENNReal.coe_le_coe.mp (by rw [ENNReal.coe_toNNReal (hFin b w)]; exact min_le_left _ _)
  have hσ (b : Time) : Measurable[G b] (σ b) := by
    letI : MeasurableSpace Ω := G b
    apply measurable_of_Iic
    intro t
    by_cases h : b ≤ t
    · have hU : σ b ⁻¹' Iic t = univ := eq_univ_of_forall (fun w => (hCap b w).trans h)
      rw [hU]
      exact MeasurableSet.univ
    · have H : σ b ⁻¹' Iic t = {w | θ w ≤ (t : Mass)} := by
        ext w
        change σ b w ≤ t ↔ _
        rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal (hFin b w),min_le_iff]
        simp only [ENNReal.coe_le_coe, h, false_or,mem_setOf_eq]
      rw [H]
      exact G.mono (le_of_not_ge h) _ (hθG t)
  let Vb (b : Time) (w : Ω) := limsup (fun n => Y (min (r n (σ b w)) b) w) atTop
  have hVb (b : Time) : Measurable[G b] (Vb b) := by
    letI : MeasurableSpace Ω := G b
    refine Measurable.limsup (f := fun n w => Y (min (r n (σ b w)) b) w) fun n => ?_
    have hc : Measurable (fun w => J (σ b w) n) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp (hσ b)).mul_const _)
    have hD : Measurable (fun z : ℕ × Ω => Y (min (d n z.1) b) z.2) :=
      measurable_from_prod_countable_right (fun k =>
        (hAd (min (d n k) b)).mono (G.mono (min_le_right _ _)) le_rfl)
    have hp : Measurable (fun w : Ω => (J (σ b w) n,w)) := hc.prodMk measurable_id
    have H := hD.comp hp
    change Measurable[G b] (fun w : Ω => Y (min (d n (J (σ b w) n)) b) w) at H
    simpa only [r] using H
  have hvAgree (t b : Time) (htb : t < b) (w : Ω) (h : θ w ≤ (t : Mass)) : V w = Vb b w := by
    have hnt : θ w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hcoe := ENNReal.coe_toNNReal hnt
    have hlt : (θ w).toNNReal < b := ENNReal.coe_lt_coe.mp (hcoe ▸ h.trans_lt (ENNReal.coe_lt_coe.mpr htb))
    have hb : θ w ≤ (b : Mass) := h.trans (ENNReal.coe_le_coe.mpr htb.le)
    have hsb : σ b w = (θ w).toNNReal := by simp [σ,min_eq_right hb]
    have hc : ∀ᶠ n in atTop, r n (θ w).toNNReal < b :=
      (AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto (θ w).toNNReal) (Iio_mem_nhds hlt)
    simp only [V,Vb,hnt,if_false,hsb]
    apply limsup_congr
    filter_upwards [hc] with n hn
    rw [min_eq_left hn.le]
  refine ⟨V,?_,?_⟩
  · intro B hB
    refine ⟨hV hB,?_⟩
    intro t
    change MeasurableSet[G t] _
    have ht : G t = ⨅ b > t, G b := by
      have he : G.rightCont = G := Filtration.rightCont_self F
      rw [← congrArg (fun K : Filtration Time m => K t) he]
      exact G.rightCont_eq t
    rw [ht, MeasurableSpace.measurableSet_iInf]
    intro b
    rw [MeasurableSpace.measurableSet_iInf]
    intro htb
    have e : V ⁻¹' B ∩ {w | θ w ≤ (t : Mass)} =
        Vb b ⁻¹' B ∩ {w | θ w ≤ (t : Mass)} := by
      ext w
      simp only [mem_inter_iff,mem_preimage,mem_setOf_eq]
      exact and_congr_left (fun h => by rw [hvAgree t b htb w h])
    change MeasurableSet[G b] (V ⁻¹' B ∩ {w | θ w ≤ (t : Mass)})
    exact e ▸ (hVb b hB).inter (G.mono htb.le _ (hθG t))
  · filter_upwards [hRC] with w hw
    by_cases h : θ w = ⊤
    · simp [V,h]
    · simp only [V,h,if_false]
      have hd : Tendsto (fun n => r n (θ w).toNNReal) atTop (𝓝[≥] (θ w).toNNReal) := by
        exact tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto _,
          Eventually.of_forall (AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal _)⟩
      exact ((hw _).tendsto.comp hd).limsup_eq
