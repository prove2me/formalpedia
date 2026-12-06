-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianStoppedKernelFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:51:04.174221+00:00
-- url     : https://prove2.me/submissions/18220da1-ad45-4370-b60a-7deaad51e628

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_e4.hex_f4.Thm_Kyprianou_Ch09_B1_sourceRussianPathKernelRestartV1
import Theorems.hex_b5.hex_df.Thm_Kyprianou_Ch09_B1_sourceRussianTailOccupationV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- The original Russian tail-payoff kernel along a valid path factors
at a restart time into the exponentiated position and the fresh path
kernel started at the genuine current drawdown. -/
private theorem privateRussianPayoffRestart
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (z : ℝ)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
      let u := Real.toNNReal t
      let M := max a (sSup (f '' Icc 0 u))
      H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (f : ℝ≥0 → ℝ) (hf0 : f 0 = 0)
    (hfr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hfB : ∀ t, BddAbove (f '' Icc 0 t))
    (x : ℝ) (s u : ℝ≥0) :
    let Y := max x (sSup (f '' Icc 0 s)) - f s
    let g := fun t => f (s+t) - f s
    H ((x,f),((s+u : ℝ≥0) : ℝ)) =
      ENNReal.ofReal (Real.exp (f s)) * H ((Y,g),(u : ℝ)) := by
  intro Y g
  have hg0 : g 0 = 0 := by simp [g]
  have hgr (t : ℝ≥0) : ContinuousWithinAt g (Ici t) t := by
    have hc : Continuous (fun v : ℝ≥0 => s+v) := continuous_const.add continuous_id
    have hmaps : MapsTo (fun v : ℝ≥0 => s+v) (Ici t) (Ici (s+t)) :=
      fun _ hv => Set.mem_Ici.mpr (add_le_add_right (Set.mem_Ici.mp hv) s)
    exact ((hfr (s+t)).comp (hc.continuousWithinAt (s := Ici t) (x := t)) hmaps).sub_const _
  have hgB (t : ℝ≥0) : BddAbove (g '' Icc 0 t) := by
    obtain ⟨B,hB⟩ := hfB (s+t)
    refine ⟨B - f s,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    change f (s+v)-f s ≤ B-f s
    exact sub_le_sub_right (hB ⟨s+v,⟨bot_le,add_le_add_right hv.2 s⟩,rfl⟩) _
  have hSet (t : ℝ≥0) :
      {v : ℝ≥0 | (v : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
    ext v
    exact ⟨fun h => ⟨bot_le, WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  let L := max x (sSup (f '' Icc 0 (s+u)))
  let M := max Y (sSup (g '' Icc 0 u))
  have hRest : L = f s + M := by
    have h := sourceRussianPathKernelRestartV1 f x s u hfB
    simpa only [L,M,Y,g,pathSupAt,hSet] using h
  have hF := hH f hf0 hfr hfB x ((s+u : ℝ≥0) : ℝ)
  have hG := hH g hg0 hgr hgB Y (u : ℝ)
  simp only [Real.toNNReal_coe] at hF hG
  change H ((x,f),((s+u : ℝ≥0) : ℝ)) =
    (if z < L - f (s+u) then ENNReal.ofReal (Real.exp L) else 0) at hF
  change H ((Y,g),(u : ℝ)) =
    (if z < M - g u then ENNReal.ofReal (Real.exp M) else 0) at hG
  rw [hF,hG]
  have he : L - f (s+u) = M - g u := by rw [hRest]; dsimp [g]; ring
  by_cases hz : z < L - f (s+u)
  · have hz' : z < M-g u := he ▸ hz
    rw [if_pos hz, if_pos hz', hRest, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · have hz' : ¬ z < M-g u := fun h => hz (he.symm ▸ h)
    simp only [if_neg hz, if_neg hz', mul_zero]

/-- The source Russian payoff after a given finite stop factors into its
current payoff and the fresh original-measure value of the drawdown.
The product law is for the stopped state paired with the actual next path. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (hτ : ∀ᵐ w ∂P, τ w ≠ ⊤)
    (q x z : ℝ) (W : ℝ → ℝ) (hq : 0 < q) (hZ : Continuous (scaleZ q W))
    (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0) :
    let ρ := P.map (fun w t => X t w)
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w, max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w))
    let V := fun w u => X (T w + u) w - X (T w) w
    let K := fun w t => H ((x,fun u => X u w),t)
    let C := fun w => russianGain X q x τ w * scaleZ q W
      (z - (max x (pathSupAt X (τ w) w) - X (T w) w))
    Measurable U → Measurable V →
    P.map (fun w => (U w, V w)) = (P.map U).prod ρ →
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂ρ) =
      ENNReal.ofReal (Real.exp a * scaleZ q W (z-a))) →
    AEMeasurable C P ∧
      (∫⁻ w, ∫⁻ t in Ioi (T w : ℝ), K w t ∂expMeasure q ∂P) =
        ∫⁻ w, ENNReal.ofReal (C w) ∂P := by
  intro ρ T U V K C hUm hVm hLaw hFresh
  haveI : IsProbabilityMeasure ρ :=
    Measure.isProbabilityMeasure_map (measurable_pi_lambda _ hX).aemeasurable
  let A := ℝ≥0 × ℝ × ℝ
  let Y : A → ℝ := fun a => a.2.2-a.2.1
  have hYm : Measurable Y := measurable_snd.snd.sub measurable_snd.fst
  let B : A → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp a.2.1)
  have hBm : Measurable B := (Real.continuous_exp.measurable.comp measurable_snd.fst).ennreal_ofReal
  let H' : (A × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞ := fun p => H ((Y p.1.1,p.1.2),p.2)
  have hH'm : Measurable H' := hHm.comp
    (((hYm.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  let v : A → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (Y a) * scaleZ q W (z - Y a))
  have hSet (r : ℝ≥0) :
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = Icc 0 r := by
    ext s
    exact ⟨fun h => ⟨bot_le, WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  have hY (w : Ω) (hw : ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) : 0 ≤ Y (U w) := by
    change 0 ≤ max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w) - X (T w) w
    rw [pathSupAt,hSet]
    exact sub_nonneg.mpr ((le_csSup (hw _) ⟨_,⟨bot_le,le_rfl⟩,rfl⟩).trans (le_max_right _ _))
  have hRestart : ∀ᵐ w ∂P, ∀ t > (T w : ℝ),
      K w t = B (U w) * H' ((U w,V w),t - (T w : ℝ)) := by
    filter_upwards [hGood] with w hw t ht
    let u : ℝ≥0 := (t - (T w : ℝ)).toNNReal
    have hu : (u : ℝ) = t - (T w : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)
    have ht' : ((T w + u : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_add,hu]; ring
    have he := privateRussianPayoffRestart H z hH (fun s => X s w) hw.1 hw.2.1 hw.2.2 x (T w) u
    simpa only [K, B, H', Y, U, V, pathSupAt, hSet, ht', hu] using he
  have hFresh' : ∀ᵐ w ∂P,
      (∫⁻ f, ∫⁻ t, H' ((U w,f),t) ∂expMeasure q ∂ρ) = v (U w) :=
    hGood.mono (fun w hw => hFresh (Y (U w)) (hY w hw.2.2))
  have hInt := sourceRussianTailOccupationV1 P ρ U V hUm.aemeasurable hVm.aemeasurable hLaw
    q hq Prod.fst measurable_fst B hBm H' hH'm K v hRestart hFresh'
  let C' : A → ℝ := fun a => Real.exp (-q * (a.1 : ℝ) + a.2.2) * scaleZ q W (z - Y a)
  have hC'm : Measurable C' := (Real.continuous_exp.measurable.comp
    ((measurable_fst.coe_nnreal_real.const_mul _).add measurable_snd.snd)).mul
    (hZ.measurable.comp (measurable_const.sub hYm))
  have hC : C' ∘ U =ᵐ[P] C := by
    filter_upwards [hτ] with w hw
    have he : τ w = (T w : WithTop ℝ≥0) := by
      change τ w = (↑((τ w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift τ w to ℝ≥0 using hw with n
      rfl
    change C' (U w) = C w
    unfold C russianGain
    rw [he]
  refine ⟨(hC'm.comp hUm).aemeasurable.congr hC,?_⟩
  rw [hInt]
  apply lintegral_congr_ae
  filter_upwards [hC] with w hw
  rw [← hw]
  dsimp [Function.comp, C', B, v]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
  congr 1
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp [Y]
  ring
