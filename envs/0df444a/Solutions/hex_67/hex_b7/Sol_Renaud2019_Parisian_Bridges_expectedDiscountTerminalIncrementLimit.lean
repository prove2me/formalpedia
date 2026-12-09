-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedDiscountTerminalIncrementLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:46:49.690929+00:00
-- url     : https://prove2.me/submissions/2086a549-4ab5-498b-bd5c-754f314c1da0

import Theorems.hex_4b.hex_77.Thm_Renaud2019_Parisian_Bridges_discountTerminalIncrementLimit
import Theorems.hex_e7.hex_1a.Thm_Renaud2019_Parisian_Bridges_expectedSlidingLimitFromPathDCT
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D B b : ℝ → Ω → ℝ) (x T : ℝ) (K : ℝ≥0)
    (hmX : Measurable (Function.uncurry X)) (hmD : Measurable (Function.uncurry D))
    (hmB : Measurable (Function.uncurry B)) (hmb : Measurable (Function.uncurry b))
    (hX : ∀ ω s, 0 < s → ContinuousWithinAt (fun t => X t ω) (Ici s) s)
    (hD : ∀ ω, Monotone (fun s => D s ω))
    (hB : ∀ ω, LipschitzOnWith K (fun s => B s ω) (Ici 0))
    (hb : ∀ s ω, ‖b s ω‖ ≤ (K:ℝ))
    (hd : ∀ ω, ∀ᵐ s ∂volume, 0 < s → HasDerivAt (fun t => B t ω) (b s ω) s)
    (f : ℝ → ℝ) (hf : Continuous f) (hfb : ∀ y, ‖f y‖ ≤ 1)
    (S : ℝ → Set Ω) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1}) :
    let U (s : ℝ) (ω : Ω) := x+X s ω-D s ω
    Tendsto (fun n => (∫ s in Ioo (0:ℝ) T, ∫ ω in S s,
      (B (s+h n) ω-B s ω)*f (U (s+h n) ω) ∂P)/(h n))
      atTop (𝓝 (∫ s in Ioo (0:ℝ) T, ∫ ω in S s, b s ω*f (U s ω) ∂P)) := by
  classical
  dsimp only
  let U (s : ℝ) (ω : Ω) := x+X s ω-D s ω
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) T)
  let A : Set (ℝ × Ω) := {z | z.2 ∈ S z.1}
  letI : IsFiniteMeasure V := ⟨by
    change ((volume : Measure ℝ).restrict (Ioo 0 T)) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F (n : ℕ) (s : ℝ) (ω : Ω) := ((B (s+h n) ω-B s ω)/h n)*f (U (s+h n) ω)
  let J (s : ℝ) (ω : Ω) := b s ω*f (U s ω)
  let G (n : ℕ) := A.indicator (Function.uncurry (F n))
  let H := A.indicator (Function.uncurry J)
  have hSm (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hmS
  have hmU : Measurable (Function.uncurry U) := (measurable_const.add hmX).sub hmD
  have hmG (n : ℕ) : Measurable (G n) := by
    have Hs : Measurable (fun z : ℝ × Ω => (z.1+h n,z.2)) :=
      (measurable_fst.add_const _).prodMk measurable_snd
    exact ((((hmB.comp Hs).sub hmB).div_const _).mul
      (hf.measurable.comp (hmU.comp Hs))).indicator hmS
  have hmH : Measurable H := (hmb.mul (hf.measurable.comp hmU)).indicator hmS
  have Bnd (n : ℕ) (s : ℝ) (ω : Ω) (hs : 0 ≤ s) : ‖G n (s,ω)‖ ≤ (K:ℝ) := by
    by_cases hw : ω ∈ S s
    · change ‖A.indicator (Function.uncurry (F n)) (s,ω)‖ ≤ _
      rw [indicator_of_mem (show (s,ω) ∈ A from hw)]
      have HB := (lipschitzOnWith_iff_dist_le_mul.mp (hB ω)) (s+h n)
        (show s+h n ∈ Ici (0:ℝ) from add_nonneg hs (hh n).le) s (show s ∈ Ici (0:ℝ) from hs)
      rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos (hh n)] at HB
      change ‖(B (s+h n) ω-B s ω)/h n*f (U (s+h n) ω)‖ ≤ _
      rw [norm_mul]
      have hqb : ‖(B (s+h n) ω-B s ω)/h n‖ ≤ (K:ℝ) := by
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (hh n)]
        exact (div_le_iff₀ (hh n)).2 (by simpa only [mul_comm] using HB)
      exact (mul_le_mul hqb (hfb _) (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _)
    · simp [G, indicator_of_notMem (show (s,ω) ∉ A from hw)]
  have Hb (s : ℝ) (ω : Ω) : ‖H (s,ω)‖ ≤ (K:ℝ) := by
    by_cases hw : ω ∈ S s
    · change ‖A.indicator (Function.uncurry J) (s,ω)‖ ≤ _
      rw [indicator_of_mem (show (s,ω) ∈ A from hw)]
      change ‖b s ω*f (U s ω)‖ ≤ (K:ℝ)
      rw [norm_mul]
      exact (mul_le_mul (hb s ω) (hfb _) (norm_nonneg _) K.coe_nonneg).trans_eq (mul_one _)
    · simp [H, indicator_of_notMem (show (s,ω) ∉ A from hw)]
  have hV : ∀ᵐ s ∂V, s ∈ Ioo (0:ℝ) T := ae_restrict_mem measurableSet_Ioo
  have hiG (n : ℕ) : Integrable (G n) (V.prod P) := by
    refine (integrable_const (K:ℝ)).mono (hmG n).aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hmG n).norm measurable_const)).2
    filter_upwards [hV] with s hs
    exact Eventually.of_forall (fun ω => (Bnd n s ω hs.1.le).trans (le_abs_self _))
  have hiH : Integrable H (V.prod P) :=
    (integrable_const (K:ℝ)).mono hmH.aestronglyMeasurable
      (Eventually.of_forall (fun z => (Hb z.1 z.2).trans (le_abs_self _)))
  have he (f₀ : ℝ → Ω → ℝ) (s : ℝ) :
      (∫ ω, A.indicator (Function.uncurry f₀) (s,ω) ∂P) = ∫ ω in S s, f₀ s ω ∂P := by
    rw [← integral_indicator (hSm s)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    change A.indicator (Function.uncurry f₀) (s,ω) = (S s).indicator (f₀ s) ω
    by_cases hw : ω ∈ S s
    · rw [indicator_of_mem hw,indicator_of_mem (show (s,ω) ∈ A from hw)]; rfl
    · rw [indicator_of_notMem hw,indicator_of_notMem (show (s,ω) ∉ A from hw)]
  have hEnv (n : ℕ) : ∀ᵐ ω ∂P, ‖∫ s, G n (s,ω) ∂V‖ ≤ (K:ℝ)*(V univ).toReal := by
    apply Eventually.of_forall
    intro ω
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun s => G n (s,ω)) V := by
      refine (integrable_const (K:ℝ)).mono
        ((hmG n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [hV] with s hs
      exact (Bnd n s ω hs.1.le).trans (le_abs_self _)
    have H' := integral_mono_ae hi.norm (integrable_const (K:ℝ))
      (show ∀ᵐ s ∂V, ‖G n (s,ω)‖ ≤ ↑K by
        filter_upwards [hV] with s hs; exact Bnd n s ω hs.1.le)
    simpa [Measure.real_def,mul_comm] using H'
  have hPath : ∀ᵐ ω ∂P, Tendsto (fun n => ∫ s, G n (s,ω) ∂V) atTop
      (𝓝 (∫ s, H (s,ω) ∂V)) := by
    apply Eventually.of_forall
    intro ω
    have hω : Measurable (fun z : ℝ => (z,ω)) := measurable_id.prodMk measurable_const
    have hSω : MeasurableSet {s : ℝ | ω ∈ S s} := hω hmS
    have hF (n : ℕ) : (fun s => G n (s,ω)) = ({s : ℝ | ω ∈ S s}).indicator (fun s => F n s ω) := by
      funext s
      change A.indicator (Function.uncurry (F n)) (s,ω) =
        ({t : ℝ | ω ∈ S t}).indicator (fun t => F n t ω) s
      by_cases hw : ω ∈ S s
      · rw [indicator_of_mem (show (s,ω) ∈ A from hw), indicator_of_mem (show s ∈ {t : ℝ | ω ∈ S t} from hw)]; rfl
      · rw [indicator_of_notMem (show (s,ω) ∉ A from hw), indicator_of_notMem (show s ∉ {t : ℝ | ω ∈ S t} from hw)]
    have hH : (fun s => H (s,ω)) = ({s : ℝ | ω ∈ S s}).indicator (fun s => J s ω) := by
      funext s
      change A.indicator (Function.uncurry J) (s,ω) =
        ({t : ℝ | ω ∈ S t}).indicator (fun t => J t ω) s
      by_cases hw : ω ∈ S s
      · rw [indicator_of_mem (show (s,ω) ∈ A from hw), indicator_of_mem (show s ∈ {t : ℝ | ω ∈ S t} from hw)]; rfl
      · rw [indicator_of_notMem (show (s,ω) ∉ A from hw), indicator_of_notMem (show s ∉ {t : ℝ | ω ∈ S t} from hw)]
    simp_rw [hF,hH]
    exact Renaud2019.Parisian.Bridges.discountTerminalIncrementLimit h hh hlim
      (fun s => X s ω) (fun s => D s ω) (fun s => B s ω) (fun s => b s ω) f
      (hmX.comp hω) (hD ω) (hX ω) K (hmB.comp hω) (hB ω) (hd ω) x T 1 zero_le_one hf hfb _ hSω
  have hDCT := Renaud2019.Parisian.Bridges.expectedSlidingLimitFromPathDCT P V G hmG hiG
    (fun ω => ∫ s, H (s,ω) ∂V) (fun _ => (K:ℝ)*(V univ).toReal) (integrable_const _) hEnv hPath
  have hJ (n : ℕ) (s : ℝ) :
      (∫ ω, G n (s,ω) ∂P) = (∫ ω in S s,(B (s+h n) ω-B s ω)*f (U (s+h n) ω) ∂P)/(h n) := by
    change (∫ ω, A.indicator (Function.uncurry (F n)) (s,ω) ∂P) = _
    rw [he,← integral_div]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    change ((B (s+h n) ω-B s ω)/h n)*f (U (s+h n) ω) =
      ((B (s+h n) ω-B s ω)*f (U (s+h n) ω))/(h n)
    ring
  have heH (s : ℝ) : (∫ ω,H (s,ω) ∂P) = ∫ ω in S s,J s ω ∂P := he J s
  rw [(integral_prod_symm H hiH).symm.trans (integral_prod H hiH)] at hDCT
  simp_rw [hJ,heH,integral_div] at hDCT
  exact hDCT
