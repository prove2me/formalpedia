-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflected_upward_level_passage_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:36:08.307473+00:00
-- url     : https://prove2.me/submissions/95755aad-2b47-4f81-a16b-085b9330bfd1

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_1d.hex_d4.Thm_Kyprianou_Ch03_upwardFirstPassageLaplaceTransform
import Theorems.hex_2b.hex_88.Thm_Kyprianou_Ch10_Bridges_rational_path_passage_measurable
import Theorems.hex_e1.hex_81.Thm_Kyprianou_Ch10_Grey_positive_root_equals_right_inverse

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (T : Mechanism.Parameters) (hk : T.killing = 0) (hg : MechanismGrows T)
    (hψ : ∀ θ : Time, L.ψ (θ : ℝ) = Mechanism.psi T θ)
    (q z : Time) (hq : 0 < q) :
    (∫⁻ w, expNegMass q (show Mass from Kyprianou.Ch03.firstHittingTime L.X (Ioi (z : ℝ)) w) ∂P) =
      expNegMass (Progeny.rightInverse (Mechanism.psi T) q).toNNReal (z : Mass) := by
  have hnd : ¬ (∀ᵐ w ∂P, Antitone (fun t => L.X t w)) := by
    intro h
    obtain ⟨b,hb⟩ := eventually_atTop.mp (hg.eventually_gt_atTop 0)
    let θ : Time := max b 1
    have hp := hb θ (le_max_left _ _)
    have hl := (L.laplace 1 (θ : ℝ) θ.coe_nonneg).2
    change (∫ w, Real.exp ((θ : ℝ) * L.X 1 w) ∂P) = Real.exp ((1 : ℝ) * L.ψ (θ : ℝ)) at hl
    rw [hψ θ,one_mul] at hl
    have ht : (∫ w, Real.exp ((θ : ℝ) * L.X 1 w) ∂P) ≤ (∫ _ : Ω, (1 : ℝ) ∂P) := by
      apply integral_mono_ae (L.laplace 1 (θ : ℝ) θ.coe_nonneg).1 (integrable_const 1)
      filter_upwards [h] with w hw
      have hmono := hw (zero_le : (0 : Time) ≤ 1)
      change L.X 1 w ≤ L.X 0 w at hmono
      rw [L.X_zero] at hmono
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos θ.coe_nonneg hmono)
    rw [hl] at ht
    exact ((Real.exp_lt_exp.mpr hp).not_ge) (by simpa using ht)
  let H := Kyprianou.Ch03.firstHittingTime L.X (Ioi (z : ℝ))
  let τ : Ω → Mass := fun w => H w
  let f : Ω → Time := fun w => (τ w).toNNReal
  have hFin (w : Ω) (hw : H w ≠ ⊤) : H w = (f w : WithTop Time) :=
    (ENNReal.coe_toNNReal hw).symm
  obtain ⟨φ,hφ,hφq,_,h⟩ := Kyprianou.Ch03.upwardFirstPassageLaplaceTransform P F L hnd
    (q : ℝ) q.coe_nonneg
  let r : Time := Real.toNNReal φ
  have hr : (r : ℝ) = φ := Real.coe_toNNReal _ hφ
  have hrq : Mechanism.psi T r = (q : ℝ) := by rwa [← hψ r,hr]
  have hInv := Kyprianou.Ch10.Grey.positive_root_equals_right_inverse T hk q r hq hrq
  let g : Ω → ℝ := fun w => if τ w = ⊤ then 0 else Real.exp (-((q : ℝ) * (τ w).toReal))
  have hPath : Measurable (fun w u => L.X u w) :=
    measurable_pi_lambda _ (fun u => (L.adapted u).mono (F.le u) le_rfl)
  obtain ⟨hRm,hRe⟩ := Kyprianou.Ch10.Bridges.rational_path_passage_measurable
  have hτ : Measurable τ := by
    have hm := hRm.comp (measurable_const.prodMk hPath : Measurable fun w : Ω => ((z : ℝ), fun u => L.X u w))
    convert hm using 1
    funext w
    exact (hRe (z : ℝ) (fun u => L.X u w) (by rw [L.X_zero]; exact z.coe_nonneg)
      (L.rightCont w)).symm
  have hgM : Measurable g := Measurable.ite (hτ (measurableSet_singleton ⊤))
    measurable_const (by fun_prop)
  have hgB (w : Ω) : ‖g w‖ ≤ 1 := by
    dsimp [g]
    split
    · simp
    · rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hgI : Integrable g P := (integrable_const (1 : ℝ)).mono' hgM.aestronglyMeasurable
    (Eventually.of_forall hgB)
  have hgN : 0 ≤ᵐ[P] g := Eventually.of_forall fun w => by dsimp [g]; split <;> positivity
  have hGi : (∫ w, g w ∂P) = Real.exp (-φ * (z : ℝ)) := by
    rw [← h (z : ℝ) z.coe_nonneg f (fun w hw => hFin w (by simpa using hw))]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      change (if τ w = ⊤ then 0 else Real.exp (-((q : ℝ) * (τ w).toReal))) =
        (if (show Mass from H w) = ⊤ then 0 else
          Real.exp (-(q : ℝ) * ((show Mass from H w).toNNReal : ℝ)))
      rw [show (show Mass from H w) = τ w from rfl]
      simp only [ENNReal.toReal,neg_mul]
  rw [hInv,ENNReal.toNNReal_coe,expNegMass,if_neg ENNReal.coe_ne_top,ENNReal.coe_toReal,hr]
  change (∫⁻ w, expNegMass q (τ w) ∂P) = _
  have hgF (w : Ω) : expNegMass q (τ w) = ENNReal.ofReal (g w) := by
    by_cases hh : τ w = ⊤ <;> simp [expNegMass,g,hh]
  simp_rw [hgF]
  rw [← ofReal_integral_eq_lintegral_ofReal hgI hgN,hGi,neg_mul]
