-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actualPureJumpExponentDoubling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:36:42.380488+00:00
-- url     : https://prove2.me/submissions/de8ab10e-381d-49be-9bfc-2b8e63a3a1c4

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_30.hex_de.Thm_AvramDividend_Classical_levy_large_negative_jump_unit_integrable
import Theorems.hex_3f.hex_c0.Thm_AvramDividend_Classical_psi_normalised_unbounded_small_jumps
import Theorems.hex_65.hex_2a.Thm_Noba2018_Periodic_Bridges_compensatedExpDoubling
import Theorems.hex_1c.hex_aa.Thm_Noba2018_Periodic_Bridges_exponentDoublingOfComponents
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0)
    (hInf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂L.ν) = ⊤)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ θ : ℝ in atTop, L.ψ (2*θ)-q ≤ 8*(L.ψ θ-q) := by
  let S := Ioo (-1 : ℝ) 0
  let B0 := Iic (-1 : ℝ)
  let f (t z : ℝ) := Real.exp (t*z)-1-t*z*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) z
  let j (t z : ℝ) := Real.exp (t*z)-1-t*z
  let b (t z : ℝ) := Real.exp (t*z)-1
  let J (t : ℝ) := ∫ z in S, j t z ∂L.ν
  let B (t : ℝ) := ∫ z in B0, b t z ∂L.ν
  have hS : S ⊆ Iio 0 := Ioo_subset_Iio_self
  have hB0 : B0 ⊆ Iio 0 := fun z hz => lt_of_le_of_lt (show z ≤ (-1 : ℝ) from hz) (by norm_num)
  have hU : S ∪ B0 = Iio 0 := by
    ext z
    constructor
    · exact fun hz => hz.elim (fun h => hS h) (fun h => hB0 h)
    · intro hz
      rcases le_or_gt z (-1) with h|h
      · exact Or.inr h
      · exact Or.inl ⟨h,hz⟩
  have hd : Disjoint S B0 := Set.disjoint_left.mpr fun _ h h' => h.1.not_ge h'
  have hj (t : ℝ) : EqOn (f t) (j t) S := by
    intro z hz
    dsimp [f,j]
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
    rw [Set.indicator_of_mem hz']
    ring
  have hb (t : ℝ) : EqOn (f t) (b t) B0 := by
    intro z hz
    dsimp [f,b]
    rw [Set.indicator_of_notMem (fun h => h.1.not_ge hz)]
    ring
  have hi (t : ℝ) (ht : 0 < t) : IntegrableOn (f t) (Iio 0) L.ν :=
    exp_compensated_jump_integrable_levy L t ht.le
  have hJ (t : ℝ) (ht : 0 < t) : IntegrableOn (j t) S L.ν :=
    ((hi t ht).mono_set hS).congr_fun (hj t) measurableSet_Ioo
  have hB (t : ℝ) (ht : 0 < t) : IntegrableOn (b t) B0 L.ν :=
    ((hi t ht).mono_set hB0).congr_fun (hb t) measurableSet_Iic
  have hψ (t : ℝ) (ht : 0 < t) : L.ψ t = L.c*t+J t+B t := by
    unfold SpectrallyNegativeLevy.ψ laplaceExponent
    rw [hσ]
    change L.c*t+0^2*t^2/2+(∫ z in Iio (0:ℝ), f t z ∂L.ν) = _
    rw [← hU,setIntegral_union hd measurableSet_Iic ((hi t ht).mono_set hS)
      ((hi t ht).mono_set hB0),setIntegral_congr_fun measurableSet_Ioo (hj t),
      setIntegral_congr_fun measurableSet_Iic (hb t)]
    dsimp [J,B]
    ring
  have hJ2 (t : ℝ) (ht : 0 < t) : J (2*t) ≤ 4*J t := by
    have H := setIntegral_mono_on (hJ (2*t) (by linarith)) ((hJ t ht).const_mul 4)
      measurableSet_Ioo (fun z hz => by
        have h := Noba2018.Periodic.Bridges.compensatedExpDoubling (-(t*z))
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hz.2.le))
        have e1 : -(-(t*z)) = t*z := neg_neg _
        have e2 : -(2*-(t*z)) = (2*t)*z := by ring
        rw [e1,e2] at h
        dsimp [j]
        linarith)
    rw [integral_const_mul] at H
    exact H
  have hbNeg (t : ℝ) (ht : 0 < t) : B t ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Iic
    intro z hz
    exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (hB0 hz).le))
  have hbBound : ∃ K : ℝ, ∀ t > 0, -K ≤ B t := by
    refine ⟨∫ z in B0, (1 : ℝ) ∂L.ν,?_⟩
    intro t ht
    have H := setIntegral_mono_on (levy_large_negative_jump_unit_integrable L).neg (hB t ht)
      measurableSet_Iic (fun z _ => by dsimp [b]; linarith [Real.exp_nonneg (t*z)])
    change (∫ z in B0, -((fun _ : ℝ => (1:ℝ)) z) ∂L.ν) ≤ B t at H
    simpa only [integral_neg] using H
  have hGrow : Tendsto (fun θ : ℝ => L.ψ θ/θ) atTop atTop := by
    refine tendsto_atTop.2 fun C => ?_
    obtain ⟨β,_,hβ⟩ := psi_normalised_unbounded_small_jumps L hσ hInf C
    exact (eventually_ge_atTop β).mono fun _ h => (hβ _ h).le
  exact Noba2018.Periodic.Bridges.exponentDoublingOfComponents L.ψ J B L.c q hq hψ hJ2
    (fun t ht => ⟨hbNeg t ht,hbNeg (2*t) (by linarith)⟩) hbBound hGrow
