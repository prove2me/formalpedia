-- Prove2me | solution 1 for Mata2024.Bridges.reservePayoffModulus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:43:55.785534+00:00
-- url     : https://prove2.me/submissions/221c7d5d-1e82-418b-b97b-911c423420e2

import Theorems.hex_d9.hex_92.Thm_Mata2024_Bridges_discountedModulus
import Theorems.hex_54.hex_c2.Thm_Mata2024_Bridges_reserveExpectedIncrement
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_97.hex_49.Thm_Mata2024_Bridges_levySmallTimeL1FromUnitMoment
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hW : ∀ u ≥ 0, ∀ v ≥ 0, |w u-w v| ≤ K*|u-v|) :
    let E (t : ℝ) := Real.exp (-q*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)
    ∃ C : ℝ → ℝ, MonotoneOn C (Icc 0 (T:ℝ)) ∧
      ∀ η > 0, ∃ d > 0, ∀ s ∈ Icc 0 (T:ℝ), ∀ t ∈ Icc 0 (T:ℝ),
        s ≤ t → t-s ≤ d → |E t-E s| ≤ η+(C t-C s) := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let U := reserve M x π
  let F₁ (t : ℝ) := ∫ ω, w (U t.toNNReal ω) ∂P
  let C (t : ℝ) := K*((∫ ω, π.L t.toNNReal ω ∂P)+(∫ ω, π.R t.toNNReal ω ∂P))
  let V (t : ℝ) := Real.exp (-q*t)
  have HI (u : ℝ≥0) := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment N hM q x hq π hπ u
  have HI' (t : ℝ≥0) : Integrable (fun ω => w (U t ω)) P := by
    have H : Continuous (fun z : ℝ => w (max 0 z)) :=
      hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have hAe : (fun ω => w (max 0 (U t ω))) =ᵐ[P] fun ω => w (U t ω) := by
      exact hπ.2.1.mono fun ω h => by
        change w (max 0 (U t ω)) = w (U t ω)
        rw [max_eq_right (h t)]
    have hM' := (H.measurable.comp_aemeasurable (HI t).2.2.aemeasurable).congr hAe
    refine ((integrable_const |w 0|).add ((HI t).2.2.abs.const_mul K)).mono' hM'.aestronglyMeasurable ?_
    filter_upwards [hπ.2.1] with ω ho
    have h := hW _ (ho t) 0 le_rfl
    have H' := abs_add_le (w (U t ω)-w 0) (w 0)
    rw [sub_add_cancel] at H'
    change ‖w (U t ω)‖ ≤ |w 0|+K*|U t ω|
    rw [Real.norm_eq_abs]
    simp only [sub_zero] at h
    linarith
  have hMon : Monotone C := by
    intro s t hst
    have hs : s.toNNReal ≤ t.toNNReal := Real.toNNReal_mono hst
    have HL : (∫ ω, π.L s.toNNReal ω ∂P) ≤ (∫ ω, π.L t.toNNReal ω ∂P) :=
      integral_mono_ae (HI _).1 (HI _).1 (hπ.1.2.2.mono fun ω h => h.1 hs)
    have HR : (∫ ω, π.R s.toNNReal ω ∂P) ≤ (∫ ω, π.R t.toNNReal ω ∂P) :=
      integral_mono_ae (HI _).2.1 (HI _).2.1 (hπ.1.2.2.mono fun ω h => h.2.1 hs)
    exact mul_le_mul_of_nonneg_left (add_le_add HL HR) hK
  have hInc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      |F₁ t-F₁ s| ≤ K*(∫ ω, |M.X (t-s).toNNReal ω| ∂P)+(C t-C s) := by
    let s' := s.toNNReal
    let t' := t.toNNReal
    have hst' : s' ≤ t' := Real.toNNReal_mono hst
    have hEq : t'-s' = (t-s).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hst']
      simp only [s',t',Real.coe_toNNReal _ hs,Real.coe_toNNReal _ (hs.trans hst),
        Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
    have hu := Mata2024.Bridges.reserveExpectedIncrement N hM q x hq π hπ s' t' hst'
    rw [hEq] at hu
    have hI : Integrable (fun ω => K*|U t' ω-U s' ω|) P :=
      (((HI t').2.2.sub (HI s').2.2).abs.const_mul K)
    have H := norm_integral_le_of_norm_le (f := fun ω => w (U t' ω)-w (U s' ω)) hI
      (hπ.2.1.mono (fun ω h => by simpa only [Real.norm_eq_abs] using hW _ (h t') _ (h s')))
    rw [Real.norm_eq_abs,integral_sub (HI' t') (HI' s'),integral_const_mul] at H
    change |F₁ t-F₁ s| ≤ K*(∫ ω, |U t' ω-U s' ω| ∂P) at H
    refine H.trans ?_
    have hp := mul_le_mul_of_nonneg_left hu hK
    change K*(∫ ω, |U t' ω-U s' ω| ∂P) ≤ _ at hp
    dsimp [C,s',t'] at hp ⊢
    linarith
  let Xm (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
  have hXm : Integrable Xm P := Mata2024.Bridges.finiteExtremaFromUnitMoment P F N hM T
  have hXm0 : 0 ≤ ∫ ω,Xm ω ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    obtain ⟨B,hB,hv⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) ho T
    exact (abs_nonneg (M.X 0 ω)).trans (le_csSup
      (⟨B,by rintro z ⟨t,ht,he⟩; rw [← he]; exact hv t ht.2⟩ : BddAbove ((fun t => |M.X t ω|) '' Icc 0 T))
      ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
  have hXmBound (t : ℝ≥0) (ht : t ≤ T) : (∫ ω, |M.X t ω| ∂P) ≤ ∫ ω,Xm ω ∂P := by
    apply integral_mono_ae (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment N hM t).abs hXm
    filter_upwards [M.levy.cadlag_ae] with ω ho
    obtain ⟨B,hB,hv⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) ho T
    exact le_csSup (⟨B,by rintro z ⟨s,hs,he⟩; rw [← he]; exact hv s hs.2⟩) ⟨t,⟨bot_le,ht⟩,rfl⟩
  let B := |F₁ 0|+K*(∫ ω,Xm ω ∂P)+(C (T:ℝ)-C 0)
  have hB : 0 ≤ B := add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hK hXm0))
    (sub_nonneg.mpr (hMon T.coe_nonneg))
  have hBF (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : |F₁ t| ≤ B := by
    have HT := hInc 0 t le_rfl ht.1
    rw [sub_zero] at HT
    have H := mul_le_mul_of_nonneg_left (hXmBound t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)) hK
    have H1 : |F₁ t| ≤ |F₁ t-F₁ 0|+|F₁ 0| := by
      simpa only [sub_add_cancel] using abs_add_le (F₁ t-F₁ 0) (F₁ 0)
    dsimp [B]
    linarith [hMon ht.2]
  have hmod (η : ℝ) (hη : 0 < η) : ∃ d > 0, ∀ s ∈ Icc 0 (T:ℝ), ∀ t ∈ Icc 0 (T:ℝ),
      s ≤ t → t-s ≤ d → |F₁ t-F₁ s| ≤ η+(C t-C s) := by
    let θ := η/(1+K)
    have hθ : 0 < θ := div_pos hη (by positivity)
    have H := (Mata2024.Bridges.levySmallTimeL1FromUnitMoment N hM).eventually (Iio_mem_nhds hθ)
    obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp H
    refine ⟨d/2,half_pos hd,?_⟩
    intro s hs t ht hst hGap
    have hp : (t-s).toNNReal ∈ Metric.ball (0:ℝ≥0) d := by
      change dist (t-s).toNNReal (0:ℝ≥0) < d
      rw [NNReal.dist_eq,NNReal.coe_zero,sub_zero,Real.coe_toNNReal _ (sub_nonneg.mpr hst),
        abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith
    have hsmall : (∫ ω, |N.X (t-s).toNNReal ω| ∂P) ≤ θ := le_of_lt (hball hp)
    have hMul : K*θ ≤ η := by
      have hh : θ*(1+K) = η := by dsimp [θ]; field_simp
      nlinarith
    exact (hInc s t hs.1 hst).trans
      (add_le_add_left ((mul_le_mul_of_nonneg_left hsmall hK).trans hMul) _)
  have hV : ContinuousOn V (Icc 0 (T:ℝ)) := by
    exact (show Continuous V from by dsimp [V]; fun_prop).continuousOn
  have hVb (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : V t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1)⟩
  exact ⟨C,hMon.monotoneOn _,Mata2024.Bridges.discountedModulus T B F₁ C V hB hBF hV hVb hmod⟩
