-- Prove2me | solution 1 for Noba2021.Bridges.stoppedCompetingExitContinuation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:17:46.864741+00:00
-- url     : https://prove2.me/submissions/9e479b38-a860-47e8-b860-81dbd622f793

import Theorems.hex_c5.hex_31.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernelReal
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Theorems.hex_5b.hex_bd.Thm_Noba2021_Bridges_coordinateExitMeasurableTest
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (q a x : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
    let U (ω : Ω) := firstAbove (fun t w => x+M.X (s w+t) w) a ω
    let D (ω : Ω) := firstBelow (fun t w => x+M.X (s w+t) w) 0 ω
    (∫ ω,H ω*(if U ω<D ω then disc q (U ω) else 0) ∂P) =
      (∫ ω,H ω*phiUp M q a (x+M.X (s ω) ω) ∂P) ∧
    (∫ ω,H ω*(if D ω<U ω then disc q (D ω) else 0) ∂P) =
      (∫ ω,H ω*phiDown M q a (x+M.X (s ω) ω) ∂P) := by
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
  let Y (ω : Ω) (t : ℝ≥0) := x+M.X (s ω+t) ω
  let U (ω : Ω) := firstAbove (fun t w => Y w t) a ω
  let D (ω : Ω) := firstBelow (fun t w => Y w t) 0 ω
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  obtain ⟨Z,hZ,hZE⟩ := Noba2021.Bridges.cadlagStoppedObservable M τ hτ x
  obtain ⟨G₀,G₁,hG₀,hG₁,hG⟩ := Noba2021.Bridges.coordinateExitMeasurableTest q a hq
  let J (g : (ℝ≥0 → ℝ) → ℝ) (p : ℝ × (ℝ≥0 → ℝ)) :=
    min 1 (max 0 (g (fun t => p.1+p.2 t)))
  have hJ (g : (ℝ≥0 → ℝ) → ℝ) (hg : Measurable g) : Measurable (J g) := by
    exact measurable_const.min (measurable_const.max (hg.comp (measurable_pi_lambda _ fun t =>
      measurable_fst.add ((measurable_pi_apply t).comp measurable_snd))))
  have hJB (g : (ℝ≥0 → ℝ) → ℝ) (p : ℝ × (ℝ≥0 → ℝ)) : |J g p|≤1 := by
    unfold J
    rw [abs_of_nonneg (le_min zero_le_one (le_max_left ..))]
    exact min_le_left ..
  let B (i : Bool) (u d : WithTop ℝ≥0) := if i then
    (if u<d then disc q u else 0) else (if d<u then disc q d else 0)
  let g (i : Bool) := if i then G₀ else G₁
  have hg (i : Bool) : Measurable (g i) := by cases i <;> simp [g,hG₀,hG₁]
  have hG' (i : Bool) (p : ℝ≥0 → ℝ) (hc : ∀ t, ContinuousWithinAt p (Ici t) t) :
      g i p = B i (firstAbove (fun t (_ : Unit) => p t) a ())
        (firstBelow (fun t (_ : Unit) => p t) 0 ()) := by
    have H := hG p hc
    cases i
    · exact H.2
    · exact H.1
  have HB (i : Bool) (u d : WithTop ℝ≥0) : B i u d∈Icc (0:ℝ) 1 := by
    have hh := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
    unfold B
    split_ifs <;> first | exact hh _ | norm_num
  have hRight (ω : Ω) (hc : IsCadlag (fun t => M.X t ω)) :
      ∀ t, ContinuousWithinAt (Y ω) (Ici t) t := by
    intro t
    have ht : ContinuousWithinAt (fun u : ℝ≥0 => s ω+u) (Ici t) t :=
      (continuous_const.add continuous_id).continuousWithinAt
    have hm : MapsTo (fun u : ℝ≥0 => s ω+u) (Ici t) (Ici (s ω+t)) := fun u hu => show s ω+t ≤ s ω+u from add_le_add_right (show t ≤ u from hu) _
    exact continuousWithinAt_const.add ((hc (s ω+t)).1.comp ht hm)
  have he (ω : Ω) (ho : ∀ t : ℝ≥0, τ ω=(t:WithTop ℝ≥0) → Z ω=x+M.X t ω) (hτ' : τ ω≠⊤) :
      (fun t => Z ω+V ω t)=Y ω := by
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hτ'
    have hS : s ω=t := by
      unfold s
      rw [← ht,WithTop.untopD_coe]
    have hZ' := ho t ht.symm
    funext u
    unfold V Y
    rw [hZ',hS]
    ring
  have hPay (i : Bool) (z : ℝ) :
      (∫ ω,J (g i) (z,X ω) ∂P)=if i then phiUp M q a z else phiDown M q a z := by
    let y (ω : Ω) (t : ℝ≥0) := z+M.X t ω
    have H (i : Bool) : (if i then phiUp M q a z else phiDown M q a z) =
        ∫ ω,B i (firstAbove (fun t w => y w t) a ω) (firstBelow (fun t w => y w t) 0 ω) ∂P := by
      cases i <;> rfl
    rw [H]
    apply integral_congr_ae
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have h := hG' i (y ω) (fun t => continuousWithinAt_const.add ((ho t).1))
    change min 1 (max 0 (g i (y ω)))=_
    rw [h,max_eq_right (HB _ _ _).1,min_eq_right (HB _ _ _).2] <;> rfl
  have hEq (i : Bool) :
      (∫ ω,H ω*B i (U ω) (D ω) ∂P) =
        ∫ ω,H ω*(if i then phiUp M q a (x+M.X (s ω) ω)
                         else phiDown M q a (x+M.X (s ω) ω)) ∂P := by
    have K := Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal M τ σ hτ hσ
      Z hZ (J (g i)) (hJ _ (hg i)) (hJB _) q hq
    change (∫ ω,H ω*J (g i) (Z ω,V ω) ∂P)=∫ ω,H ω*(∫ u,J (g i) (Z ω,X u) ∂P) ∂P at K
    simp_rw [hPay] at K
    refine (integral_congr_ae ?_).trans (K.trans (integral_congr_ae ?_))
    · filter_upwards [hZE,M.levy.cadlag_ae] with ω ho hc
      by_cases h : τ ω=⊤
      · simp [H,h,disc]
      · have hh := hG' i (Y ω) (hRight ω hc)
        have h₀ : J (g i) (Z ω,V ω)=B i (U ω) (D ω) := by
          unfold J
          rw [he ω ho h,hh,max_eq_right (HB _ _ _).1,min_eq_right (HB _ _ _).2] <;> rfl
        rw [h₀]
    · filter_upwards [hZE] with ω ho
      by_cases h : τ ω=⊤
      · simp [H,h,disc]
      · cases hh : τ ω with
        | top => contradiction
        | coe r =>
          have he : s ω=r := by unfold s; rw [hh,WithTop.untopD_coe]
          rw [he,ho r hh]
  exact ⟨hEq true,hEq false⟩
