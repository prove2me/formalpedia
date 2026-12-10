-- Prove2me | solution 1 for Mata2024.lemma3_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:13:25.655788+00:00
-- url     : https://prove2.me/submissions/4998439e-93a8-41f3-b0c2-b742dd3b997b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_11.hex_76.Thm_Mata2024_lemma2_4
import Theorems.hex_f4.hex_2f.Thm_Mata2024_lemma3_6
import Theorems.hex_d0.hex_b7.Thm_Mata2024_lemma3_7
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Theorems.hex_d7.hex_7c.Thm_Mata2024_Bridges_barrierValueInitialReserveClipping
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_76.hex_ce.Thm_Mata2024_Bridges_generatorPointPatch
import Theorems.hex_8c.hex_a0.Thm_Mata2024_Bridges_generatorPatchAtCandidate
import Theorems.hex_6e.hex_07.Thm_Mata2024_Bridges_regularLowerCandidateSlope
import Theorems.hex_fd.hex_79.Thm_Mata2024_Bridges_barrierSignedPoissonLedger
import Theorems.hex_12.hex_9f.Thm_Mata2024_Bridges_candidateExteriorBoundaryAnchor
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_38.hex_0e.Thm_Noba2021_Bridges_discountedReserveOccupationMeasure
import Theorems.hex_c4.hex_51.Thm_Noba2021_Bridges_exteriorGeneratorFromExpectedOccupation
import Theorems.hex_2c.hex_40.Thm_Noba2021_Bridges_zeroBarrierGeneratorAnchor
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
    let b := candidate M (q+r) r β w
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w)
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x ∈ Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x = 0) ∧
      (∀ x > b, d x = 1 ∧ e x = 0 ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) := by
  classical
  dsimp only
  let α := q+r
  let a := candidate M α r β w
  let f (x : ℝ) := barrierValue M q r β a x w
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have haPos : 0<α := add_pos hq hr
  have hβ₀ : 0≤β := (zero_lt_one.trans hβ).le
  obtain ⟨_,ha,hEl,_,_,hReg,hZero⟩ := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  obtain ⟨hf,_,_,_,_,_,_⟩ := Mata2024.lemma3_6 P F M hM q r β hq hr hβ w hw hreg
  obtain ⟨d,e,h₁,h₂,hs,hI,hG,hExt⟩ := Mata2024.lemma3_7 P F M hM q r β hq hr hβ w hw hreg
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        (Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F N hM.1)⟩
  have hB (h : ¬BV M) : 0<a := lt_of_le_of_ne ha (fun E => h (hZero E.symm).1)
  have hcashes (x : ℝ) : dividendNPV P α (barrier M a x)<⊤ ∧ injectionNPV P α (barrier M a x)<⊤ := by
    rcases hEl with h|⟨he,hBV⟩
    · exact (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F N hM.1 α haPos a x h).2
    · have h0 : a=0 := he
      rw [h0]
      exact (Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F N hM.1 α haPos x hBV).2
  let c (x : ℝ) := max 0 (min a x)
  have he (x : ℝ) : f x=f (c x)+max 0 (x-a)-β*max 0 (-x) :=
    Mata2024.Bridges.barrierValueInitialReserveClipping M q r β a x hEl w
      (hcashes (c x)).1 (hcashes (c x)).2
  have hLow (x : ℝ) (hx : x≤0) : f x=f 0+β*x := by
    rw [he x,show c x=0 by unfold c; rw [min_eq_right (hx.trans ha),max_eq_left hx],
      max_eq_left (sub_nonpos.mpr (hx.trans ha)),max_eq_right (neg_nonneg.mpr hx)]
    ring
  have hAff (x : ℝ) (hx : a≤x) : f x=f a+x-a := by
    rw [he x,show c x=a by unfold c; rw [min_eq_left hx,max_eq_right ha],
      max_eq_right (sub_nonneg.mpr hx),max_eq_left (neg_nonpos.mpr (ha.trans hx))]
    ring
  have hD (x : ℝ) (hx : 0<x) (hax : a≤x) : d x=1 := by
    have H := (h₁.2.1 x hx).continuousAt (Ioi_mem_nhds hx)
    have hF : d =ᶠ[𝓝[>] x] (fun _ => 1) := by
      filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Ioi x)] with y hy
      exact (hExt y (hax.trans_lt hy)).1
    exact tendsto_nhds_unique ((H.tendsto.mono_left nhdsWithin_le_nhds).congr' hF) tendsto_const_nhds
  obtain ⟨D,E,hmD,H₁,H₂,hDE,hEE,hOut⟩ := Mata2024.Bridges.generatorPointPatch f d e a ha h₁ hD
    (fun x hx => (hExt x hx).2)
  have hI' (x : ℝ) (hx : 0<x) : Integrable (jumpIntegrand f D x) M.ν := by
    change Integrable (fun z => f (x+z)-f x-(if |z|<1 then D x*z else 0)) M.ν
    rw [hDE x hx]
    exact hI x hx
  have hInside (x : ℝ) (hx : x∈Ioo 0 a) :
      generator M f D E x-α*f x+r*w x=0 := by
    simpa only [generator,jumpIntegrand,hDE x hx.1,hEE x hx.2.ne] using hG x ⟨hx.1,hx.2.le⟩
  let L : ℝ≥0 := ⟨β,hβ₀⟩
  have hLip : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences f β hβ₀ hs).1 x y
  let G (x : ℝ) := generator M f D E x-α*f x+r*w x
  let g (x : ℝ) := if a≤x then G x else 0
  obtain ⟨hgm,hgE,hgR,hgB,hConc⟩ := Mata2024.Bridges.generatorPatchAtCandidate M hM.1 a α r ha hr.le
    hB hBig L f D E w hLip hmD H₁ (fun h => H₂ (h₂ h)) hf hw.1 hw.2.2.1 hAff hOut hI' hInside
  have hSlope (hDown : downRegular M) : Tendsto (fun t => (f t-f 0)/t) (𝓝[>] 0) (𝓝 β) := by
    let C := β*α/r
    let R (y : ℝ) := rightSlope w (max 0 y)
    obtain ⟨_,hRange,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hw.2.2.1 hw.2.2.2.1
    have hAnti : Antitone R := by
      intro x y hxy
      rcases (max_le_max_left 0 hxy).eq_or_lt with he|hl
      · simp only [R,he,le_refl]
      · exact (hChord _ (le_max_left 0 x) _ hl).1.trans (hChord _ (le_max_left 0 x) _ hl).2
    have hbnd (y : ℝ) : ‖R y‖≤C := by
      have h := hRange _ (le_max_left 0 y)
      change ‖rightSlope w (max 0 y)‖≤C
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
    exact Mata2024.Bridges.regularLowerCandidateSlope M hM a q r β C hq hr hβ (hReg hDown).1
      (div_nonneg (mul_nonneg hβ₀ haPos.le) hr.le) w hw hAnti.measurable hbnd hDown D hmD H₁
  have hOcc (b : ℝ) (hb : Eligible M b) (hab : a≤b) :=
    Mata2024.Bridges.barrierSignedPoissonLedger M hM.1 hBig q r β a b hq hr hβ ha hab hb w hw
      f D E g hmD hs H₁ (fun h => H₂ (h₂ h)) (fun x hx => by rw [hAff x hx]; ring)
      hLow hSlope hgm hgE hgR hgB
  have hGa : 0≤g a := by
    rcases ha.eq_or_lt with he|hp
    · obtain ⟨Y,_,hY,hO⟩ := hOcc a hEl le_rfl
      have hh : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)=0 := hY.mono (fun ω ho t ht =>
        le_antisymm ((ho.2.1 t ht).2.trans_eq he.symm) (ho.2.1 t ht).1)
      have H := Noba2021.Bridges.zeroBarrierGeneratorAnchor P (fun t ω => Y (ω,t)) g α haPos hh
        (hO.symm.trans (sub_self (f a)))
      have h0 : a=0 := he.symm
      exact ((congrArg g h0).trans H).ge
    · have HC (h : ¬BV M) : Cline2 f D e := by
        have hOld := h₂ h
        have hDen : DensityOn D e (Ioi 0) := by
          refine ⟨hOld.2.2.2.1.1,hOld.2.2.2.1.2.1,?_⟩
          intro x hx y hy hxy
          rw [hDE x hx,hDE y hy]
          exact hOld.2.2.2.1.2.2 x hx y hy hxy
        exact ⟨H₁,H₁.2.1,H₁.2.2.1,hDen,hOld.2.2.2.2⟩
      have hAnti : AntitoneOn D (Ioi (0:ℝ)) := by
        intro x hx y hy hxy
        rw [← (H₁.2.2.1 x hx).deriv,← (H₁.2.2.1 y hy).deriv]
        exact (hf.subset (subset_univ _) (convex_Ioi _)).antitoneOn_deriv
          (fun t ht => (H₁.2.2.1 t ht).differentiableAt) hx hy hxy
      have HG (x : ℝ) (hx : x∈Ioc 0 a) : generator M f D e x-α*f x+r*w x=0 := by
        simpa only [generator,jumpIntegrand,hDE x hx.1] using hG x hx
      have H := Mata2024.Bridges.candidateExteriorBoundaryAnchor M hM.1 a α r hp f D e w hmD H₁ HC
        (hw.1.mono Ioi_subset_Ici_self) hAnti HG
      have e0 : E a=0 := (hOut a le_rfl).2
      simpa only [g,G,if_pos (le_rfl : a≤a),generator,e0] using H
  have hκ (b : ℝ) (hb : a < b) : ∃ μ : Measure ℝ,
      μ (Icc 0 b)ᶜ=0 ∧ 0<μ (Icc ((a+b)/2) b) ∧ Integrable g μ ∧ ∫ y,g y ∂μ ≤ 0 := by
    have hb' : 0 < b := ha.trans_lt hb
    obtain ⟨Y,hY,hYb,hEqV⟩ := hOcc b (Or.inl hb') hb.le
    obtain ⟨μ,hF,hS,hMpos,hE⟩ := Noba2021.Bridges.discountedReserveOccupationMeasure P
      (fun t ω => Y (ω,t)) a b α hb hb'.le haPos hY hYb
    letI := hF
    obtain ⟨C,hC₀,hBound⟩ := hgB b hb'.le
    have hInt : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable C
      ((ae_iff.mpr hS).mono (by intro x hh; rw [Real.norm_eq_abs]; exact hBound x hh))
    refine ⟨μ,hS,hMpos,hInt,?_⟩
    rw [hE g hgm hInt,← hEqV]
    exact sub_nonpos.mpr (Mata2024.lemma2_4 P F M hM q r β hq hr hβ w hw b b (Or.inl hb'))
  let μ (b : ℝ) : Measure ℝ := if h : a < b then (hκ b h).choose else 0
  have HH (b : ℝ) (hb : a < b) := (hκ b hb).choose_spec
  have H (b : ℝ) (hb : a < b) : μ b = (hκ b hb).choose := dif_pos hb
  have hU := Noba2021.Bridges.exteriorGeneratorFromExpectedOccupation g a ha hgm hConc hGa
    (fun x hx => if_neg hx.2.not_ge) μ
    (fun b hb => (H b hb).symm ▸ (HH b hb).1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.2.1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.2.2)
  refine ⟨d,e,h₁,h₂,hs,hI,hG,fun x hx => ⟨(hExt x hx).1,(hExt x hx).2,?_⟩⟩
  have B : G x≤0 := by
    have H := hU x hx.le
    change (if a≤x then G x else 0)≤0 at H
    rwa [if_pos hx.le] at H
  change generator M f d e x-α*f x+r*w x≤0
  change generator M f D E x-α*f x+r*w x≤0 at B
  simpa only [generator,jumpIntegrand,hDE x (ha.trans_lt hx),hEE x hx.ne'] using B
