-- Prove2me | solution 1 for rogozinUpperOppositeMarkovKernelOfAllGoodPathsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:08:38.895766+00:00
-- url     : https://prove2.me/submissions/53170713-37c7-4550-a2b5-260abbcd8702

import Theorems.hex_b3.hex_0d.Thm_rogozinCompletedStableIntervalExitStoppedPathProductV1
import Theorems.hex_73.hex_64.Thm_rogozinRawPathStrictPassageTerminalBoundEventV1
import Theorems.hex_97.hex_8e.Thm_rogozinStrictPassageRestartOnOppositeSideV1
import Theorems.hex_60.hex_f3.Thm_rogozinProductMeasurePositiveKernelIntegralV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (h0 : ∀ w, X 0 w = 0)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p q : ℝ)
    (hUp : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y →
      P {w | let T := firstUpOfOne X x w
        T ≠ ⊤ ∧ x+X (T.untopD 0) w ≤ 1+y} =
          if x=1 then 1 else ENNReal.ofReal (rogozinPhi p (y/(1-x))))
    (hDown : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      P {w | let T := firstDownOfZero X x w
        T ≠ ⊤ ∧ -(x+X (T.untopD 0) w) ≤ y} =
          if x=0 then 1 else ENNReal.ofReal (rogozinPhi q (y/x)))
    (hPhi : ∀ z : ℝ, 0 ≤ rogozinPhi p z)
    (x y : ℝ) (hx : 0 < x) (hx1 : x < 1) (hy : 0 ≤ y)
    (hDownMeas : Measurable (fun w => -(x+X ((firstDownOfZero X x w).untopD 0) w))) :
    ((P {w | let T := firstUpOfOne X x w
      firstDownOfZero X x w < T ∧ T ≠ ⊤ ∧ x + X (T.untopD 0) w ≤ 1+y}).toReal =
        ∫ z : ℝ in Ioi 0, rogozinPhi p (y/(1+z)) ∂(lowerExitOvershootLaw P X x)) := by
  classical
  let U := firstUpOfOne X x
  let D := firstDownOfZero X x
  let τ := fun w => min (U w) (D w)
  let t := fun w => (τ w).untopD 0
  let I := fun w => -X (t w) w
  let Z := fun w r => X (t w+r) w-X (t w) w
  let A := {w | τ w ≠ ⊤}
  let Path := fun w (r : NNReal) => X r w
  let M := (P.restrict A).map I
  let N := P.map Path
  have hPm : Measurable Path := measurable_pi_iff.mpr hX.1
  let : IsProbabilityMeasure N := Measure.isProbabilityMeasure_map hPm.aemeasurable
  let : IsFiniteMeasure M := by
    unfold M
    infer_instance
  obtain ⟨hA,hIm,hZm,hProd⟩ := rogozinCompletedStableIntervalExitStoppedPathProductV1 P X hX h0 hR x
  obtain ⟨S₀,hS₀,hRaw⟩ := rogozinRawPathStrictPassageTerminalBoundEventV1 1 (1+y)
  let S : Set (ℝ × (NNReal → ℝ)) := {z | x < z.1} ∩
    (fun z : ℝ × (NNReal → ℝ) => (x-z.1,z.2)) ⁻¹' S₀
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
    (((measurable_const.sub measurable_fst).prodMk measurable_snd) hS₀)
  have hPhi0 : rogozinPhi q 0 = 0 := by simp [rogozinPhi]
  have hD0 : P {w | D w ≠ ⊤ ∧ -(x+X ((D w).untopD 0) w) ≤ 0} = 0 := by
    have h := hDown x 0 hx.le (by norm_num)
    simpa only [D,if_neg hx.ne',zero_div,hPhi0,ENNReal.ofReal_zero] using h
  have hU0 : P {w | U w ≠ ⊤ ∧ x+X ((U w).untopD 0) w ≤ 1} = 0 := by
    have h := hUp x 0 hx1.le (by norm_num)
    have hPhi0p : rogozinPhi p 0 = 0 := by simp [rogozinPhi]
    simpa only [U,if_neg hx1.ne,zero_div,add_zero,hPhi0p,ENNReal.ofReal_zero] using h
  have hNotEdge : ∀ᵐ w ∂P,
      (¬ (D w ≠ ⊤ ∧ -(x+X ((D w).untopD 0) w) ≤ 0)) ∧
      (¬ (U w ≠ ⊤ ∧ x+X ((U w).untopD 0) w ≤ 1)) :=
    (ae_iff.mpr (by simpa only [not_not] using hD0)).and
      (ae_iff.mpr (by simpa only [not_not] using hU0))
  have hDT (w : Ω) (h : D w < U w) : τ w = D w := min_eq_right h.le
  have hUT (w : Ω) (h : U w ≤ D w) : τ w = U w := min_eq_left h
  have hFirst (w : Ω) (hOk :
      (¬ (D w ≠ ⊤ ∧ -(x+X ((D w).untopD 0) w) ≤ 0)) ∧
      (¬ (U w ≠ ⊤ ∧ x+X ((U w).untopD 0) w ≤ 1))) :
      (w ∈ A ∧ x < I w) ↔ D w < U w := by
    constructor
    · rintro ⟨ha,hi⟩
      by_contra! hh
      have he := hUT w hh
      have hU : U w ≠ ⊤ := by
        change τ w ≠ ⊤ at ha
        simpa only [he] using ha
      have hC : 1 < x+X ((U w).untopD 0) w :=
        lt_of_not_ge (fun hn => hOk.2 ⟨hU,hn⟩)
      change x < -X ((τ w).untopD 0) w at hi
      rw [he] at hi
      linarith
    · intro h
      have hd : D w ≠ ⊤ := ne_top_of_lt h
      have hp : 0 < -(x+X ((D w).untopD 0) w) :=
        lt_of_not_ge (fun hn => hOk.1 ⟨hd,hn⟩)
      have he := hDT w h
      refine ⟨?_,?_⟩
      · change τ w ≠ ⊤
        rw [he]
        exact hd
      · change x < -X ((τ w).untopD 0) w
        rw [he]
        linarith
  have hZRight (w : Ω) (r : NNReal) : ContinuousWithinAt (Z w) (Ici r) r := by
    have hm : MapsTo (fun s : NNReal => t w+s) (Ici r) (Ici (t w+r)) :=
      fun s hs => show t w + r ≤ t w + s from add_le_add_right (show r ≤ s from hs) _
    exact ((hR w (t w+r)).comp (continuous_const.add continuous_id).continuousWithinAt hm).sub
      continuousWithinAt_const
  have hRest (w : Ω) (hw : D w < U w) :
      ((x-I w,Z w) ∈ S₀) ↔ (U w ≠ ⊤ ∧ x + X ((U w).untopD 0) w ≤ 1+y) := by
    have hLt : (t w : WithTop NNReal) < U w := by
      have hh : D w ≠ ⊤ := ne_top_of_lt hw
      cases h : D w with
      | top => exact (hh h).elim
      | coe d =>
        change (((τ w).untopD 0 : NNReal):WithTop NNReal) < U w
        rw [hDT w hw,h,WithTop.untopD_coe]
        exact h ▸ hw
    have hEarly (r : NNReal) (hr : 0 < r) (hrt : r ≤ t w) : x+X r w ≤ 1 := by
      by_contra! hh
      have hU : U w ≤ (r:WithTop NNReal) := sInf_le ⟨r,⟨hr,hh⟩,rfl⟩
      exact hLt.not_ge (hU.trans (WithTop.coe_le_coe.mpr hrt))
    let W := firstEntranceTime (fun r (_ : Unit) => Z w r) (x-I w) (Ioi 1) ()
    have h := rogozinStrictPassageRestartOnOppositeSideV1 (fun r => X r w) 1 x (t w) hEarly
    change
      (U w ≠ ⊤ ↔ firstEntranceTime (fun r (_ : Unit) => Z w r)
        (x+X (t w) w) (Ioi 1) () ≠ ⊤) ∧
      (U w ≠ ⊤ → (U w).untopD 0 = t w+
        (firstEntranceTime (fun r (_ : Unit) => Z w r) (x+X (t w) w) (Ioi 1) ()).untopD 0) at h
    have hxI : x-I w = x+X (t w) w := by unfold I; ring
    have hW : firstEntranceTime (fun r (_ : Unit) => Z w r)
        (x+X (t w) w) (Ioi 1) () = W := by simp only [W,hxI]
    rw [hW] at h
    rw [hRaw (x-I w) (Z w) (hZRight w)]
    change (W ≠ ⊤ ∧ x-I w + Z w (W.untopD 0) ≤ 1+y) ↔ _
    constructor
    · rintro ⟨hf,hv⟩
      refine ⟨h.1.mpr hf,?_⟩
      rw [h.2 (h.1.mpr hf)]
      rw [hxI] at hv
      dsimp only [Z] at hv
      linarith
    · rintro ⟨hf,hv⟩
      refine ⟨h.1.mp hf,?_⟩
      rw [h.2 hf] at hv
      rw [hxI]
      dsimp only [Z]
      linarith
  let E : Set Ω := {w | D w < U w ∧ U w ≠ ⊤ ∧ x+X ((U w).untopD 0) w ≤ 1+y}
  let W : Set Ω := (fun w => (I w,Z w)) ⁻¹' S
  have hWMeas : MeasurableSet W := (hIm.prodMk hZm) hS
  have hEW : E =ᵐ[P] (W ∩ A : Set Ω) := by
    filter_upwards [hNotEdge] with w hw
    apply propext
    change (_ ∧ _) ↔ ((_ ∧ _) ∧ _)
    constructor
    · rintro ⟨hd,hv⟩
      obtain ⟨ha,hi⟩ := (hFirst w hw).mpr hd
      exact ⟨⟨hi,(hRest w hd).mpr hv⟩,ha⟩
    · rintro ⟨⟨hi,hs⟩,ha⟩
      have hd := (hFirst w hw).mp ⟨ha,hi⟩
      exact ⟨hd,(hRest w hd).mp hs⟩
  have hE : P E = (M.prod N) S := by
    rw [← hProd,Measure.map_apply (hIm.prodMk hZm) hS,Measure.restrict_apply hWMeas,measure_congr hEW]
  have hSection (i : ℝ) : N ((fun f : NNReal → ℝ => (i,f)) ⁻¹' S) =
      if x < i then ENNReal.ofReal (rogozinPhi p (y/(1+(i-x)))) else 0 := by
    have hPre : Measurable (fun f : NNReal → ℝ => (i,f)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hPm (hPre hS)]
    by_cases h : x < i
    · rw [if_pos h]
      have hP : (fun w => Path w) ⁻¹' ((fun f : NNReal → ℝ => (i,f)) ⁻¹' S) =
          {w | let T := firstUpOfOne X (x-i) w
            T ≠ ⊤ ∧ x-i+X (T.untopD 0) w ≤ 1+y} := by
        ext w
        change (x < i ∧ (x-i,Path w) ∈ S₀) ↔ _
        rw [hRaw (x-i) (Path w) (hR w)]
        exact ⟨fun hw => hw.2,fun hw => ⟨h,hw⟩⟩
      rw [hP,hUp (x-i) y (by linarith) hy,if_neg (by linarith)]
      congr 3
      ring
    · rw [if_neg h]
      have hP : (fun w => Path w) ⁻¹' ((fun f : NNReal → ℝ => (i,f)) ⁻¹' S) = ∅ := by
        ext w
        change (x < i ∧ (x-i,Path w) ∈ S₀) ↔ False
        simp [h]
      rw [hP,measure_empty]
  have hInt := rogozinProductMeasurePositiveKernelIntegralV1 M N S hS x
    (fun z => rogozinPhi p (y/(1+z))) hSection (fun z _ => hPhi _)
  have hRestr : (M.map (fun i => i-x)).restrict (Ioi 0) =
      (lowerExitOvershootLaw P X x).restrict (Ioi 0) := by
    ext B hB
    rw [Measure.restrict_apply hB,Measure.restrict_apply hB]
    have hBx := hB.inter (measurableSet_Ioi (a := (0:ℝ)))
    have hShift : Measurable (fun i : ℝ => i-x) := measurable_id.sub_const x
    have hJ : Measurable ((fun i : ℝ => i-x) ∘ I) := hShift.comp hIm
    rw [show M = (P.restrict A).map I from rfl, Measure.map_map hShift hIm,Measure.map_apply hJ hBx,
      Measure.restrict_apply (hJ hBx)]
    unfold lowerExitOvershootLaw
    have hDMeas : Measurable (fun w => -(x+X ((D w).untopD 0) w)) := hDownMeas
    rw [Measure.map_apply hDMeas hBx,Measure.restrict_apply (hDMeas hBx)]
    apply measure_congr
    filter_upwards [hNotEdge] with w hw
    apply propext
    change ((I w-x ∈ B ∩ Ioi 0) ∧ w ∈ A) ↔
      ((-(x+X ((D w).untopD 0) w) ∈ B ∩ Ioi 0) ∧ D w < U w)
    constructor
    · rintro ⟨hZ,ha⟩
      have hi : x < I w := sub_pos.mp hZ.2
      have hd := (hFirst w hw).mp ⟨ha,hi⟩
      have he : I w-x = -(x+X ((D w).untopD 0) w) := by
        change -X ((τ w).untopD 0) w-x = _
        rw [hDT w hd]; ring
      exact ⟨he ▸ hZ,hd⟩
    · rintro ⟨hz,hd⟩
      have he : I w-x = -(x+X ((D w).untopD 0) w) := by
        change -X ((τ w).untopD 0) w-x = _
        rw [hDT w hd]; ring
      exact ⟨he.symm ▸ hz,((hFirst w hw).mpr hd).1⟩
  change (P E).toReal = _
  rw [hE,hInt,hRestr]
