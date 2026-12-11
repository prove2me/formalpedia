-- Prove2me | solution 1 for Mata2024.Bridges.interiorTerminalPayoffDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:55:01.257509+00:00
-- url     : https://prove2.me/submissions/604ba18f-f015-4cbe-995e-d3ec83495c50

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7f.hex_1c.Thm_Mata2024_Bridges_baseLevyJointVersionAtExpClock
import Theorems.hex_df.hex_a8.Thm_Mata2024_Bridges_fixedBandReserveJointVersion
import Theorems.hex_3f.hex_cb.Thm_Mata2024_Bridges_barrierReserveBeforeFirstExit
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_34.hex_63.Thm_Mata2024_Bridges_concaveLeftChordAtContinuousRightSlope
import Theorems.hex_ec.hex_29.Thm_Mata2024_Bridges_payoffClipGlobalLipschitz
import Theorems.hex_01.hex_21.Thm_Mata2024_Bridges_drawdownCountableAvoidance
import Theorems.hex_d5.hex_26.Thm_Mata2024_Bridges_startingReserveGapAtExpClock
import Theorems.hex_9d.hex_27.Thm_Mata2024_Bridges_signedPayoffChordFromL1Gap
import Theorems.hex_4e.hex_48.Thm_Mata2024_Bridges_hasDerivFromSymmetricChords
import Theorems.hex_b3.hex_c3.Thm_Mata2024_Bridges_exitOccupationAtExpClock
import Theorems.hex_b9.hex_e7.Thm_Mata2024_Bridges_barrierExponentialOccupationVersion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C)
    (w : ℝ→ℝ) (hw : ContinuousOn w (Ici 0)) (hc : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0,∀ y ≥ x,0≤w y-w x ∧ w y-w x≤C*(y-x)) :
    HasDerivAt (fun y => fullOccupation M q y (barrier M b y) w)
      (exitOccupation M q b x (rightSlope w)) x := by
  let μ := P.prod (expMeasure q)
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have hb : 0<b := hx.1.trans hx.2
  obtain ⟨V,hmV,hV,hVN⟩ := Mata2024.Bridges.baseLevyJointVersionAtExpClock M hM q hq
  choose Z hZ using fun y : ℝ => Mata2024.Bridges.fixedBandReserveJointVersion N b y (Or.inl hb)
  let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
    (firstBelow (fun t w => x+M.X t w) 0 ω)
  let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
  let A (y : ℝ) := fullOccupation M q y (barrier M b y) w
  let fw (y : ℝ) := w (max 0 y)
  let f (y : ℝ) := rightSlope w (max 0 y)
  obtain ⟨hs,hfB,hCh,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hc hB
  have hAnti : Antitone f := by
    intro u v huv
    have H := max_le_max_left 0 huv
    rcases H.eq_or_lt with he|hl
    · exact (congrArg (rightSlope w) he).ge
    · exact (hCh _ (le_max_left 0 u) _ hl).1.trans (hCh _ (le_max_left 0 u) _ hl).2
  have hmf : Measurable f := hAnti.measurable
  have hmfw : Measurable fw :=
    (hw.comp_continuous (continuous_const.max continuous_id) (fun u => le_max_left 0 u)).measurable
  have hfb (y : ℝ) : ‖f y‖≤C := by
    have H := hfB _ (le_max_left 0 y)
    change ‖rightSlope w (max 0 y)‖≤C
    rw [Real.norm_of_nonneg H.1]
    exact H.2
  have he (z : Ω×ℝ) : (Z x z) ≥ 0 := (hZ x).2.1 _
  have hA (y : ℝ) : Integrable (fun z => fw (Z y z)) μ ∧ (∫ z,fw (Z y z) ∂μ)=q*A y := by
    have H := Mata2024.Bridges.barrierExponentialOccupationVersion M q b y hq hb w hw
      (Z y) (hZ y).1 (hZ y).2.2
    simpa only [fw,max_eq_right ((hZ y).2.1 _)] using H
  have hCut := Mata2024.Bridges.barrierReserveBeforeFirstExit M b x hb ⟨hx.1.le,hx.2.le⟩
  have hPre : ∀ᵐ z ∂μ,m z=1 → Z x z=x+V z := by
    have pull (p : Ω→Prop) (h : ∀ᵐ ω ∂P,p ω) : ∀ᵐ z ∂μ,p z.1 :=
      Measure.quasiMeasurePreserving_fst.ae h
    filter_upwards [pull _ hV,pull _ (hZ x).2.2,pull _ hCut] with z hV hZ hCut hm
    obtain ⟨ω,t⟩ := z
    have ht : (t.toNNReal:ℝ≥0∞)<T ω := by
      by_contra ht
      have hh : m (ω,t)=0 := if_neg ht
      rw [hm] at hh
      norm_num at hh
    exact (hZ t).trans ((hCut _ ht).trans (congrArg (x+·) (hV t).symm))
  have hNZ : ∀ᵐ z ∂μ,V z≠-x :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hmV measurable_const).compl)).mpr (hVN (-x))
  have hGood : ∀ᵐ z ∂μ,ContinuousAt f (x+V z) := by
    have H := Mata2024.Bridges.drawdownCountableAvoidance P (expMeasure q) (fun z => -V z) hmV.neg
      (fun a => (hVN (-a)).mono (fun ω h => h.mono (fun t ht he => ht (neg_eq_iff_eq_neg.mp he))))
      (fun y => -f y) (fun _ _ h => neg_le_neg (hAnti h)) x
    filter_upwards [H] with z h
    have H := h.neg
    have fe : -(fun y => -f y)=f := by funext y; exact neg_neg _
    rw [fe,sub_neg_eq_add] at H
    exact H
  have hInfo : ∀ᵐ z ∂μ,m z=1 → 0<x+V z ∧ Z x z=x+V z ∧ ContinuousAt f (x+V z) := by
    filter_upwards [hPre,hNZ,hGood] with z hP hNZ hg hm
    have H := hP hm
    refine ⟨lt_of_le_of_ne (H ▸ he z) (fun e => hNZ (by linarith)),H,hg⟩
  have hOcc := Mata2024.Bridges.exitOccupationAtExpClock M q b x hq f hmf C hfb V hmV hV
  let O := exitOccupation M q b x (rightSlope w)
  have hTerm : (∫ z,m z*f (Z x z) ∂μ)=q*O := by
    calc
      _ = ∫ z,m z*f (x+V z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hPre] with z hz
        by_cases H : m z=1
        · rw [hz H]
        · have e : m z=0 := by unfold m at *; split at * <;> simp_all
          simp only [e,zero_mul]
      _ = q*O := by
        rw [hOcc]
        congr 1
        unfold O exitOccupation occupation
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => setIntegral_congr_fun measurableSet_Ici (fun t _ => by
          dsimp only
          split_ifs with h
          · have H : 0≤x+M.X t.toNNReal ω := by
              by_contra! hn
              exact (h.trans_le (min_le_right _ _)).not_ge
                (sInf_le ⟨t.toNNReal,by
                  by_contra! hT
                  have ht : t.toNNReal=0 := le_antisymm hT bot_le
                  rw [ht,congrFun M.levy.start_zero ω,add_zero] at hn
                  exact hx.1.not_ge hn.le,hn,rfl⟩)
            simp only [f,max_eq_right H]
          · rfl))
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>]0,0<ε := self_mem_nhdsWithin
  have win₁ : ∀ᶠ ε : ℝ in 𝓝[>]0,0≤x ∧ x≤x ∧ x≤x+ε ∧ x+ε≤b ∧ x+ε=x+ε := by
    filter_upwards [hPos,nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hx.2))] with ε he ht
    exact ⟨hx.1.le,le_rfl,le_add_of_nonneg_right he.le,by linarith [show ε<b-x from ht],rfl⟩
  have win₂ : ∀ᶠ ε : ℝ in 𝓝[>]0,0≤x-ε ∧ x-ε≤x ∧ x≤x ∧ x≤b ∧ x=(x-ε)+ε := by
    filter_upwards [hPos,nhdsWithin_le_nhds (Iio_mem_nhds hx.1)] with ε he ht
    exact ⟨sub_nonneg.mpr (show ε<x from ht).le,sub_le_self _ he.le,le_rfl,hx.2.le,by ring⟩
  have c₁ : ContinuousAt (fun e : ℝ => x+e) 0 := continuousAt_const.add continuousAt_id
  have c₂ : ContinuousAt (fun e : ℝ => x-e) 0 := continuousAt_const.sub continuousAt_id
  have L₁ := Mata2024.Bridges.startingReserveGapAtExpClock M hM q b x hq hx Z
    (fun z => (hZ z).1) (fun z => (hZ z).2.2) (fun _ => x) (fun e => x+e)
    continuousAt_const c₁ rfl (add_zero _) win₁
  have L₂ := Mata2024.Bridges.startingReserveGapAtExpClock M hM q b x hq hx Z
    (fun z => (hZ z).1) (fun z => (hZ z).2.2) (fun e => x-e) (fun _ => x)
    c₂ continuousAt_const (sub_zero _) rfl win₂
  let d₁ (e : ℝ) (z : Ω×ℝ) := (Z (x+e) z-Z x z)/e
  let d₂ (e : ℝ) (z : Ω×ℝ) := (Z x z-Z (x-e) z)/e
  have hs₁ : ∀ᵐ z ∂μ,m z=1 → Tendsto (fun ε : ℝ => (fw (Z x z+1*ε)-fw (Z x z))/(1*ε))
      (𝓝[>]0) (𝓝 (f (Z x z))) := by
    apply ae_of_all
    intro z _
    have H : Tendsto (fun ε : ℝ => (w (Z x z+ε)-w (Z x z))/ε) (𝓝[>]0)
        (𝓝 (f (Z x z))) := by simpa only [f,max_eq_right (he z)] using hs _ (he z)
    refine H.congr' ?_
    filter_upwards [hPos] with ε hε
    simp only [fw,one_mul,max_eq_right (he z),max_eq_right (add_nonneg (he z) hε.le)]
  have hs₂ : ∀ᵐ z ∂μ,m z=1 → Tendsto (fun ε : ℝ => (fw (Z x z+(-1)*ε)-fw (Z x z))/((-1)*ε))
      (𝓝[>]0) (𝓝 (f (Z x z))) := by
    filter_upwards [hInfo] with z hz hm
    obtain ⟨hpos,hEq,hCont⟩ := hz hm
    have hp : 0<Z x z := hEq ▸ hpos
    have H := (Mata2024.Bridges.concaveLeftChordAtContinuousRightSlope w C hc hB
      (Z x z) hp (hEq.symm ▸ hCont)).1
    have h₀ : ∀ᶠ ε : ℝ in 𝓝[>]0,ε<Z x z := nhdsWithin_le_nhds (Iio_mem_nhds hp)
    rw [show f (Z x z)=rightSlope w (Z x z) from by simp only [f,max_eq_right hp.le]]
    refine H.congr' ?_
    filter_upwards [h₀] with e ht
    simp only [fw,neg_one_mul,← sub_eq_add_neg,max_eq_right hp.le,
      max_eq_right (sub_nonneg.mpr ht.le),div_neg,← neg_div,neg_sub]
  have H₁ := Mata2024.Bridges.signedPayoffChordFromL1Gap μ fw hmfw C hC
    (Mata2024.Bridges.payoffClipGlobalLipschitz w C hC hB) (Z x) (hZ x).1
    (fun z => f (Z x z)) 1 (by norm_num) m L₁.1 L₁.2.1 hs₁ d₁
    (fun e => (((hZ (x+e)).1.sub (hZ x).1).div_const e)) L₁.2.2.1 L₁.2.2.2
  have H₂ := Mata2024.Bridges.signedPayoffChordFromL1Gap μ fw hmfw C hC
    (Mata2024.Bridges.payoffClipGlobalLipschitz w C hC hB) (Z x) (hZ x).1
    (fun z => f (Z x z)) (-1) (by norm_num) m L₂.1 L₂.2.1 hs₂ d₂
    (fun e => (((hZ x).1.sub (hZ (x-e)).1).div_const e)) L₂.2.2.1 L₂.2.2.2
  rw [hTerm] at H₁ H₂
  have E₁ : ∀ᶠ e : ℝ in 𝓝[>]0,
      (∫ z,(fw (Z x z+1*e*d₁ e z)-fw (Z x z))/(1*e) ∂μ)=
        q*((A (x+e)-A x)/e) := by
    filter_upwards [hPos] with e he
    have H (z : Ω×ℝ) : Z x z+1*e*d₁ e z=Z (x+e) z := by unfold d₁; field_simp [he.ne']; ring
    simp_rw [H,one_mul]
    rw [integral_div,integral_sub (hA (x+e)).1 (hA x).1,(hA (x+e)).2,(hA x).2]
    ring
  have E₂ : ∀ᶠ e : ℝ in 𝓝[>]0,
      (∫ z,(fw (Z x z+(-1)*e*d₂ e z)-fw (Z x z))/((-1)*e) ∂μ)=
        q*((A x-A (x-e))/e) := by
    filter_upwards [hPos] with e he
    have H (z : Ω×ℝ) : Z x z+(-1)*e*d₂ e z=Z (x-e) z := by unfold d₂; field_simp [he.ne']; ring
    simp_rw [H,neg_one_mul,div_neg,← neg_div,neg_sub]
    rw [integral_div,integral_sub (hA x).1 (hA (x-e)).1,(hA x).2,(hA (x-e)).2]
    ring
  have H₃ := (H₁.congr' E₁).const_mul q⁻¹
  have H₄ := (H₂.congr' E₂).const_mul q⁻¹
  have h₁ : Tendsto (fun ε : ℝ => (A (x+ε)-A x)/ε) (𝓝[>]0) (𝓝 O) :=
    by simpa only [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] using H₃
  have h₂ : Tendsto (fun ε : ℝ => (A x-A (x-ε))/ε) (𝓝[>]0) (𝓝 O) :=
    by simpa only [← mul_assoc,inv_mul_cancel₀ hq.ne',one_mul] using H₄
  exact Mata2024.Bridges.hasDerivFromSymmetricChords A x O h₁ h₂
