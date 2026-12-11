-- Prove2me | solution 1 for Mata2024.Bridges.modelStartingGapExitSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:20.922858+00:00
-- url     : https://prove2.me/submissions/44b619c0-4a12-467a-a179-67f8ecad8a60

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_reserveGapPositiveForcesRawInterior
import Theorems.hex_22.hex_7e.Thm_Noba2021_Bridges_reflectionFirstExitClip
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x e : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ e)
    (hxe : x+e ≤ a) :
    let π := barrier M a x
    let ρ := barrier M a (x+e)
    let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
    let U (b : ℝ) := firstAbove (W b) a
    let D (b : ℝ) := firstBelow (W b) 0
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∀ s : ℝ≥0, (s:WithTop ℝ≥0) < min (U (x+e) ω) (D x ω) →
        reserve M x π s ω=x+M.X s ω ∧ reserve M (x+e) ρ s ω=x+e+M.X s ω) ∧
      (min (U x ω) (D (x+e) ω) ≤ (t:WithTop ℝ≥0) →
        reserve M (x+e) ρ t ω=reserve M x π t ω) := by
  dsimp only
  let π := barrier M a x
  let ρ := barrier M a (x+e)
  have hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hρ := (Noba2021.reflection_exists P F M a (x+e) (Or.inl ha)).1
  have hGap := Noba2021.reserve_perturbation P F M a x e ha hx he hxe
  have hzπ := Noba2021.Bridges.barrierTimeZeroClip M a x π hπ
  have hzρ := Noba2021.Bridges.barrierTimeZeroClip M a (x+e) ρ hρ
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2,M.levy.cadlag_ae,hGap,hzπ,hzρ] with ω p q' rp rq hX g hzπ' hzρ'
  let X : ℝ≥0 → ℝ := fun t => x + M.X t ω
  let W : ℝ≥0 → ℝ := fun t => x + e + M.X t ω
  let Y : ℝ → ℝ := fun t => if t < 0 then 0 else X t.toNNReal
  let Z : ℝ → ℝ := fun t => if t < 0 then 0 else W t.toNNReal
  obtain ⟨L₁,R₁,hL₁,hR₁,hCash₁,h1,hU₁,hD₁,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle X _ _ a ha.le p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨L₂,R₂,hL₂,hR₂,hCash₂,h2,hU₂,hD₂,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle W _ _ a ha.le q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1
      q'.2.2.2.2.1 q'.2.2.2.2.2 rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  have hY := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX x a ha
  have hZ := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX (x+e) a ha
  have hx0 : M.X 0 ω = 0 := congrFun M.levy.start_zero ω
  have ydef (t : ℝ≥0) : Y (t:ℝ) = X t := by simp [Y,t.coe_nonneg.not_gt]
  have zdef (t : ℝ≥0) : Z (t:ℝ) = W t := by simp [Z,t.coe_nonneg.not_gt]
  have hYr (t : ℝ≥0) : ContinuousWithinAt (fun s : ℝ≥0 => Y (s:ℝ)) (Ici t) t := by
    simp_rw [ydef]
    exact continuousWithinAt_const.add (hX t).1
  have hZr (t : ℝ≥0) : ContinuousWithinAt (fun s : ℝ≥0 => Z (s:ℝ)) (Ici t) t := by
    simp_rw [zdef]
    exact continuousWithinAt_const.add (hX t).1
  have hy0 : Y 0 ∈ Icc 0 a := by
    simpa [Y,X,hx0] using (show x ∈ Icc (0:ℝ) a from ⟨hx,by linarith⟩)
  have hz0 : Z 0 ∈ Icc 0 a := by
    simpa [Z,W,hx0] using (show x+e ∈ Icc (0:ℝ) a from ⟨by linarith,hxe⟩)
  let UX := firstAbove (fun t (_ : Unit) => X t) a ()
  let DX := firstBelow (fun t (_ : Unit) => X t) 0 ()
  let UW := firstAbove (fun t (_ : Unit) => W t) a ()
  let DW := firstBelow (fun t (_ : Unit) => W t) 0 ()
  have hCX := Noba2021.Bridges.bandExitClassification (fun t : ℝ≥0 => Y (t:ℝ)) a ha hy0 hYr
  have hCW := Noba2021.Bridges.bandExitClassification (fun t : ℝ≥0 => Z (t:ℝ)) a ha hz0 hZr
  simp only [ydef] at hCX
  simp only [zdef] at hCW
  have hUX : UW≤UX := by
    unfold UW UX firstAbove
    apply sInf_le_sInf
    rintro u ⟨t,ht,hu,rfl⟩
    exact ⟨t,ht,by dsimp [X,W] at *; linarith,rfl⟩
  have hDX : DX≤DW := by
    unfold DX DW firstBelow
    apply sInf_le_sInf
    rintro u ⟨t,ht,hu,rfl⟩
    exact ⟨t,ht,by dsimp [X,W] at *; linarith,rfl⟩
  have hpY (t : ℝ≥0) (hU : (t:WithTop ℝ≥0)<UX) (hD : (t:WithTop ℝ≥0)<DX) :
      reserve M x π t ω=X t := by
    have H (s : ℝ) (hs : s<(t:ℝ)) : Y s∈Icc 0 a := by
      by_cases h : s<0
      · simp [Y,h,ha.le]
      · have ht : (s.toNNReal:WithTop ℝ≥0)<(t:WithTop ℝ≥0) := by
          apply WithTop.coe_lt_coe.mpr
          exact_mod_cast (show (s.toNNReal:ℝ)<t by rwa [Real.coe_toNNReal _ (le_of_not_gt h)])
        rw [show Y s=X s.toNNReal by simp [Y,h]]
        exact hCX.1 _ (ht.trans hU) (ht.trans hD)
    have HH := (Noba2021.Bridges.reflectionFirstExitClip Y a t hY L₁ R₁ hL₁ hR₁ h1 hU₁ hD₁ H).2.2.2
    rw [ydef,(hCash₁ t).1,(hCash₁ t).2] at HH
    change reserve M x π t ω = _ at HH
    have h := hCX.1 t hU hD
    rwa [max_eq_right h.1,min_eq_right h.2] at HH
  have hpZ (t : ℝ≥0) (hU : (t:WithTop ℝ≥0)<UW) (hD : (t:WithTop ℝ≥0)<DW) :
      reserve M (x+e) ρ t ω=W t := by
    have H (s : ℝ) (hs : s<(t:ℝ)) : Z s∈Icc 0 a := by
      by_cases h : s<0
      · simp [Z,h,ha.le]
      · have ht : (s.toNNReal:WithTop ℝ≥0)<(t:WithTop ℝ≥0) := by
          apply WithTop.coe_lt_coe.mpr
          exact_mod_cast (show (s.toNNReal:ℝ)<t by rwa [Real.coe_toNNReal _ (le_of_not_gt h)])
        rw [show Z s=W s.toNNReal by simp [Z,h]]
        exact hCW.1 _ (ht.trans hU) (ht.trans hD)
    have HH := (Noba2021.Bridges.reflectionFirstExitClip Z a t hZ L₂ R₂ hL₂ hR₂ h2 hU₂ hD₂ H).2.2.2
    rw [zdef,(hCash₂ t).1,(hCash₂ t).2] at HH
    change reserve M (x+e) ρ t ω = _ at HH
    have h := hCW.1 t hU hD
    rwa [max_eq_right h.1,min_eq_right h.2] at HH
  have hL0 : L₁ 0=0 := by
    have H := (hCash₁ (0:ℝ≥0)).1.trans hzπ'.1
    change L₁ 0=max 0 (x-a) at H
    exact H.trans (max_eq_left (sub_nonpos.mpr (by linarith)))
  have hV0 : R₂ 0=0 := by
    have H := (hCash₂ (0:ℝ≥0)).2.trans hzρ'.2
    change R₂ 0=max 0 (-(x+e)) at H
    exact H.trans (max_eq_left (neg_nonpos.mpr (by linarith)))
  have hEq (u : ℝ≥0) : (Z u-L₂ u+R₂ u)-(Y u-L₁ u+R₁ u) =
      reserve M (x+e) ρ u ω-reserve M x π u ω := by
    rw [ydef,zdef,(hCash₁ u).1,(hCash₁ u).2,(hCash₂ u).1,(hCash₂ u).2]
    rfl
  have hAnti : Antitone (fun t : ℝ≥0 => reserve M (x+e) ρ t ω-reserve M x π t ω) := by
    intro s t hst
    have h1 := g.1 hst
    have h2 := g.2.1 hst
    unfold reserve
    linarith
  have hPositive := Mata2024.Bridges.reserveGapPositiveForcesRawInterior Y Z a L₁ R₁ L₂ R₂
    hL0 hV0 (fun t => h1 t) (fun t => h2 t) hU₁ hD₂
    (fun t => by rw [(hCash₁ t).2]; exact p.2.2.2.1.trans (p.2.1 bot_le))
    (fun t => by rw [(hCash₂ t).1]; exact q'.2.2.1.trans (q'.1 bot_le))
    (fun _ _ h => by simp only [hEq]; exact hAnti h)
  intro t
  refine ⟨?_,?_⟩
  · intro s hs
    change (s:WithTop ℝ≥0) < min UW DX at hs
    have hsU := hs.trans_le (min_le_left _ _)
    have hsD := hs.trans_le (min_le_right _ _)
    exact ⟨hpY s (hsU.trans_le hUX) hsD,hpZ s hsU (hsD.trans_le hDX)⟩
  · intro ht
    change min UX DW≤(t:WithTop ℝ≥0) at ht
    by_contra hn
    have hp : 0<reserve M (x+e) ρ t ω-reserve M x π t ω :=
      lt_of_le_of_ne (g.2.2 t).2.2.1 (fun h => hn (sub_eq_zero.mp h.symm))
    rcases min_le_iff.mp ht with h|h
    · have hU : UX≠⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a:=t)) h
      cases hu : UX with
      | top => exact (hU hu).elim
      | coe s =>
        have hs : s≤t := WithTop.coe_le_coe.mp (hu ▸ h)
        have hp' := hp.trans_le (hAnti hs)
        change 0<reserve M (x+e) ρ s ω-reserve M x π s ω at hp'
        rw [← hEq] at hp'
        have hh := (hPositive s hp').1
        rw [ydef] at hh
        exact hh.not_ge (hCX.2.1 s hu)
    · have hD : DW≠⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a:=t)) h
      cases hd : DW with
      | top => exact (hD hd).elim
      | coe s =>
        have hs : s≤t := WithTop.coe_le_coe.mp (hd ▸ h)
        have hp' := hp.trans_le (hAnti hs)
        change 0<reserve M (x+e) ρ s ω-reserve M x π s ω at hp'
        rw [← hEq] at hp'
        have hh := (hPositive s hp').2
        rw [zdef] at hh
        exact hh.not_ge (hCW.2.2.1 s hd)
