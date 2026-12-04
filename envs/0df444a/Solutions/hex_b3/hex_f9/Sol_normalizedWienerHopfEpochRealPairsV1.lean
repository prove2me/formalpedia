-- Prove2me | solution 1 for normalizedWienerHopfEpochRealPairsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:04:13.66834+00:00
-- url     : https://prove2.me/submissions/661b4ddf-b62f-4b88-ad59-e9a24dffe5f3

import Mathlib
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_8d.hex_94.Thm_normalizedLadderBoundaryDeterminesTimeProductV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open Kyprianou.Ch06 ProbabilityTheory
open scoped NNReal Topology
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem independentPairPushforwardAndLIntegralV1
    {Omega A B : Type} [MeasurableSpace Omega] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Omega → A) (Y : Omega → B)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hInd : ∀ (S : Set A) (T : Set B), MeasurableSet S → MeasurableSet T →
      P {w | X w ∈ S ∧ Y w ∈ T} = P {w | X w ∈ S} * P {w | Y w ∈ T}) :
    Measure.map (fun w => (X w,Y w)) P = (P.map X).prod (P.map Y) ∧
    ∀ (f : A × B → ENNReal), Measurable f →
      (∫⁻ w, f (X w,Y w) ∂P) = ∫⁻ z, f z ∂((P.map X).prod (P.map Y)) := by
  have hXF : IsFiniteMeasure (P.map X) := ⟨(Measure.map_apply_of_aemeasurable hX MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  have hYF : IsFiniteMeasure (P.map Y) := ⟨(Measure.map_apply_of_aemeasurable hY MeasurableSet.univ).trans_lt (measure_lt_top P _)⟩
  have hMap : Measure.map (fun w => (X w,Y w)) P = (P.map X).prod (P.map Y) := by
    symm
    apply Measure.prod_eq
    intro S T hS hT
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hS.prod hT),
      Measure.map_apply_of_aemeasurable hX hS,Measure.map_apply_of_aemeasurable hY hT]
    exact hInd S T hS hT
  refine ⟨hMap,?_⟩
  intro f hf
  rw [← hMap,lintegral_map' hf.aemeasurable (hX.prodMk hY)]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : ℝ)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ (∀ i : Fin m, X (times i) w ∈ A i)} =
        P {w | e w ∈ B} * P {w | ∀ i : Fin m, X (times i) w ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hNonzero : ∃ theta : ℝ, psi theta ≠ 0)
    (hBoundary : ∀ theta : ℝ,
      kappa 0 (-Complex.I * (↑theta : ℂ)) * kappaHat 0 (Complex.I * (↑theta : ℂ)) = psi theta) :
    let high (w : Omega) := runningMaximum X (e w) w
    let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
    let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
    let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w - X (e w) w)
    let mu := P.map A
    let nu := P.map B
    AEMeasurable A P ∧ AEMeasurable B P ∧
      (∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (∀ᵐ z ∂nu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      P.map (fun w => (A w,B w)) = mu.prod nu ∧
      (∀ q : ℝ, 0 < q → kappa (↑q : ℂ) 0 * kappaHat (↑q : ℂ) 0 = (↑q : ℂ)) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        kappa (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        kappaHat (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
          kappa (↑p : ℂ) 0 / kappa (↑(p+a) : ℂ) (↑b : ℂ) ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂nu) =
          kappaHat (↑p : ℂ) 0 / kappaHat (↑(p+a) : ℂ) (↑b : ℂ)) := by
  classical
  dsimp only
  let high (w : Omega) := runningMaximum X (e w) w
  let Gc (w : Omega) : NNReal := sSup {r : NNReal | r ≤ e w ∧
    ∀ eps : ℝ, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
      |(u : ℝ) - (r : ℝ)| < eps ∧ high w - eps < X u w}
  let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
  let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
  let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w-X (e w) w)
  let Ac (w : Omega) : NNReal × ℝ := (Gc w,high w)
  let Bc (w : Omega) : NNReal × ℝ := (e w-Gc w,X (e w) w-high w)
  have hUp : ∀ (alpha beta : ℂ), 0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime Lup t w
        if tau = ⊤ then (0 : ℂ) else Complex.exp
          (-alpha * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            beta * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * kappa alpha beta) := by
    intro a b ha hb r
    convert hKappa a b ha hb r using 1
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ring
  have hDown : ∀ (alpha beta : ℂ), 0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime Ldown t w
        if tau = ⊤ then (0 : ℂ) else Complex.exp
          (-alpha * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            beta * (↑(runningMaximum (fun s w => -X s w) (tau.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * kappaHat alpha beta) := by
    intro a b ha hb r
    convert hKappaHat a b ha hb r using 1
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ring
  obtain ⟨hAc,hBc,_,hEpoch,_,hI,hII,hIII⟩ :=
    Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2 P X F Lup Ldown e p psi kappa kappaHat
      hp hX hNonCompound hLup hLdown hExpMeas hExp hInd hPsi hUp hDown hHol hHolHat hCon hConHat
  have hGE : Gc =ᵐ[P] G := by
    filter_upwards [hEpoch] with w hw
    exact hw.2.2.1
  let cA (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),z.2)
  let cB (z : NNReal × ℝ) : ℝ × ℝ := ((z.1 : ℝ),-z.2)
  have hcA : Measurable cA :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  have hcB : Measurable cB :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd.neg
  have hEA : cA ∘ Ac =ᵐ[P] A := by
    filter_upwards [hGE] with w hw
    simp [cA,Ac,A,hw]
  have hEB : cB ∘ Bc =ᵐ[P] B := by
    filter_upwards [hGE] with w hw
    simp [cB,Bc,B,hw]
  have hAm : AEMeasurable A P := (hcA.comp_aemeasurable hAc).congr hEA
  have hBm : AEMeasurable B P := (hcB.comp_aemeasurable hBc).congr hEB
  have hBd : ∀ᵐ w ∂P, 0 ≤ high w ∧ X (e w) w ≤ high w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hx
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hx u).1) (fun u => by
        rcases (hx u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) (e w)
    have hBound : BddAbove ((fun u => X u w) '' Icc 0 (e w)) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    constructor
    · rw [← hz]
      exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    · exact le_csSup hBound ⟨e w,⟨zero_le,le_rfl⟩,rfl⟩
  have hPos (Z : Omega → ℝ × ℝ) (hZ : AEMeasurable Z P)
      (hwp : ∀ᵐ w ∂P, 0 ≤ (Z w).1 ∧ 0 ≤ (Z w).2) :
      ∀ᵐ z ∂P.map Z, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    rw [ae_iff]
    have hS : MeasurableSet {z : ℝ × ℝ | ¬(0 ≤ z.1 ∧ 0 ≤ z.2)} :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)).compl
    rw [Measure.map_apply_of_aemeasurable hZ hS]
    exact ae_iff.mp hwp
  have hProd : Measure.map (fun w => (A w,B w)) P = (P.map A).prod (P.map B) := by
    apply (independentPairPushforwardAndLIntegralV1 P A B hAm hBm ?_).1
    intro S T hS hT
    have hr := hI.2.2.1 (cA ⁻¹' S) (cB ⁻¹' T) (hcA hS) (hcB hT)
    have h1 : {w | Ac w ∈ cA ⁻¹' S} =ᵐ[P] {w | A w ∈ S} := by
      filter_upwards [hEA] with w hw
      change ((cA ∘ Ac) w ∈ S) = (A w ∈ S)
      rw [hw]
    have h2 : {w | Bc w ∈ cB ⁻¹' T} =ᵐ[P] {w | B w ∈ T} := by
      filter_upwards [hEB] with w hw
      change ((cB ∘ Bc) w ∈ T) = (B w ∈ T)
      rw [hw]
    have h3 := h1.inter h2
    change P ({w | Ac w ∈ cA ⁻¹' S} ∩ {w | Bc w ∈ cB ⁻¹' T}) = _ at hr
    rw [measure_congr h3,measure_congr h1,measure_congr h2] at hr
    exact hr
  obtain ⟨c₁,c₂,_,_,_,_,hTime,hBound⟩ := hIII
  have hTimeExact := (normalizedLadderBoundaryDeterminesTimeProductV1 psi
    (fun theta => kappa 0 (-Complex.I * (↑theta : ℂ)))
    (fun theta => kappaHat 0 (Complex.I * (↑theta : ℂ)))
    (fun q => kappa (↑q : ℂ) 0) (fun q => kappaHat (↑q : ℂ) 0)
    c₁ c₂ hNonzero hBoundary hBound hTime).2
  refine ⟨hAm,hBm,hPos A hAm ?_,hPos B hBm ?_,hProd,hTimeExact,?_⟩
  · filter_upwards [hBd] with w hw
    exact ⟨by positivity,hw.1⟩
  · filter_upwards [hBd] with w hw
    exact ⟨by positivity,sub_nonneg.mpr hw.2⟩
  · intro a b ha hb
    obtain ⟨hn₁,hn₂,hu,hd⟩ := hII (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb)
    have hm : Measurable (fun z : ℝ × ℝ =>
        Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ))) := by fun_prop
    refine ⟨by simpa only [Complex.ofReal_add] using hn₁,by simpa only [Complex.ofReal_add] using hn₂,?_,?_⟩
    · rw [integral_map hAm hm.aestronglyMeasurable]
      rw [show (↑(p+a) : ℂ) = (↑p : ℂ) + (↑a : ℂ) from Complex.ofReal_add p a]
      rw [← hu]
      apply integral_congr_ae
      filter_upwards [hGE] with w hw
      change Complex.exp (-(↑a : ℂ)*(↑(G w : ℝ) : ℂ)-(↑b : ℂ)*(↑(high w) : ℂ)) =
        Complex.exp (-(↑a : ℂ)*(↑(Gc w : ℝ) : ℂ)-(↑b : ℂ)*(↑(high w) : ℂ))
      rw [hw]
    · rw [integral_map hBm hm.aestronglyMeasurable]
      rw [show (↑(p+a) : ℂ) = (↑p : ℂ) + (↑a : ℂ) from Complex.ofReal_add p a]
      rw [← hd]
      apply integral_congr_ae
      filter_upwards [hGE] with w hw
      simp only [B,← hw,Complex.ofReal_sub]
      congr 1; ring
