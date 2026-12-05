-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvZeroReserveAllTimeRuinPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:39.029555+00:00
-- url     : https://prove2.me/submissions/16789991-d928-4597-a4ab-efbbabec4c3f

import Theorems.hex_4f.hex_a2.Thm_Kyprianou_Ch08_StageB_bvZeroReserveFiniteHorizonRuinPayoff
import Theorems.hex_ab.hex_f2.Thm_Kyprianou_Ch08_StageB_strictKilledOccupationIntegratesInclusiveLeftLimit
import Theorems.hex_d9.hex_e0.Thm_Kyprianou_Ch08_StageB_positivePhysicalClockAtomlessAndFiniteRestriction
import Theorems.hex_39.hex_c8.Thm_Kyprianou_Ch08_StageB_bvZeroReserveEsscherKilledJumpKernel
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem exhaust_finite_ruin {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure ℝ≥0)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (p : Ω → ℝ≥0∞) (hp : Measurable p)
    (K : ℝ≥0 → ℝ≥0∞) (hK : Measurable K)
    (hH : ∀ H : ℝ≥0,
      (∫⁻ w, if τ w ≤ (H : WithTop ℝ≥0) then p w else 0 ∂P) =
        ∫⁻ t in Iic H, K t ∂ν) :
    (∫⁻ w, if τ w = ⊤ then 0 else p w ∂P) = ∫⁻ t, K t ∂ν := by
  classical
  let R : ℕ → Ω → ℝ≥0∞ := fun n w =>
    if τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then p w else 0
  let C : ℕ → ℝ≥0 → ℝ≥0∞ := fun n => (Iic (n : ℝ≥0)).indicator K
  have hmR (n : ℕ) : Measurable (R n) :=
    hp.ite (measurableSet_le hτ measurable_const) measurable_const
  have hmC (n : ℕ) : Measurable (C n) := hK.indicator measurableSet_Iic
  have hmonoR : Monotone R := by
    intro n m hnm w
    have h': ((n : ℝ≥0) : WithTop ℝ≥0) ≤ ((m : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (by exact_mod_cast hnm)
    by_cases hw : τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    · simp only [R, if_pos hw, if_pos (hw.trans h'), le_rfl]
    · simp only [R, if_neg hw, zero_le]
  have hmonoC : Monotone C := by
    intro n m hnm t
    exact indicator_le_indicator_of_subset (Iic_subset_Iic.2 (by exact_mod_cast hnm))
      (fun a => (zero_le : 0 ≤ K a)) t
  have hsupR (w : Ω) :
      (⨆ n, R n w) = if τ w = ⊤ then 0 else p w := by
    by_cases hw : τ w = ⊤
    · simp [R, hw]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hw
      obtain ⟨n, hn⟩ := exists_nat_ge t
      rw [if_neg hw]
      apply le_antisymm
      · apply iSup_le
        intro k
        dsimp only [R]
        split <;> simp
      · apply le_iSup_of_le n
        have hn' : τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0) :=
          ht.symm.trans_le (WithTop.coe_le_coe.mpr hn)
        change p w ≤ if τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then p w else 0
        rw [if_pos hn']
  have hsupC (t : ℝ≥0) : (⨆ n, C n t) = K t := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    apply le_antisymm
    · exact iSup_le fun j => indicator_le_self' (fun a _ => (zero_le : 0 ≤ K a)) t
    · exact le_iSup_of_le n (by simp [C, hn])
  calc
    (∫⁻ w, if τ w = ⊤ then 0 else p w ∂P) =
          ∫⁻ w, ⨆ n, R n w ∂P := lintegral_congr fun w => (hsupR w).symm
    _ = ⨆ n, ∫⁻ w, R n w ∂P := lintegral_iSup hmR hmonoR
    _ = ⨆ n, ∫⁻ t, C n t ∂ν := by
      congr 1
      funext n
      rw [show (∫⁻ w, R n w ∂P) = ∫⁻ t in Iic (n : ℝ≥0), K t ∂ν from hH n]
      exact (lintegral_indicator measurableSet_Iic K).symm
    _ = ∫⁻ t, ⨆ n, C n t ∂ν := (lintegral_iSup hmC hmonoC).symm
    _ = ∫⁻ t, K t ∂ν := lintegral_congr hsupC

/-- The full zero-reserve exponential ruin reward of the actual
    bounded-variation process, expressed as the tilted first jump moment. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) [SFinite X.ν]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hD : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (hν : X.ν = D.triplet.levyMeasure)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X.X p.1 p.2))
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q : ℝ) (hq : 0 ≤ q) :
    let τ : Ω → WithTop ℝ≥0 := tauMinus X.X 0
    let L : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim (fun u => X.X u p.2) p.1
    let c := Phi ψ q
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    Measurable τ →
    Measurable[F.rightCont.predictable] L →
    MeasurableSet[F.rightCont.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} →
    (∫⁻ w, if τ w = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) +
          c * X.X ((τ w).untopD 0) w)) ∂P) =
      ENNReal.ofReal d⁻¹ *
        ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c * z)) *
          ENNReal.ofReal (-z) ∂D.triplet.levyMeasure := by
  classical
  intro τ L c d hτ hL hSurv
  haveI : SFinite D.triplet.levyMeasure := hν ▸ (inferInstance : SFinite X.ν)
  haveI : SFinite positiveTimeLebesgue := inferInstanceAs
    (SFinite (((volume : Measure ℝ).restrict (Ici 0)).map Real.toNNReal))
  haveI : NullSingletonClass positiveTimeLebesgue :=
    positivePhysicalClockAtomlessAndFiniteRestriction.1
  obtain ⟨U, hU, hTri⟩ := bvZeroReserveEsscherKilledJumpKernel P D ψ W hψ hW hD q hq
  let G : ℝ → ℝ≥0∞ := fun y => ∫⁻ z in Iio (-y),
    ENNReal.ofReal (Real.exp (c * (y + z))) ∂X.ν
  let Q : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let K : ℝ≥0 → ℝ≥0∞ := fun t => Q t * ∫⁻ w,
    if (t : WithTop ℝ≥0) ≤ τ w then G (L (t,w)) else 0 ∂P
  let R : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal
    (Real.exp (-q * (((τ w).untopD 0 : ℝ≥0) : ℝ) + c * X.X ((τ w).untopD 0) w))
  have hR : Measurable R := by
    have hs := hτ.untopD (0 : ℝ≥0)
    exact (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp hs)).add
        (measurable_const.mul (hJoint.comp (hs.prodMk measurable_id))))).ennreal_ofReal
  have hG : Measurable G := by
    let f : ℝ × ℝ → ℝ≥0∞ := {p | p.2 < -p.1}.indicator
      (fun p => ENNReal.ofReal (Real.exp (c * (p.1 + p.2))))
    have hf : Measurable f :=
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.add measurable_snd))).ennreal_ofReal).indicator
        (measurableSet_lt measurable_snd measurable_fst.neg)
    convert hf.lintegral_prod_right' (ν := X.ν) using 1
    funext y
    change (∫⁻ z in Iio (-y), _ ∂X.ν) = _
    rw [← lintegral_indicator measurableSet_Iio]
    rfl
  have hQ : Measurable Q := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  have hL0 : Measurable L := hL.mono
    (avram_p3_b_bvjump_original_predictable_le_product_space F) le_rfl
  have hK : Measurable K :=
    hQ.mul (((hG.comp hL0).ite
      (measurableSet_le (WithTop.measurable_coe.comp measurable_fst) (hτ.comp measurable_snd))
      measurable_const).lintegral_prod_right' (ν := P))
  have hfin := bvZeroReserveFiniteHorizonRuinPayoff X hBV hd hJoint hL hSurv q c
  have hE := exhaust_finite_ruin P positiveTimeLebesgue τ hτ R hR K hK hfin
  have hOcc : ∀ A : Set ℝ, MeasurableSet A →
      U A = ∫⁻ t, Q t * P {w | (t : WithTop ℝ≥0) < τ w ∧ X.X t w ∈ A}
        ∂positiveTimeLebesgue := by
    intro A hA
    rw [hU.2 A hA]
    apply lintegral_congr
    intro t
    congr 1
    apply measure_congr
    filter_upwards [hEq] with w hw
    have hpath : (fun s : ℝ≥0 => shifted D.X 0 s w) = fun s => X.X s w := by
      funext s
      simp [shifted, hw s]
    have hclock : tauMinus (shifted D.X 0) 0 w = τ w := by
      change tauMinus (shifted D.X 0) 0 w = tauMinus X.X 0 w
      simp only [tauMinus, congrFun hpath]
    apply propext
    change ((t : WithTop ℝ≥0) < tauMinus (shifted D.X 0) 0 w ∧
      shifted D.X 0 t w ∈ A) ↔ ((t : WithTop ℝ≥0) < τ w ∧ X.X t w ∈ A)
    rw [hclock, congrFun hpath t]
  have hCount (w : Ω) := Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1
    (fun t => X.X t w) (X.rightCont w) (X.leftLim w)
  have hLeft (w : Ω) (t : ℝ≥0) (ht : 0 < t) :
      Tendsto (fun s => X.X s w) (𝓝[<] t) (𝓝 (L (t,w))) :=
    tendsto_leftLim_of_tendsto (X.leftLim w t ht)
  have hS := strictKilledOccupationIntegratesInclusiveLeftLimit
    positiveTimeLebesgue P Q hQ (fun p => X.X p.1 p.2) L hJoint hL0 τ hτ hCount hLeft
    U hOcc G hG
  change (∫⁻ w, if τ w = ⊤ then 0 else R w ∂P) = _
  rw [hE]
  change (∫⁻ t, K t ∂positiveTimeLebesgue) = _
  have hSK : (∫⁻ y, G y ∂U) = ∫⁻ t, K t ∂positiveTimeLebesgue := hS
  rw [← hSK]
  simpa only [G, hν] using hTri
