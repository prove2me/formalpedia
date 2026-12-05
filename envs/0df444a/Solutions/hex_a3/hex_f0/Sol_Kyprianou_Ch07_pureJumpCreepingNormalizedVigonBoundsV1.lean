-- Prove2me | solution 1 for Kyprianou.Ch07.pureJumpCreepingNormalizedVigonBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:04:04.992383+00:00
-- url     : https://prove2.me/submissions/406d1bfd-7a1b-4ec3-9bdc-13b753ce430b

import Theorems.hex_54.hex_7e.Thm_Kyprianou_Ch07_centeredUnitBandTwoSidedVigonMomentComparisonV1
import Theorems.hex_c2.hex_b5.Thm_Kyprianou_Ch07_pureJumpCenteredUnitBoundedLawWithMarginalControlV1
import Theorems.hex_9c.hex_aa.Thm_Kyprianou_Ch07_pureJumpUBVCreepingInvariantOfMarginalControlV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem _root_.solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hCreep : 0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) :
    ∃ (PiPos PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ) (d : ℝ) (c C D : NNReal),
      0 < d ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
      Measurable Aminus ∧
      Pi.restrict (Ioc 0 1) ≤ PiPos.restrict (Ioc 0 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 → d ≤ Aplus t ∧ 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        ENNReal.ofReal (Aminus t) ≤ (C : ENNReal) *
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 1 →
        (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg) ≤
          (D : ENNReal) * (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi)) ∧
      (c : ENNReal) * (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t^2 / Aminus t) ∂PiPos)
        ≤ ENNReal.ofReal (Aplus 1) := by
  classical
  let B := Icc (-1:ℝ) 1
  let H := Ioc (0:ℝ) 1
  let N := Ico (-1:ℝ) 0
  obtain ⟨Ω',m,Q,hQ,Y,b',Kp,Kn,R,hY,hNC,hTY,hUV,hInt,hMean,hClose⟩ :=
    Kyprianou.Ch07.pureJumpCenteredUnitBoundedLawWithMarginalControlV1
      P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  let M := Pi.restrict B + (Kp:ENNReal) • Measure.dirac 1 + (Kn:ENNReal) • Measure.dirac (-1)
  let W := M.map (fun z : ℝ => -z)
  have hMS : M Bᶜ = 0 := by
    simp [M,B,Measure.restrict_apply measurableSet_Icc.compl,Measure.smul_apply]
  have hCre := (Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
    P X b sigma2 Pi hX hNonCompound hTriplet hGaussianZero hUnboundedVariation Q Y b' M
    hY hNC hTY hUV R hClose).mp hCreep
  let c : NNReal := ((1/2-Real.exp (-1))/4 : ℝ).toNNReal
  let C : NNReal := (2*Real.exp 1).toNNReal
  have hc0 : (0:ℝ) < (1/2-Real.exp (-1))/4 := by
    have he : (2:ℝ) < Real.exp 1 := by
      have hh := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
      norm_num at hh ⊢
      exact hh
    have hh := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 2)).mpr he
    rw [Real.exp_neg]
    linarith
  have hc : 0 < c := Real.toNNReal_pos.mpr hc0
  have hC : 0 < C := Real.toNNReal_pos.mpr (by positivity)
  obtain ⟨Aplus,Aminus,d,e,_,_,hprod,hEquiv,_,hMono,hPos,hV⟩ :=
    Kyprianou.Ch07.centeredUnitBandTwoSidedVigonMomentComparisonV1 Q Y b' M hY hNC hTY hUV hMS hInt hMean
  have hMm : Measurable Aminus := hMono.measurable
  have hd := hEquiv.mp hCre
  have he : e = 0 := (mul_eq_zero.mp hprod).resolve_left hd.ne'
  have hP : Pi.restrict H ≤ M.restrict H := by
    have hh : Pi.restrict B ≤ M :=
      (Measure.le_add_right (le_refl (Pi.restrict B))).trans (Measure.le_add_right (le_refl _))
    have hg : H ⊆ B := fun z hz => ⟨by linarith [hz.1],hz.2⟩
    have h := Measure.restrict_mono (s := H) subset_rfl hh
    rwa [Measure.restrict_restrict_of_subset hg] at h
  have hMain :
      (c:ENNReal)*(∫⁻ t in H, ENNReal.ofReal (t^2/Aminus t) ∂M) ≤ ENNReal.ofReal (Aplus 1) := by
    have hi : (∫⁻ t in H, ENNReal.ofReal (t^2/Aminus t) ∂M) =
        ∫⁻ t in H, ENNReal.ofReal (t*min 1 t/Aminus t) ∂M := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := M) (measurableSet_Ioc : MeasurableSet H)] with t ht
      rw [min_eq_right ht.2, pow_two]
    rw [hi, show (c:ENNReal) = ENNReal.ofReal ((1/2-Real.exp (-1))/4) from rfl]
    exact (le_add_of_nonneg_left (show (0:ENNReal) ≤ ENNReal.ofReal d from bot_le)).trans
      (hV 1 zero_le_one).1
  have hMinus (t : ℝ) (ht : t ∈ H) :
      ENNReal.ofReal (Aminus t) ≤ (C:ENNReal)*(∫⁻ z in H, ENNReal.ofReal (z*min t z/Aplus z) ∂W) := by
    change ENNReal.ofReal (Aminus t) ≤ ENNReal.ofReal (2*Real.exp 1)*_
    simpa [he,W,H] using (hV t ht.1.le).2.2.2
  have hNegId (t : ℝ) (ht : t ∈ H) :
      (∫⁻ z in H, ENNReal.ofReal (z*min t z) ∂W) =
        (∫⁻ z in N, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi) + (Kn:ENNReal)*ENNReal.ofReal t := by
    have hpre : (fun z : ℝ => -z) ⁻¹' H = N := by
      ext z
      change (0 < -z ∧ -z ≤ 1) ↔ (-1 ≤ z ∧ z < 0)
      constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
    have hRN : M.restrict N = Pi.restrict N + (Kn:ENNReal) • Measure.dirac (-1) := by
      have hsub : N ⊆ B := fun z hz => ⟨hz.1,by linarith [hz.2]⟩
      simp [M,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_restrict_of_subset hsub,
        restrict_dirac, N,show ¬ (1:ℝ) < 0 by norm_num]
    have hm : Measurable (fun z : ℝ => ENNReal.ofReal (z*min t z)) := by fun_prop
    change (∫⁻ z in H, ENNReal.ofReal (z*min t z) ∂M.map (fun z : ℝ => -z)) = _
    rw [setLIntegral_map measurableSet_Ioc hm measurable_neg,hpre,hRN,lintegral_add_measure,
      lintegral_smul_measure,lintegral_dirac]
    simp [min_comm, min_eq_left ht.2]
  let G (t : ℝ) := ∫⁻ z in N, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi
  have hBoundG (t : ℝ) (ht : t ∈ H) :
      ENNReal.ofReal t * G 1 ≤ G t := by
    dsimp only [G]
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ico : MeasurableSet N)] with z hz
    have hn : 0 ≤ -z := by linarith [hz.2]
    have h1 : -z ≤ 1 := by linarith [hz.1]
    have hm : t*(-z) ≤ min (-z) t :=
      le_min (mul_le_of_le_one_left hn ht.2) (mul_le_of_le_one_right ht.1.le h1)
    rw [← ENNReal.ofReal_mul ht.1.le]
    apply ENNReal.ofReal_le_ofReal
    rw [min_eq_left h1,← mul_assoc, mul_comm t (-z),mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hn
  have hGpos : 0 < G 1 := by
    by_contra! h0
    have hz0 : G 1 = 0 := le_antisymm h0 bot_le
    have hGzero (t : ℝ) (ht : t ∈ H) : G t = 0 := by
      apply le_antisymm _ bot_le
      change G t ≤ (0:ENNReal)
      rw [← hz0]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ico : MeasurableSet N)] with z hz
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min_left _ ht.2)
        (by linarith [hz.2]))
    let L : NNReal := C * (d⁻¹).toNNReal * Kn
    have hAl (t : ℝ) (ht : t ∈ H) : ENNReal.ofReal (Aminus t) ≤ (L:ENNReal)*ENNReal.ofReal t := by
      apply (hMinus t ht).trans
      have hle : (∫⁻ z in H, ENNReal.ofReal (z*min t z/Aplus z) ∂W) ≤
          ENNReal.ofReal d⁻¹ * (∫⁻ z in H, ENNReal.ofReal (z*min t z) ∂W) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := W) (measurableSet_Ioc : MeasurableSet H)] with z hz
        have hdz := (hPos z hz.1).1
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm (d⁻¹),← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (mul_nonneg hz.1.le (le_min ht.1.le hz.1.le)) hd hdz
      rw [hNegId t ht, show (∫⁻ z in N, ENNReal.ofReal ((-z)*min (-z) t) ∂Pi) = 0 from hGzero t ht,
        zero_add] at hle
      calc
        _ ≤ (C:ENNReal) * (ENNReal.ofReal d⁻¹ * ((Kn:ENNReal) * ENNReal.ofReal t)) := by gcongr
        _ = _ := by simp only [L,ENNReal.coe_mul,ENNReal.ofNNReal_toNNReal,mul_assoc]
    have hPosFinite : (∫⁻ t in H, ENNReal.ofReal t ∂Pi) < ⊤ := by
      have hJ : (∫⁻ t in H, ENNReal.ofReal (t^2/Aminus t) ∂M) < ⊤ := by
        by_contra! hf
        have hx := hMain
        rw [top_le_iff.mp hf, ENNReal.mul_top (by exact_mod_cast hc.ne')] at hx
        exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
      have hf : (L:ENNReal)*(∫⁻ t in H, ENNReal.ofReal (t^2/Aminus t) ∂M) < ⊤ :=
        ENNReal.mul_lt_top ENNReal.coe_lt_top hJ
      apply lt_of_le_of_lt _ hf
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply (lintegral_mono' hP le_rfl).trans
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := M) (measurableSet_Ioc : MeasurableSet H)] with t ht
      rw [← ENNReal.ofReal_coe_nnreal]
      rw [← ENNReal.ofReal_mul L.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      have ha := (hPos t ht.1).2.2.2
      have hA := hAl t ht
      rw [← ENNReal.ofReal_coe_nnreal] at hA
      rw [← ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg ht.1.le)] at hA
      rw [← mul_div_assoc,le_div_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left hA ht.1.le]
    have haE := (lintegral_eq_zero_iff (f := fun z : ℝ => ENNReal.ofReal ((-z)*min (-z) 1))
      (by fun_prop)).mp hz0
    have hNegZero : (∫⁻ z in N, ENNReal.ofReal |z| ∂Pi) = 0 := by
      rw [← lintegral_zero]
      apply lintegral_congr_ae
      filter_upwards [haE,ae_restrict_mem (μ := Pi) (measurableSet_Ico : MeasurableSet N)] with z hz hn
      exact False.elim ((ENNReal.ofReal_pos.mpr (mul_pos (by linarith [hn.2])
        (lt_min (by linarith [hn.2]) zero_lt_one))).ne' hz)
    have hs : {z : ℝ | |z| < 1} ⊆ (H ∪ N) ∪ {0} := by
      intro z hz
      have ha := abs_lt.mp (show |z| < 1 from hz)
      rcases lt_trichotomy z 0 with h | rfl | h
      · exact Or.inl (Or.inr ⟨ha.1.le,h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨h,ha.2.le⟩)
    have hh := (Measure.restrict_mono hs (le_refl Pi)).trans ((Measure.restrict_union_le _ _).trans
      (add_le_add_left (Measure.restrict_union_le _ _) _))
    apply hUnboundedVariation ((lintegral_mono' hh le_rfl).trans_lt ?_)
    rw [lintegral_add_measure,lintegral_add_measure,hNegZero,add_zero]
    have hAbs : (∫⁻ z in H, ENNReal.ofReal |z| ∂Pi) = ∫⁻ z in H, ENNReal.ofReal z ∂Pi := by
      apply lintegral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz => by
        change ENNReal.ofReal |z| = ENNReal.ofReal z
        rw [abs_of_pos hz.1]
    rw [hAbs]
    exact ENNReal.add_lt_top.mpr ⟨hPosFinite,by simp⟩
  have hGfin : G 1 < ⊤ := by
    apply lt_of_le_of_lt _ hTriplet.2.1
    exact (lintegral_mono_ae (μ := Pi.restrict N) (by
      filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ico : MeasurableSet N)] with z hz
      have hn : -z ≤ 1 := by linarith [hz.1]
      rw [min_eq_left hn,min_eq_right (by nlinarith [hz.1,hz.2] : z^2 ≤ 1)]
      rw [neg_mul_neg,pow_two])).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  let D : NNReal := 1 + ((Kn:ENNReal)/G 1).toNNReal
  have hD : 0 < D := by positivity
  refine ⟨M,W,Aplus,Aminus,d,c,C,D,hd,hc,hC,hD,hMono.measurable,hP,
    fun t ht => ⟨(hPos t ht.1).1,(hPos t ht.1).2.2.2⟩,hMinus,?_,hMain⟩
  intro t ht
  rw [hNegId t ht]
  change G t + (Kn:ENNReal)*ENNReal.ofReal t ≤ (D:ENNReal)*G t
  have hRat : (Kn:ENNReal)/G 1 < ⊤ := ENNReal.div_lt_top ENNReal.coe_ne_top hGpos.ne'
  have hCoD : (D:ENNReal) = 1+(Kn:ENNReal)/G 1 := by
    change (↑(1+((Kn:ENNReal)/G 1).toNNReal : NNReal):ENNReal) = _
    rw [ENNReal.coe_add,ENNReal.coe_one,ENNReal.coe_toNNReal hRat.ne]
  rw [hCoD,add_mul,one_mul]
  apply add_le_add_right
  calc
    _ = ((Kn:ENNReal)/G 1)*(ENNReal.ofReal t*G 1) := by
      rw [← mul_left_comm,ENNReal.div_mul_cancel hGpos.ne' hGfin.ne,mul_comm]
    _ ≤ _ := by gcongr; exact hBoundG t ht
