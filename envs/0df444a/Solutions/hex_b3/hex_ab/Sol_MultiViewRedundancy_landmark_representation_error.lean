-- Prove2me | solution 1 for MultiViewRedundancy.landmark_representation_error
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:16:55.683484+00:00
-- url     : https://prove2.me/submissions/652ca9de-1fef-42c4-abba-102ac28d8a98

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z × ℝ)) [IsProbabilityMeasure ρ] (hY : MemLp (fun t => t.2.2) 2 ρ)
    (hac : lawXZ ρ ≪ (lawXZ ρ).fst.prod (lawXZ ρ).snd) (hV : landmarkVar ρ ≠ ⊤)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) (hm : ⌈Real.logb 2 (1 / δ)⌉₊ ≤ m) :
    Measure.pi (fun _ : Fin m => (lawXZ ρ).snd)
      {zs | ¬ ∃ w : Fin m → ℝ,
        ∫⁻ x, ENNReal.ofReal
            ((∑ i, w i * landmarkEmbedding (densityRatio (lawXZ ρ)) zs x i - muFn ρ x) ^ 2)
            ∂(lawXZ ρ).fst ≤
          ENNReal.ofReal (epsLm ρ ⌊(m : ℝ) / ⌈Real.logb 2 (1 / δ)⌉₊⌋₊)} ≤ ENNReal.ofReal δ := by
  classical
  let ν := lawXZ ρ
  let K := ν.condKernel
  let Q := Kernel.const X ν.snd
  have hprod : Measure.compProd ν.fst Q = ν.fst.prod ν.snd := Measure.compProd_const
  have hdis : Measure.compProd ν.fst K = ν := ν.disintegrate _
  have hca : Measure.compProd ν.fst K ≪ Measure.compProd ν.fst Q := by
    rwa [hdis,hprod]
  have hk : ∀ᵐ x ∂ν.fst, K x ≪ Q x := hca.kernel_of_compProd
  have heq : K =ᵐ[ν.fst] Q.withDensity (K.rnDeriv Q) :=
    hk.mono fun x hx => (Kernel.withDensity_rnDeriv_eq hx).symm
  let P := ν.fst.prod ν.snd
  let d := fun p : X × Z => K.rnDeriv Q p.1 p.2
  have hd : Measurable d := K.measurable_rnDeriv Q
  have hν : P.withDensity d = ν := by
    change (ν.fst.prod ν.snd).withDensity d = ν
    rw [← hprod, ← Measure.compProd_withDensity (K.measurable_rnDeriv Q),
      ← Measure.compProd_congr heq,hdis]
  have hfinite : IsFiniteMeasure (P.withDensity d) := hν ▸ inferInstance
  have hrd : ν.rnDeriv P =ᵐ[P] d := by
    nth_rw 1 [← hν]
    exact Measure.rnDeriv_withDensity P hd
  have hslice : ∀ᵐ x ∂ν.fst, ∀ᵐ z ∂ν.snd,
      ν.rnDeriv P (x,z) = (K x).rnDeriv ν.snd z := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrd] with x hx
    have h1 : (fun z => ν.rnDeriv P (x,z)) =ᵐ[ν.snd] K.rnDeriv Q x := hx
    have h2 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := Q) (a := x)
    simp only [Q,Kernel.const_apply,Filter.EventuallyEq] at h2
    filter_upwards [h1,h2] with z hz hz2
    exact hz.trans hz2
  have unbiased : ∀ᵐ x ∂ν.fst, (∫ z, regZ ρ z * densityRatio ν x z ∂ν.snd) = muFn ρ x := by
    filter_upwards [hslice,hk] with x hx hax
    calc
      _ = ∫ z, ((K x).rnDeriv ν.snd z).toReal * regZ ρ z ∂ν.snd := by
        apply integral_congr_ae
        filter_upwards [hx] with z hz
        change _ * (ν.rnDeriv P (x,z)).toReal = _
        rw [hz,mul_comm]
      _ = _ := integral_toReal_rnDeriv_mul (show K x ≪ ν.snd from hax)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  let T := fun p : X × Z => regZ ρ p.2 * densityRatio ν p.1 p.2
  have hr : StronglyMeasurable (regZ ρ) := stronglyMeasurable_id.integral_kernel
  have hT : Measurable T := (hr.measurable.comp measurable_snd).mul
    (Measure.measurable_rnDeriv ν P).ennreal_toReal
  have hL : MemLp T 2 P := (evariance_lt_top_iff_memLp hT.aestronglyMeasurable).1
    (lt_top_iff_ne_top.2 hV)
  have hsx (x : X) : Measurable (fun z => T (x,z)) := hT.comp measurable_prodMk_left
  have hsections : ∀ᵐ x ∂ν.fst, MemLp (fun z => T (x,z)) 2 ν.snd := by
    filter_upwards [(integrable_prod_iff hL.integrable_sq.1).1 hL.integrable_sq |>.1] with x hx
    exact (memLp_two_iff_integrable_sq (hsx x).aestronglyMeasurable).2 hx
  let c := ∫ p, T p ∂P
  have hvbound : (∫⁻ x, evariance (fun z => T (x,z)) ν.snd ∂ν.fst) ≤ landmarkVar ρ := by
    change _ ≤ evariance T (ν.fst.prod ν.snd)
    rw [evariance_eq_lintegral_ofReal, lintegral_prod _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [hsections] with x hx
    let f := fun z => T (x,z)
    have hf : MemLp f 2 ν.snd := hx
    have hc : MemLp (fun z => f z - c) 2 ν.snd := hf.sub (memLp_const c)
    change evariance f ν.snd ≤ ∫⁻ z, ENNReal.ofReal ((f z - c)^2) ∂ν.snd
    rw [← ofReal_variance hf, ← ofReal_integral_eq_lintegral_ofReal hc.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← variance_sub_const hf.1 c]
    exact variance_le_expectation_sq hc.1
  let k := ⌈Real.logb 2 (1 / δ)⌉₊
  let n := ⌊(m : ℝ) / k⌋₊
  have hkpos : 0 < k := Nat.ceil_pos.2 (Real.logb_pos (by norm_num)
    ((lt_div_iff₀ hδ0).2 (by simpa using hδ1)))
  have hkR : (0:ℝ) < k := by exact_mod_cast hkpos
  have hn : 1 ≤ n := Nat.le_floor ((le_div_iff₀ hkR).2 (by simpa using
    (show (k:ℝ) ≤ m by exact_mod_cast hm)))
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let B := Measure.pi (fun _ : Fin n => ν.snd)
  let avg (x : X) (v : Fin n → Z) := (n:ℝ)⁻¹ * ∑ i, T (x,v i)
  have hmoment : ∀ᵐ x ∂ν.fst,
      (∫⁻ v, ENNReal.ofReal ((avg x v - muFn ρ x)^2) ∂B) =
        evariance (fun z => T (x,z)) ν.snd / n := by
    filter_upwards [unbiased,hsections] with x hu hx
    let f := fun z => T (x,z)
    let g := fun (i : Fin n) (v : Fin n → Z) => f (v i)
    have hg (i : Fin n) : MemLp (g i) 2 B :=
      hx.comp_measurePreserving (measurePreserving_eval _ i)
    have hs : MemLp (∑ i, g i) 2 B := memLp_finsetSum' _ fun i _ => hg i
    have ha : MemLp (avg x) 2 B := by
      simpa [avg, g, f, Finset.sum_apply] using hs.const_mul ((n:ℝ)⁻¹)
    have hgi (i : Fin n) : ∫ v, g i v ∂B = muFn ρ x := by
      rw [← hu]
      have he := (measurePreserving_eval (fun _ : Fin n => ν.snd) i).map_eq
      exact (integral_map_of_stronglyMeasurable (measurable_pi_apply i)
        (hsx x).stronglyMeasurable).symm.trans (congrArg (fun μ => ∫ z, f z ∂μ) he)
    have hmean : ∫ v, avg x v ∂B = muFn ρ x := by
      unfold avg
      rw [integral_const_mul, integral_finsetSum]
      · change (n:ℝ)⁻¹ * ∑ i, (∫ v, g i v ∂B) = _
        simp [hgi, hnR.ne']
      · exact fun i _ => (hg i).integrable (by norm_num)
    have hvar : variance (avg x) B = variance f ν.snd / n := by
      change variance (fun v => (n:ℝ)⁻¹ * ∑ i, f (v i)) B = _
      rw [variance_const_mul]
      have hp := variance_sum_pi (μ := fun _ : Fin n => ν.snd)
        (X := fun _ => f) (fun _ => hx)
      simp at hp
      rw [show (fun v : Fin n → Z => ∑ i, f (v i)) = ∑ i, g i by ext v; simp [g]]
      rw [show variance (∑ i, g i) B = _ from hp]
      field_simp
    rw [← hmean, ← evariance_eq_lintegral_ofReal, ← ofReal_variance ha, hvar,
      ENNReal.ofReal_div_of_pos hnR, ofReal_variance hx]
    simp
  let loss (v : Fin n → Z) := ∫⁻ x, ENNReal.ofReal ((avg x v - muFn ρ x)^2) ∂ν.fst
  have hmu : Measurable (muFn ρ) := hr.integral_kernel.measurable
  have hfun : Measurable (fun p : (Fin n → Z) × X =>
      ENNReal.ofReal ((avg p.2 p.1 - muFn ρ p.2)^2)) := by
    unfold avg
    fun_prop
  have hloss : Measurable loss := hfun.lintegral_prod_right'
  let q := landmarkVar ρ / (n:ℝ≥0∞)
  have hfirst : ∫⁻ v, loss v ∂B ≤ q := by
    unfold loss
    rw [lintegral_lintegral_swap hfun.aemeasurable, lintegral_congr_ae hmoment]
    simp only [q,div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp [show n ≠ 0 by omega])]
    exact mul_le_mul_of_nonneg_right hvbound bot_le
  have hqreal : ENNReal.ofReal (epsLm ρ n) = 2*q := by
    simp [epsLm,q,ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_mul,
      ENNReal.ofReal_toReal hV, mul_div_assoc]
  let bad := {v | ENNReal.ofReal (epsLm ρ n) < loss v}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const hloss
  have hmark : B bad ≤ 1/2 := by
    by_cases hz : q = 0
    · have hae := (lintegral_eq_zero_iff hloss).1 (le_zero_iff.1 (hfirst.trans_eq hz))
      have hnull : B bad = 0 := by
        apply measure_mono_null _ (ae_iff.1 hae)
        intro v hv he
        change ENNReal.ofReal _ < loss v at hv
        rw [he] at hv
        exact (not_lt_of_ge bot_le) hv
      simp [hnull]
    have hfin : q ≠ ⊤ := ENNReal.div_ne_top hV (by simp [show n ≠ 0 by omega])
    have hpos : 2*q ≠ 0 := mul_ne_zero (by norm_num) hz
    have htop : 2*q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfin
    calc
      B bad ≤ B {v | 2*q ≤ loss v} := measure_mono fun v hv => (hqreal ▸ hv : 2*q < loss v).le
      _ ≤ _ := meas_ge_le_lintegral_div hloss.aemeasurable hpos htop
      _ ≤ q/(2*q) := ENNReal.div_le_div_right hfirst _
      _ = 1/2 := by
        rw [ENNReal.eq_div_iff (by norm_num) (by norm_num), ← mul_div_assoc,
          ENNReal.div_self hpos htop]
  have hkn : k*n ≤ m := by
    have h := (le_div_iff₀ hkR).1 (Nat.floor_le (show 0 ≤ (m:ℝ)/k by positivity))
    rw [mul_comm] at h
    exact_mod_cast h
  obtain ⟨e⟩ : Nonempty ((Fin k × Fin n) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hkn)
  let M := Measure.pi (fun _ : Fin m => ν.snd)
  let C := Measure.pi (fun _ : Fin k => B)
  let F := Measure.pi (fun _ : Fin k × Fin n => ν.snd)
  let take (v : Fin m → Z) (a : Fin k × Fin n) := v (e a)
  let flat (v : Fin k → Fin n → Z) (a : Fin k × Fin n) := v a.1 a.2
  have mt : Measurable take := by dsimp [take]; fun_prop
  have mf : Measurable flat := by dsimp [flat]; fun_prop
  have ht : M.map take = F := by
    have hi : iIndepFun (fun (i : Fin m) (v : Fin m → Z) => v i) M :=
      iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
    have hi' := iIndepFun.precomp e.injective hi
    have hh := iIndepFun.map_fun_eq_pi_map (fun a => (measurable_pi_apply (e a)).aemeasurable) hi'
    exact hh.trans (congrArg Measure.pi (funext fun a =>
      (measurePreserving_eval (fun _ : Fin m => ν.snd) (e a)).map_eq))
  have hf : C.map flat = F := by
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply mf (MeasurableSet.univ_pi hs)]
    have he : flat ⁻¹' (Set.univ.pi s) = Set.univ.pi
        (fun j => Set.univ.pi (fun i => s (j,i))) := by
      ext v
      simp [flat, Set.mem_pi]
    rw [he, Measure.pi_pi, Fintype.prod_prod_type]
    simp only [B,Measure.pi_pi]
  let block (j : Fin k) (v : Fin k × Fin n → Z) (i : Fin n) := v (j,i)
  let D := ⋂ j : Fin k, block j ⁻¹' bad
  have hD : MeasurableSet D := MeasurableSet.iInter fun j =>
    hbad.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (j,i))
  have hall : M (take ⁻¹' D) = (B bad)^k := by
    rw [← Measure.map_apply mt hD, ht, ← hf, Measure.map_apply mf hD]
    change C (flat ⁻¹' D) = _
    have he : flat ⁻¹' D = Set.univ.pi (fun _ : Fin k => bad) := by
      ext v
      simp only [D,Set.mem_preimage,Set.mem_iInter,Set.mem_univ_pi]
      rfl
    simp [he,C,Measure.pi_pi]
  have hδ : (1/2:ℝ≥0∞)^k ≤ ENNReal.ofReal δ := by
    have hpow : 1/δ ≤ (2:ℝ)^k := by
      calc
        _ = (2:ℝ)^Real.logb 2 (1/δ) := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2:ℝ)^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have hreal : (1/2:ℝ)^k ≤ δ := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      simpa [mul_comm] using (div_le_iff₀ hδ0).1 hpow
    convert ENNReal.ofReal_le_ofReal hreal using 1
    rw [ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  refine le_trans (measure_mono (t := take ⁻¹' D) ?_) ?_
  · intro zs hz
    apply Set.mem_iInter.2
    intro j
    by_contra h
    change ¬ ENNReal.ofReal (epsLm ρ n) < loss (fun i => take zs (j,i)) at h
    let w (l : Fin m) := ∑ i : Fin n, if e (j,i) = l then regZ ρ (zs l) / n else 0
    apply hz
    refine ⟨w, le_trans ?_ (le_of_not_gt h)⟩
    apply le_of_eq
    apply lintegral_congr
    intro x
    have hh : ∑ l, w l * landmarkEmbedding (densityRatio ν) zs x l =
        avg x (fun i => take zs (j,i)) := by
      simp only [w,Finset.sum_mul, landmarkEmbedding]
      rw [Finset.sum_comm]
      simp [ite_mul, Finset.mul_sum, avg, take, T, div_eq_inv_mul, mul_assoc]
    change ENNReal.ofReal ((_ - _)^2) = ENNReal.ofReal ((avg x _ - _)^2)
    rw [hh]
  · rw [hall]
    exact (pow_le_pow_left' hmark k).trans hδ

end MultiViewRedundancy
