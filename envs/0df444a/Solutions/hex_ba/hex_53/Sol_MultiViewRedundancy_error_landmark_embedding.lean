-- Prove2me | solution 1 for MultiViewRedundancy.error_landmark_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:22:08.877168+00:00
-- url     : https://prove2.me/submissions/e7c3b679-56fe-4e54-a0fe-25cff57b1a9b

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z × ℝ)) [IsProbabilityMeasure ρ] (hY : ∀ᵐ t ∂ρ, |t.2.2| ≤ 1)
    (hac : lawXZ ρ ≪ (lawXZ ρ).fst.prod (lawXZ ρ).snd)
    (f : X → Z → ℝ) (hf : Measurable (Function.uncurry f)) (G : ℝ)
    (hGs : ∀ᵐ p ∂(lawXZ ρ).fst.prod (lawXZ ρ).snd, densityRatio (lawXZ ρ) p.1 p.2 ≤ G)
    (hGf : ∀ᵐ p ∂(lawXZ ρ).fst.prod (lawXZ ρ).snd, Real.exp (f p.1 p.2) ≤ G)
    (hint : Integrable (fun t => Real.log (1 + Real.exp (-(t.2.2 * f t.1 t.2.1))))
      (contrastDist (lawXZ ρ)))
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (m : ℕ) (hm : ⌈Real.logb 2 (1 / δ)⌉₊ ≤ m) :
    Measure.pi (fun _ : Fin m => (lawXZ ρ).snd)
      {zs | ¬ risk ρ (landmarkEmbedding (fun x z => Real.exp (f x z)) zs) ≤
          ENNReal.ofReal (2 * epsLm ρ ⌊(m : ℝ) / ⌈Real.logb 2 (1 / δ)⌉₊⌋₊ +
            4 * (1 + G) ^ 2 * Real.sqrt (2 * epsOptLm (lawXZ ρ) f *
              epsLm ρ ⌊(m : ℝ) / ⌈Real.logb 2 (1 / δ)⌉₊⌋₊) +
            16 * (1 + G) ^ 4 * epsOptLm (lawXZ ρ) f)} ≤ ENNReal.ofReal δ := by
  classical
  let g := fun x z => Real.exp (f x z)
  let e := epsOptLm (lawXZ ρ) f
  have scalar (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (haG : a ≤ G) (hbG : b ≤ G) :
      2*(b-a)^2 ≤ (1+G)^4 * (((1+a)*Real.log (1+b)-a*Real.log b) -
        ((1+a)*Real.log (1+a)-a*Real.log a)) := by
    clear * - ha hb haG hbG
    let C := (1+G)^4
    let F (x : ℝ) := C*((1+a)*Real.log (1+x)-a*Real.log x)-2*(x-a)^2
    let D (x : ℝ) := (x-a)*(C/(x*(1+x))-4)
    have der (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x := by
      have h1 : 1+x ≠ 0 := by linarith
      have H := ((((hasDerivAt_id x).const_add 1).log h1).const_mul (1+a)).sub
        ((Real.hasDerivAt_log hx.ne').const_mul a)
      apply HasDerivAt.congr_deriv ((H.const_mul C).sub ((((hasDerivAt_id x).sub_const a).pow 2).const_mul 2))
      dsimp [D]
      field_simp
      <;> ring
    have coeff (x : ℝ) (hx : 0 < x) (hxG : x ≤ G) : 0 ≤ C/(x*(1+x))-4 := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (by positivity)).2
      have hG : 0 ≤ G := hx.le.trans hxG
      have h1 := mul_le_mul hxG (show 1+x ≤ 1+G by linarith) (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ G)
      dsimp [C]
      nlinarith [sq_nonneg (G-1), show 0 ≤ G^3 by positivity, show 0 ≤ G^4 by positivity]
    have cont (l u : ℝ) (hl : 0 ≤ l) (hal : a = 0 ∨ 0 < l) : ContinuousOn F (Set.Icc l u) := by
      intro x hx
      have hx0 := hx.1
      rcases hal with rfl | hl'
      · simp only [F,zero_mul,sub_zero,add_zero,one_mul]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := linarith)
      · exact (der x (by linarith)).continuousAt.continuousWithinAt
    have hmin : F a ≤ F b := by
      rcases lt_trichotomy a b with h | rfl | h
      · obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_slope F D h
          (cont a b ha (eq_or_lt_of_le ha |>.imp Eq.symm id)) (fun x hx => der x (ha.trans_lt hx.1))
        have hs : 0 ≤ D x := mul_nonneg (sub_nonneg.mpr hx.1.le) (coeff x (ha.trans_lt hx.1) (hx.2.le.trans hbG))
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at H
        linarith [mul_nonneg hs (sub_nonneg.mpr h.le)]
      · exact le_rfl
      · obtain ⟨x,hx,H⟩ := exists_hasDerivAt_eq_slope F D h
          (cont b a hb.le (Or.inr hb)) (fun x hx => der x (hb.trans hx.1))
        have hs : D x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le) (coeff x (hb.trans hx.1) (hx.2.le.trans haG))
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at H
        linarith [mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr h.le)]
    dsimp [F,C] at hmin
    linarith only [hmin]
  have odds (a b : ℝ) (hb : 0 < b) :
      a*Real.log (1+1/b)+Real.log (1+b) = (1+a)*Real.log (1+b)-a*Real.log b := by
    rw [show 1+1/b = (1+b)/b by field_simp; ring,
      Real.log_div (by linarith) hb.ne']
    ring
  have scalarOdds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (haG : a ≤ G) (hbG : b ≤ G) :
      (b-a)^2 ≤ (1+G)^4 * ((a*Real.log (1+1/b)+Real.log (1+b)) -
        (a*Real.log (1+1/a)+Real.log (1+a))) / 2 := by
    rw [odds a b hb]
    have he : a*Real.log (1+1/a)+Real.log (1+a) = (1+a)*Real.log (1+a)-a*Real.log a := by
      rcases ha.eq_or_lt with h|h
      · simp [← h]
      · exact odds a a h
    rw [he]
    linarith only [scalar a b ha hb haG hbG]
  clear scalar odds
  let ν := lawXZ ρ
  let P := ν.fst.prod ν.snd
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  let A (p : X × Z) := densityRatio ν p.1 p.2
  let B (p : X × Z) := Real.exp (f p.1 p.2)
  have hA : Measurable A := (Measure.measurable_rnDeriv ν P).ennreal_toReal
  have hB : Measurable B := hf.exp
  have hA0 (p) : 0 ≤ A p := ENNReal.toReal_nonneg
  have hB0 (p) : 0 < B p := Real.exp_pos _
  have baselinePos : Integrable (fun p => A p * Real.log (1+1/A p)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hA0 p) (Real.log_nonneg (by
      have := hA0 p
      linarith [one_div_nonneg.mpr (hA0 p)])))]
    rcases (hA0 p).eq_or_lt with h|h
    · simp [← h]
    have H := Real.log_le_sub_one_of_pos (show 0 < 1+1/A p by positivity)
    calc
      _ ≤ A p * (1+1/A p-1) := mul_le_mul_of_nonneg_left H h.le
      _ = 1 := by field_simp; ring
  let pos (p : X × Z) := (p.1,p.2,(1:ℝ))
  let neg (p : X × Z) := (p.1,p.2,(-1:ℝ))
  have mp : Measurable pos := by dsimp [pos]; fun_prop
  have mn : Measurable neg := by dsimp [neg]; fun_prop
  have splitLoss (L : X × Z × ℝ → ℝ) (hL : Measurable L)
      (hp : Integrable (L ∘ pos) ν) (hn : Integrable (L ∘ neg) P) :
      (∫ t, L t ∂contrastDist ν) = (∫ p, A p * L (pos p) + L (neg p) ∂P)/2 := by
    have h1 := (integrable_map_measure hL.aestronglyMeasurable mp.aemeasurable).2 hp
    have h2 := (integrable_map_measure hL.aestronglyMeasurable mn.aemeasurable).2 hn
    have ip : Integrable (fun p => A p * L (pos p)) P := (integrable_toReal_rnDeriv_mul_iff hac).2 hp
    have inn : Integrable (fun p => L (neg p)) P := hn
    have val : (∫ p, A p * L (pos p) ∂P) = ∫ p, L (pos p) ∂ν := integral_toReal_rnDeriv_mul hac
    unfold contrastDist
    rw [integral_add_measure (h1.smul_measure (by simp)) (h2.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_map mp.aemeasurable hL.aestronglyMeasurable,
      integral_map mn.aemeasurable hL.aestronglyMeasurable, integral_add ip inn,val]
    norm_num [smul_eq_mul]
    <;> ring
  let L (t : X × Z × ℝ) := Real.log (1+Real.exp (-(t.2.2*f t.1 t.2.1)))
  let J (t : X × Z × ℝ) := Real.log (1+1/(A (t.1,t.2.1))^t.2.2)
  have hlm : Measurable L := by
    have hh := hf.comp (show Measurable (fun t : X × Z × ℝ => (t.1,t.2.1)) by fun_prop)
    change Measurable (fun t : X × Z × ℝ => Real.log (1+Real.exp (-(t.2.2*((Function.uncurry f ∘ (fun t : X × Z × ℝ => (t.1,t.2.1))) t)))))
    fun_prop
  have hjm : Measurable J := by dsimp [J]; fun_prop
  have hi : Integrable L ((2⁻¹ : ℝ≥0∞) • ν.map pos + (2⁻¹ : ℝ≥0∞) • P.map neg) := hint
  have hp := (integrable_map_measure hlm.aestronglyMeasurable mp.aemeasurable).1
    ((integrable_smul_measure (by norm_num) (by norm_num)).1 (integrable_add_measure.1 hi).1)
  have hn := (integrable_map_measure hlm.aestronglyMeasurable mn.aemeasurable).1
    ((integrable_smul_measure (by norm_num) (by norm_num)).1 (integrable_add_measure.1 hi).2)
  have jp : Integrable (J ∘ pos) ν := by
    apply (integrable_toReal_rnDeriv_mul_iff hac).1
    change Integrable (fun p => A p * J (pos p)) P
    simpa [J,pos] using baselinePos
  have jn : Integrable (J ∘ neg) P := by
    refine Integrable.of_bound (hjm.comp mn).aestronglyMeasurable G ?_
    filter_upwards [hGs] with p h
    change ‖Real.log (1+1/(A p)^(-1:ℝ))‖ ≤ G
    simp only [Real.rpow_neg_one,one_div,inv_inv,Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [hA0 p]))]
    exact (Real.log_le_sub_one_of_pos (by linarith [hA0 p] : 0 < 1+A p)).trans (by
      change A p ≤ G at h
      linarith)
  let gap (p : X × Z) := (A p * L (pos p) + L (neg p)) - (A p * J (pos p) + J (neg p))
  have ig : Integrable gap P := (((integrable_toReal_rnDeriv_mul_iff hac).2 hp).add hn).sub
    (((integrable_toReal_rnDeriv_mul_iff hac).2 jp).add jn)
  have eg : epsOptLm ν f = (∫ p, gap p ∂P)/2 := by
    change (∫ t, L t ∂contrastDist ν) - (∫ t, J t ∂contrastDist ν) = _
    rw [splitLoss L hlm hp hn,splitLoss J hjm jp jn]
    unfold gap
    have i1 : Integrable (fun p => A p * L (pos p) + L (neg p)) P := ((integrable_toReal_rnDeriv_mul_iff hac).2 hp).add hn
    have i2 : Integrable (fun p => A p * J (pos p) + J (neg p)) P := ((integrable_toReal_rnDeriv_mul_iff hac).2 jp).add jn
    rw [integral_sub i1 i2]
    ring
  have point : ∀ᵐ p ∂P, (B p-A p)^2 ≤ (1+G)^4 * gap p / 2 := by
    filter_upwards [hGs,hGf] with p ha hb
    simpa [B,gap,L,J,pos,neg,Real.exp_neg,Real.rpow_neg_one,one_div] using
      scalarOdds (A p) (B p) (hA0 p) (hB0 p) ha hb
  have iErr : Integrable (fun p => (B p-A p)^2) P := by
    apply ((ig.const_mul ((1+G)^4)).div_const 2).mono' (by fun_prop)
    filter_upwards [point] with p h
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (B p-A p))] using h
  have calibration : (∫ p, (B p-A p)^2 ∂P) ≤ (1+G)^4 * epsOptLm ν f := by
    rw [eg, ← mul_div_assoc, ← integral_const_mul, ← integral_div]
    exact integral_mono_ae iErr ((ig.const_mul _).div_const _) point
  clear scalarOdds splitLoss baselinePos ig eg point hi hp hn jp jn hlm hjm mp mn L J pos neg gap
  have hGpos : 0 < G := by
    obtain ⟨p,hp⟩ := hGf.exists
    exact (hB0 p).trans_le hp
  have he : 0 ≤ e := by
    have hh := (integral_nonneg (fun p : X × Z => sq_nonneg (B p-A p))).trans calibration
    exact nonneg_of_mul_nonneg_right hh (by positivity : 0 < (1+G)^4)
  have hr : StronglyMeasurable (regZ ρ) := stronglyMeasurable_id.integral_kernel
  have hrbound : ∀ᵐ z ∂ν.snd, |regZ ρ z| ≤ 1 := by
    let z (t : X × Z × ℝ) := t.2.1
    let y (t : X × Z × ℝ) := t.2.2
    have hz : Measurable z := measurable_fst.comp measurable_snd
    have hy : Integrable y ρ := Integrable.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable 1 hY
    have hb : ρ[y | MeasurableSpace.comap z inferInstance] =ᵐ[ρ] (regZ ρ ∘ z) := by
      simpa [regZ,condDistrib,y,z,Function.comp_def] using condExp_ae_eq_integral_condDistrib' hz hy
    have hmz : ν.snd = ρ.map z := by
      unfold ν lawXZ Measure.snd
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmz,ae_map_iff hz.aemeasurable (measurableSet_le hr.measurable.abs measurable_const)]
    filter_upwards [hb,ae_bdd_abs_condExp_of_ae_bdd_abs (m := MeasurableSpace.comap z inferInstance)
      (f := y) hY] with t ht ht'
    change _ = regZ ρ (z t) at ht
    rwa [← ht]
  have hrP : ∀ᵐ p ∂P, |regZ ρ p.2| ≤ 1 := (Measure.quasiMeasurePreserving_snd.ae hrbound)
  let W (p : X × Z) := regZ ρ p.2 * (B p-A p)
  have hW : Measurable W := (hr.measurable.comp measurable_snd).mul (hB.sub hA)
  have wbound : ∀ᵐ p ∂P, W p ^ 2 ≤ (B p-A p)^2 := by
    filter_upwards [hrP] with p h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,one_pow] at hh
    simpa [W,mul_pow] using mul_le_mul_of_nonneg_right hh (sq_nonneg (B p-A p))
  let E := ENNReal.ofReal ((1+G)^4*e)
  have wmoment : (∫⁻ p, ENNReal.ofReal (W p ^ 2) ∂P) ≤ E := by
    refine (lintegral_mono_ae (wbound.mono fun _ h => ENNReal.ofReal_le_ofReal h)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal iErr (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal calibration
  clear calibration iErr wbound
  let K := ν.condKernel
  let Q := Kernel.const X ν.snd
  have hprod : Measure.compProd ν.fst Q = ν.fst.prod ν.snd := Measure.compProd_const
  have hdis : Measure.compProd ν.fst K = ν := ν.disintegrate _
  have hca : Measure.compProd ν.fst K ≪ Measure.compProd ν.fst Q := by
    rwa [hdis,hprod]
  have hk : ∀ᵐ x ∂ν.fst, K x ≪ Q x := hca.kernel_of_compProd
  have heq : K =ᵐ[ν.fst] Q.withDensity (K.rnDeriv Q) :=
    hk.mono fun x hx => (Kernel.withDensity_rnDeriv_eq hx).symm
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
  let T := fun p : X × Z => regZ ρ p.2 * densityRatio ν p.1 p.2
  have hr : StronglyMeasurable (regZ ρ) := stronglyMeasurable_id.integral_kernel
  have hT : Measurable T := (hr.measurable.comp measurable_snd).mul
    (Measure.measurable_rnDeriv ν P).ennreal_toReal
  have hL : MemLp T 2 P := by
    apply MemLp.of_bound hT.aestronglyMeasurable G
    filter_upwards [hrP,hGs] with p h1 h2
    change |regZ ρ p.2 * A p| ≤ G
    rw [abs_mul,abs_of_nonneg (hA0 p)]
    simpa using mul_le_mul h1 h2 (hA0 p) zero_le_one
  have hV : landmarkVar ρ ≠ ⊤ := ((evariance_lt_top_iff_memLp hT.aestronglyMeasurable).2 hL).ne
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
  let blockLaw := Measure.pi (fun _ : Fin n => ν.snd)
  let avg (x : X) (v : Fin n → Z) := (n:ℝ)⁻¹ * ∑ i, T (x,v i)
  have hmoment : ∀ᵐ x ∂ν.fst,
      (∫⁻ v, ENNReal.ofReal ((avg x v - muFn ρ x)^2) ∂blockLaw) =
        evariance (fun z => T (x,z)) ν.snd / n := by
    filter_upwards [unbiased,hsections] with x hu hx
    let f := fun z => T (x,z)
    let g := fun (i : Fin n) (v : Fin n → Z) => f (v i)
    have hg (i : Fin n) : MemLp (g i) 2 blockLaw :=
      hx.comp_measurePreserving (measurePreserving_eval _ i)
    have hs : MemLp (∑ i, g i) 2 blockLaw := memLp_finsetSum' _ fun i _ => hg i
    have ha : MemLp (avg x) 2 blockLaw := by
      simpa [avg, g, f, Finset.sum_apply] using hs.const_mul ((n:ℝ)⁻¹)
    have hgi (i : Fin n) : ∫ v, g i v ∂blockLaw = muFn ρ x := by
      rw [← hu]
      have he := (measurePreserving_eval (fun _ : Fin n => ν.snd) i).map_eq
      exact (integral_map_of_stronglyMeasurable (measurable_pi_apply i)
        (hsx x).stronglyMeasurable).symm.trans (congrArg (fun μ => ∫ z, f z ∂μ) he)
    have hmean : ∫ v, avg x v ∂blockLaw = muFn ρ x := by
      unfold avg
      rw [integral_const_mul, integral_finsetSum]
      · change (n:ℝ)⁻¹ * ∑ i, (∫ v, g i v ∂blockLaw) = _
        simp [hgi, hnR.ne']
      · exact fun i _ => (hg i).integrable (by norm_num)
    have hvar : variance (avg x) blockLaw = variance f ν.snd / n := by
      change variance (fun v => (n:ℝ)⁻¹ * ∑ i, f (v i)) blockLaw = _
      rw [variance_const_mul]
      have hp := variance_sum_pi (μ := fun _ : Fin n => ν.snd)
        (X := fun _ => f) (fun _ => hx)
      simp at hp
      rw [show (fun v : Fin n → Z => ∑ i, f (v i)) = ∑ i, g i by ext v; simp [g]]
      rw [show variance (∑ i, g i) blockLaw = _ from hp]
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
  have hfirst : ∫⁻ v, loss v ∂blockLaw ≤ q := by
    unfold loss
    rw [lintegral_lintegral_swap hfun.aemeasurable, lintegral_congr_ae hmoment]
    simp only [q,div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp [show n ≠ 0 by omega])]
    exact mul_le_mul_of_nonneg_right hvbound bot_le
  have hqreal : ENNReal.ofReal (epsLm ρ n) = 2*q := by
    simp [epsLm,q,ENNReal.ofReal_div_of_pos hnR, ENNReal.ofReal_mul,
      ENNReal.ofReal_toReal hV, mul_div_assoc]
  let coord (z : Z) := ∫⁻ x, ENNReal.ofReal (W (x,z)^2) ∂ν.fst
  have mc : Measurable coord := (hW.pow_const 2).ennreal_ofReal.lintegral_prod_left'
  let disc (v : Fin n → Z) := ((n:ℝ≥0∞)⁻¹) * ∑ i, coord (v i)
  have md : Measurable disc := by dsimp [disc]; fun_prop
  have dfirst : ∫⁻ v, disc v ∂blockLaw ≤ E := by
    have hcoord (i : Fin n) : ∫⁻ v : Fin n → Z, coord (v i) ∂blockLaw = ∫⁻ z, coord z ∂ν.snd :=
      (measurePreserving_eval (fun _ : Fin n => ν.snd) i).lintegral_comp mc
    unfold disc
    rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum (f := fun (i : Fin n) (v : Fin n → Z) => coord (v i)) _ (fun i _ => mc.comp (measurable_pi_apply i))]
    simp only [hcoord,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,ENNReal.inv_mul_cancel (by simp [show n ≠ 0 by omega]) (by simp),one_mul]
    change (∫⁻ z, ∫⁻ x, ENNReal.ofReal (W (x,z)^2) ∂ν.fst ∂ν.snd) ≤ E
    rw [← lintegral_prod_symm _ (hW.pow_const 2).ennreal_ofReal.aemeasurable]
    exact wmoment
  let tot (v : Fin n → Z) := loss v + disc v
  have mtot : Measurable tot := hloss.add md
  have tf : ∫⁻ v, tot v ∂blockLaw ≤ q+E := by
    rw [show (∫⁻ v, tot v ∂blockLaw) = _ from lintegral_add_left hloss _]
    exact add_le_add hfirst dfirst
  let bad := {v | 2*(q+E) < tot v}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const mtot
  have hmark : blockLaw bad ≤ 1/2 := by
    by_cases hz : q+E = 0
    · have hae := (lintegral_eq_zero_iff mtot).1 (le_zero_iff.1 (tf.trans_eq hz))
      have hnull : blockLaw bad = 0 := by
        apply measure_mono_null _ (ae_iff.1 hae)
        intro v hv he
        change 2*(q+E) < tot v at hv
        rw [he] at hv
        exact (not_lt_of_ge bot_le) hv
      simp [hnull]
    have hfin : q+E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hV (by simp [show n ≠ 0 by omega]), ENNReal.ofReal_ne_top⟩
    have hpos : 2*(q+E) ≠ 0 := mul_ne_zero (by norm_num) hz
    have htop : 2*(q+E) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfin
    calc
      blockLaw bad ≤ blockLaw {v | 2*(q+E) ≤ tot v} := measure_mono (by
        intro v hv
        change 2*(q+E) ≤ tot v
        exact le_of_lt hv)
      _ ≤ _ := meas_ge_le_lintegral_div mtot.aemeasurable hpos htop
      _ ≤ (q+E)/(2*(q+E)) := ENNReal.div_le_div_right tf _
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
  let C := Measure.pi (fun _ : Fin k => blockLaw)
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
    simp only [blockLaw,Measure.pi_pi]
  let block (j : Fin k) (v : Fin k × Fin n → Z) (i : Fin n) := v (j,i)
  let D := ⋂ j : Fin k, block j ⁻¹' bad
  have hD : MeasurableSet D := MeasurableSet.iInter fun j =>
    hbad.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (j,i))
  have hall : M (take ⁻¹' D) = (blockLaw bad)^k := by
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
    change ¬ 2*(q+E) < tot (fun i => take zs (j,i)) at h
    let v (i : Fin n) := take zs (j,i)
    let w (l : Fin m) := ∑ i : Fin n, if e (j,i) = l then regZ ρ (zs l) / n else 0
    let shift (x : X) := (n:ℝ)⁻¹ * ∑ i, W (x,v i)
    have hh (x : X) : ∑ l, w l * landmarkEmbedding g zs x l = avg x v + shift x := by
      simp only [w,Finset.sum_mul,landmarkEmbedding]
      rw [Finset.sum_comm]
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      unfold avg shift
      rw [← mul_add,← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [T,W,A,B,g,v,take]
      ring
    have hj (x : X) : (shift x)^2 ≤ (n:ℝ)⁻¹ * ∑ i, W (x,v i)^2 := by
      have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
        (r := fun i => W (x,v i)) (f := fun _ => 1) (g := fun i => W (x,v i)^2)
        (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun i _ => by simp)
      simp at hh
      dsimp [shift]
      rw [mul_pow]
      calc
        _ ≤ ((n:ℝ)⁻¹)^2 * ((n:ℝ) * ∑ i, W (x,v i)^2) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
        _ = _ := by field_simp
    let U (x : X) := ENNReal.ofReal ((avg x v - muFn ρ x)^2)
    let R (x : X) := ((n:ℝ≥0∞)⁻¹) * ∑ i, ENNReal.ofReal (W (x,v i)^2)
    have mU : Measurable U := by
      have hm0 := hfun.comp (measurable_prodMk_left (β := X) (x := v))
      exact hm0
    have mW (i : Fin n) : Measurable (fun x => ENNReal.ofReal (W (x,v i)^2)) :=
      (hW.comp (measurable_id.prodMk measurable_const)).pow_const 2 |>.ennreal_ofReal
    have valR : ∫⁻ x, R x ∂ν.fst = disc v := by
      unfold R disc coord
      rw [lintegral_const_mul _ (by fun_prop),lintegral_finsetSum _ fun i _ => mW i]
    apply hz
    unfold risk
    refine (iInf_le _ w).trans ?_
    calc
      _ ≤ ∫⁻ x, 2*(U x + R x) ∂ν.fst := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ((∑ l, w l * landmarkEmbedding g zs x l - muFn ρ x)^2) ≤ _
        rw [hh]
        have bound : (avg x v + shift x - muFn ρ x)^2 ≤
            2*((avg x v - muFn ρ x)^2 + (n:ℝ)⁻¹ * ∑ i, W (x,v i)^2) := by
          nlinarith only [sq_nonneg (avg x v - muFn ρ x - shift x),hj x]
        convert ENNReal.ofReal_le_ofReal bound using 1
        dsimp [U,R]
        rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (by positivity),
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
        simp [ENNReal.ofReal_inv_of_pos hnR]
      _ = 2 * tot v := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left mU,valR]
      _ ≤ 2*(2*(q+E)) := mul_le_mul_of_nonneg_left (le_of_not_gt h) bot_le
      _ = 2*ENNReal.ofReal (epsLm ρ n) + 4*E := by rw [hqreal]; ring
      _ ≤ _ := by
        have hd' : 0 ≤ epsLm ρ n := by unfold epsLm; positivity
        have hk' : 0 ≤ (1+G)^4 * epsOptLm ν f := mul_nonneg (by positivity) he
        change 2*ENNReal.ofReal (epsLm ρ n) + 4*ENNReal.ofReal ((1+G)^4*epsOptLm ν f) ≤ _
        rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        change 2*epsLm ρ n + 4*((1+G)^4*epsOptLm ν f) ≤
          2*epsLm ρ n + 4*(1+G)^2*Real.sqrt (2*epsOptLm ν f*epsLm ρ n) + 16*(1+G)^4*epsOptLm ν f
        nlinarith only [hk',mul_nonneg (sq_nonneg (1+G)) (Real.sqrt_nonneg (2*epsOptLm ν f*epsLm ρ n))]
  · rw [hall]
    exact (pow_le_pow_left' hmark k).trans hδ

end MultiViewRedundancy
