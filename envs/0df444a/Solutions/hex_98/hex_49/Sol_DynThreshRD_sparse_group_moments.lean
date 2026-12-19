-- Prove2me | solution 1 for DynThreshRD.sparse_group_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:48.68179+00:00
-- url     : https://prove2.me/submissions/b7171c60-8179-4e1e-b65c-6e6e08506290

import Theorems.hex_70.hex_52.Thm_DynThreshRD_sparse_window_integral
import Theorems.hex_6a.hex_b1.Thm_DynThreshRD_sparse_label_slice
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private lemma wt (t : ℕ) : 0 < width t := pow_pos (by norm_num) _
private lemma pos_t {t : ℕ} (ha : active t) : 0 < t := by obtain ⟨k,rfl⟩ := ha; cases k <;> simp [epoch]
private lemma gslot {t : ℕ} (ha : active t) (b : Bool) : slot (groupLabel t b) = t := by
  have he : groupLabel t b / 2 = t := by cases b <;> simp [groupLabel] <;> omega
  simp [slot,he,ha]
private lemma mK : Continuous triangle := continuous_const.max (continuous_const.sub continuous_abs)
private lemma mMult (i : Option (Fin 3)) : Measurable (mult i) := by
  have ma : Measurable (fun u : ℝ => if 0 ≤ u then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  cases i with
  | none => exact measurable_const
  | some i => fin_cases i; exacts [ma,measurable_id,ma.mul measurable_id]
private lemma prod_le {a u : ℝ} (ha : |a| ≤ 1) (i : Option (Fin 3)) :
    |triangle u * i.elim 1 (![a,u,a*u] : Fin 3 → ℝ)| ≤ 1 := by
  by_cases hu : |u| ≤ 1
  · have hT : |triangle u| ≤ 1 := by rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (by linarith [abs_nonneg u])
    rw [abs_mul]; apply mul_le_one₀ hT (abs_nonneg _)
    cases i with
    | none => norm_num
    | some i => fin_cases i <;> simp [Matrix.cons_val] <;> first | exact ha | exact hu | exact mul_le_one₀ ha (abs_nonneg _) hu
  · simp [triangle,max_eq_left (by linarith : 1-|u| ≤ 0)]
private lemma ple (i : Option (Fin 3)) (u : ℝ) : |triangle u * mult i u| ≤ 1 := by
  apply prod_le; split_ifs <;> norm_num
private lemma measurable_Zt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Zt ω t) :=
  measurable_fst.comp (measurable_pi_apply (t + 1))
private lemma measurable_kw (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) : Measurable (kw K h c) := by
  unfold kw
  refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
  exact hK.measurable.comp (((measurable_ereal_toReal.sub_const c).abs).div_const h)
private lemma measurable_Kh (K : ℝ → ℝ) (h c : ℝ) (hK : Continuous K) (t : ℕ) :
    Measurable (fun ω : ℕ → Obs => Kh K h c (Zt ω t)) :=
  ((measurable_kw K h c hK).div_const h).comp (measurable_Zt t)
private lemma measurable_At (t : ℕ) : Measurable (fun ω : ℕ → Obs => At ω t) := by
  have h1 : Measurable (fun ω : ℕ → Obs => (ω (t + 1)).2.1) :=
    measurable_snd.fst.comp (measurable_pi_apply (t + 1))
  exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp h1
private lemma measurable_Yt (t : ℕ) : Measurable (fun ω : ℕ → Obs => Yt ω t) :=
  measurable_snd.snd.comp (measurable_pi_apply (t + 1))
private lemma measurable_Ut (h c : ℝ) (t : ℕ) : Measurable (fun ω : ℕ → Obs => Ut h c ω t) :=
  ((measurable_ereal_toReal.comp (measurable_Zt t)).sub_const c).div_const h
private lemma measurable_Xreg (h c : ℝ) (t : ℕ) (k : Fin 3) :
    Measurable (fun ω : ℕ → Obs => Xreg h c ω t k) := by
  fin_cases k
  · exact measurable_At t
  · exact measurable_Ut h c t
  · exact (measurable_At t).mul (measurable_Ut h c t)
private def raw (t : ℕ) (i : Option (Fin 3)) (ω : ℕ → Obs) :=
  kw triangle (width t) 0 (Zt ω t) * i.elim 1 (Xreg (width t) 0 ω t)
private lemma mr (t : ℕ) (i : Option (Fin 3)) : Measurable (raw t i) := by
  apply ((measurable_kw _ _ _ mK).comp (measurable_Zt t)).mul
  cases i with
  | none => exact measurable_const
  | some k => exact measurable_Xreg _ _ _ _
private lemma kr (t : ℕ) (ω : ℕ → Obs) : kw triangle (width t) 0 (Zt ω t) =
    if Zt ω t = ⊥ then 0 else triangle (Ut (width t) 0 ω t) := by
  unfold kw Ut zc
  simp [triangle,abs_div,abs_of_pos (wt t)]
private lemma br (t : ℕ) (i : Option (Fin 3)) (ω : ℕ → Obs) : |raw t i ω| ≤ 1 := by
  rw [raw,kr]; split_ifs
  · norm_num
  · apply prod_le; unfold At; split_ifs <;> norm_num
private lemma on_obs (t : ℕ) (ha : active t) (b : Bool) (i : Option (Fin 3)) (z : EReal) :
    raw t i (observations (groupLabel t b) z) =
      if z = ⊥ then 0 else triangle (z.toReal / width t) * mult i (z.toReal / width t) := by
  have ht := pos_t ha
  have e : observations (groupLabel t b) z (t+1) = (z,thr 0 z,ret t (groupLabel t b)) := by
    simp [observations,fill,marked,gslot ha,show ¬ t < 1 by omega]
  have ez : Zt (observations (groupLabel t b) z) t = z := congrArg Prod.fst e
  by_cases hb : z = ⊥
  · rw [raw,kr,ez,if_pos hb,if_pos hb,zero_mul]
  have ea : At (observations (groupLabel t b) z) t = if (0:ℝ) ≤ z.toReal / width t then 1 else 0 := by
    unfold At; rw [e]; unfold thr
    induction z using EReal.rec with
    | bot => exact (hb rfl).elim
    | top => simp
    | coe x => simp [le_div_iff₀ (wt t)]
  have eu : Ut (width t) 0 (observations (groupLabel t b) z) t = z.toReal / width t := by simp [Ut,zc,ez]
  rw [raw,kr,ez,eu]
  rw [if_neg hb,if_neg hb]; simp only [Xreg,ea,eu,mult,reg]
private lemma mass (t : ℕ) (b : Bool) :
    (1/2:ℝ)^(groupLabel t b)*(1/2) = width t ^ 2 * (if b then 1/4 else 1/2) := by
  cases b <;> simp [groupLabel,width,pow_add,pow_mul,← pow_mul,Nat.mul_comm t 2] <;> ring
private lemma mA (t : ℕ) (b : Bool) : MeasurableSet {ω | ⌊Yt ω 0⌋₊ = groupLabel t b} :=
  measurableSet_eq_fun (measurable_Yt 0).nat_floor measurable_const
private lemma eqpow (t : ℕ) (ha : active t) (b : Bool) (i : Option (Fin 3)) (p : ℕ) (hp : p ≠ 0) :
    (∫ ω, unitMoment t b i ω ^ p ∂law model 0) =
      (width t ^ 3)⁻¹ ^ p * (width t ^ 3 *
        ((if b then 1/4 else 1/2) * ∫ u, profile b u * (triangle u * mult i u)^p)) := by
  let A := {ω | ⌊Yt ω 0⌋₊ = groupLabel t b}
  let F (u : ℝ) := (triangle u * mult i u)^p
  have mf : Measurable F := (mK.measurable.mul (mMult i)).pow_const p
  have bf : ∃ C, ∀ u, |F u| ≤ C := ⟨1,fun u => by dsimp [F]; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ple i u)⟩
  have sf (u : ℝ) (hu : 1 < |u|) : F u = 0 := by simp [F,triangle,max_eq_left (by linarith : 1 - |u| ≤ 0),zero_pow hp]
  have eq (ω : ℕ → Obs) : unitMoment t b i ω ^ p = (width t ^ 3)⁻¹ ^ p *
      A.indicator (fun ω => raw t i ω ^ p) ω := by
    by_cases h : ⌊Yt ω 0⌋₊ = groupLabel t b
    · rw [indicator_of_mem (show ω ∈ A from h),unitMoment,if_pos h,←mul_pow,raw,Kh]; ring
    · simp [A,unitMoment,indicator,h,zero_pow hp]
  simp_rw [eq]
  rw [integral_const_mul,integral_indicator (mA t b),sparse_label_slice,integral_smul_measure]
  have mo : Measurable (observations (groupLabel t b)) := measurable_fill _ _
  rw [integral_map mo.aemeasurable ((mr t i).pow_const p).aestronglyMeasurable]
  simp only [on_obs t ha b i]
  have hr (z : EReal) : (if z = ⊥ then 0 else triangle (z.toReal / width t)*mult i (z.toReal / width t))^p =
      if z = ⊥ then 0 else F (z.toReal/width t) := by split_ifs <;> simp [F,zero_pow hp]
  simp_rw [hr]
  rw [sparse_window_integral t ha b F mf bf sf,ENNReal.toReal_ofReal (by positivity),mass,smul_eq_mul]
  dsimp [F]; ring
theorem solution (t : ℕ) (ha : active t) (b : Bool) (i : Option (Fin 3)) :
    Measurable (unitMoment t b i) ∧ Integrable (fun ω => unitMoment t b i ω ^ 2) (law model 0) ∧
    (∫ ω, unitMoment t b i ω ∂law model 0) = groupMoment b i ∧
    (∫ ω, unitMoment t b i ω ^2 ∂law model 0) =
      ((if b then 1/4 else 1/2) * ∫ u, profile b u * (triangle u * mult i u)^2) / width t ^ 3 := by
  have he (ω : ℕ → Obs) : unitMoment t b i ω =
      if ⌊Yt ω 0⌋₊ = groupLabel t b then raw t i ω / width t ^ 3 else 0 := by
    unfold unitMoment raw Kh; split_ifs <;> ring
  have mm : Measurable (unitMoment t b i) := (funext he) ▸ Measurable.ite (mA t b) ((mr t i).div_const _) measurable_const
  refine ⟨mm,Integrable.of_bound (mm.pow_const 2).aestronglyMeasurable ((1/width t^3)^2) (.of_forall fun ω => ?_),?_,?_⟩
  · rw [Real.norm_eq_abs,abs_pow,he]; split_ifs
    · rw [abs_div,abs_of_pos (pow_pos (wt t) 3)]; exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (pow_nonneg (wt t).le 3)) (div_le_div_of_nonneg_right (br t i ω) (pow_nonneg (wt t).le 3)) 2
    · simp; positivity
  · have h := eqpow t ha b i 1 (by decide)
    simp only [pow_one,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero 3 (wt t).ne'),one_mul] at h
    exact h
  · rw [eqpow t ha b i 2 (by decide)]
    field_simp [(wt t).ne'] <;> ring
