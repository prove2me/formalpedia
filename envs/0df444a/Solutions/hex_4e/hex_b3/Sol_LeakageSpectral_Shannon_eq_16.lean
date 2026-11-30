-- Prove2me | solution 1 for LeakageSpectral.Shannon.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:51:37.489333+00:00
-- url     : https://prove2.me/submissions/904a4a57-4950-44f5-9f09-0619277f1e25

import Mathlib
import Definitions.hex_66.hex_fa.Def_LeakageSpectral_Shannon_Divergences
import Definitions.hex_1a.hex_f8.Def_LeakageSpectral_Shannon_JointLaw
import Definitions.hex_b0.hex_de.Def_LeakageSpectral_Shannon_ShareModel
section LSmodFourier
namespace LeakageSpectral.Shannon
open ComplexConjugate
theorem LSF_orth {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b : G) :
    ∑ ψ : AddChar G ℂ, ψ a * conj (ψ b) = if a = b then (Fintype.card G : ℂ) else 0 := by
  have h : ∀ ψ : AddChar G ℂ, ψ a * conj (ψ b) = ψ (a - b) := by
    intro ψ
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp_rw [h]
  rw [AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero]
theorem LSF_sum_nontrivial {G : Type*} [AddCommGroup G] [Fintype G] {M : Type*} [AddCommGroup M]
    (F : AddChar G ℂ → M) : ∑ w : NontrivialChar G, F w.1 = ∑ w, F w - F 0 := by
  classical
  rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : AddChar G ℂ))]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase 0) (p := fun w : AddChar G ℂ => w ≠ 0) (by simp)]
theorem LSF_card_nontrivial {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype.card (NontrivialChar G) = Fintype.card G - 1 := by
  classical
  have h := LSF_sum_nontrivial (G := G) (M := ℤ) (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, AddChar.card_eq] at h
  have h1 : 1 ≤ Fintype.card G := Fintype.card_pos
  omega
theorem LSF_dft_norm_le {G : Type*} [AddCommGroup G] [Fintype G] (p : G → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) (w : AddChar G ℂ) : ‖∑ a, (p a : ℂ) * w a‖ ≤ 1 := by
  calc ‖∑ a, (p a : ℂ) * w a‖ ≤ ∑ a, ‖(p a : ℂ) * w a‖ := norm_sum_le _ _
    _ = ∑ a, p a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp0 a)]
    _ = 1 := hp
theorem LSF_parseval_complex {G : Type*} [AddCommGroup G] [Fintype G] (h : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖∑ a, h a * ψ a‖ ^ 2 = (Fintype.card G : ℝ) * ∑ a, ‖h a‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hz : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [← Complex.ofReal_pow, hz, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ ψ : AddChar G ℂ, ∑ a, ∑ b, h a * ψ a * (conj (h b) * conj (ψ b))
      = ∑ a, ∑ b, h a * conj (h b) * ∑ ψ : AddChar G ℂ, ψ a * conj (ψ b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        ring
    _ = ∑ a, (Fintype.card G : ℂ) * (h a * conj (h a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [LSF_orth, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true]
        ring
theorem LSF_parseval {G : Type*} [AddCommGroup G] [Fintype G] (p : G → ℝ) (hp : ∑ a, p a = 1) :
    (∑ a, (p a - (Fintype.card G : ℝ)⁻¹) ^ 2 / (Fintype.card G : ℝ)⁻¹) =
      ∑ w : NontrivialChar G, ‖∑ a, (p a : ℂ) * w.1 a‖ ^ 2 := by
  classical
  set m : ℝ := (Fintype.card G : ℝ) with hm
  have hm0 : m ≠ 0 := by rw [hm]; exact_mod_cast Fintype.card_ne_zero
  let h : G → ℂ := fun a => ((p a - m⁻¹ : ℝ) : ℂ)
  have hP := LSF_parseval_complex h
  have hzero : ∑ a, h a * (0 : AddChar G ℂ) a = 0 := by
    simp only [h, AddChar.zero_apply, mul_one]
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, hp]
    simp [Finset.card_univ, hm]
  have hnz : ∀ w : NontrivialChar G, ∑ a, h a * w.1 a = ∑ a, (p a : ℂ) * w.1 a := by
    intro w
    have hw : ∑ a, w.1 a = 0 := by
      rw [AddChar.sum_eq_ite]; simp [w.2]
    simp only [h, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw,
      mul_zero, sub_zero]
  have hsplit := LSF_sum_nontrivial (G := G) (M := ℝ) (fun w => ‖∑ a, h a * w a‖ ^ 2)
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hsplit
  simp_rw [hnz] at hsplit
  rw [hsplit, hP]
  simp only [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, inv_inv]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hm]; ring
theorem LSF_inversion_bound {G : Type*} [AddCommGroup G] [Fintype G] (p : G → ℝ) (hp : ∑ a, p a = 1)
    (z : G) :
    |p z / (Fintype.card G : ℝ)⁻¹ - 1| ≤ ∑ w : NontrivialChar G, ‖∑ a, (p a : ℂ) * w.1 a‖ := by
  classical
  set m : ℝ := (Fintype.card G : ℝ) with hm
  have hinv : ((m * p z : ℝ) : ℂ) =
      ∑ ψ : AddChar G ℂ, (∑ a, (p a : ℂ) * ψ a) * conj (ψ z) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, LSF_orth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [hm, mul_comm]
  have hsplit := LSF_sum_nontrivial (G := G) (M := ℂ)
    (fun ψ => (∑ a, (p a : ℂ) * ψ a) * conj (ψ z))
  have h0 : (∑ a, (p a : ℂ) * (0 : AddChar G ℂ) a) * conj ((0 : AddChar G ℂ) z) = 1 := by
    simp only [AddChar.zero_apply, mul_one, map_one]
    rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]
  rw [h0, ← hinv] at hsplit
  have hreal : p z / m⁻¹ - 1 = m * p z - 1 := by rw [div_inv_eq_mul, mul_comm]
  rw [hreal]
  have : |m * p z - 1| = ‖((m * p z - 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [this, Complex.ofReal_sub, Complex.ofReal_one, ← hsplit]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
  rw [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
end LeakageSpectral.Shannon
end LSmodFourier
section LSmodKL
namespace LeakageSpectral.Shannon
theorem LSK_klFun_le_sq (t : ℝ) (ht : -1 ≤ t) :
    InformationTheory.klFun (1 + t) ≤ t ^ 2 := by
  rw [InformationTheory.klFun_apply]
  rcases eq_or_lt_of_le ht with h | h
  · subst h; norm_num
  · have hx : 0 < 1 + t := by linarith
    have hl := Real.log_le_sub_one_of_pos hx
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
theorem LSK_klFun_small (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |InformationTheory.klFun (1 + t) - t ^ 2 / 2| ≤ 12 * |t| ^ 3 := by
  have hlt : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  set e := Real.log (1 + t) - t + t ^ 2 / 2 with he
  have h1 : |e| ≤ |t| ^ 3 / (1 - |t|) := by
    have : e = 0 + (-t) ^ (0 + 1) / (↑0 + 1) + (-t) ^ (1 + 1) / (↑1 + 1) + Real.log (1 + t) := by
      rw [he]; push_cast; ring
    rw [this]; simpa [add_comm] using h
  have h2 : |t| ^ 3 / (1 - |t|) ≤ 2 * |t| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg t) 3]
  have hkl : InformationTheory.klFun (1 + t) - t ^ 2 / 2 = -t ^ 3 / 2 + (1 + t) * e := by
    rw [InformationTheory.klFun_apply, he]; ring
  rw [hkl]
  have ht3 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
  have h1t : |1 + t| ≤ 3 / 2 := by
    rw [abs_le] at ht ⊢; constructor <;> linarith
  calc |-t ^ 3 / 2 + (1 + t) * e| ≤ |-t ^ 3 / 2| + |(1 + t) * e| := abs_add_le _ _
    _ = |t| ^ 3 / 2 + |1 + t| * |e| := by
        rw [abs_div, abs_neg, ht3, abs_mul]; norm_num
    _ ≤ |t| ^ 3 / 2 + 3 / 2 * (2 * |t| ^ 3) := by
        gcongr
        exact h1.trans h2
    _ ≤ 12 * |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]
theorem LSK_klFun_sub_sq_le (t : ℝ) (ht : |t| ≤ 1) :
    |InformationTheory.klFun (1 + t) - t ^ 2 / 2| ≤ 12 * |t| ^ 3 := by
  rcases le_or_gt |t| (1 / 2) with hs | hb
  · exact LSK_klFun_small t hs
  · have htm : -1 ≤ t := by rw [abs_le] at ht; linarith
    have hu := LSK_klFun_le_sq t htm
    have hx : 0 ≤ 1 + t := by linarith
    have hn := InformationTheory.klFun_nonneg hx
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [abs_le]
    have : |t| ^ 2 ≤ 2 * |t| ^ 3 := by nlinarith [abs_nonneg t]
    constructor <;> nlinarith [abs_nonneg t]
end LeakageSpectral.Shannon
end LSmodKL
section LSmodPi
open MeasureTheory
open scoped ENNReal
namespace LeakageSpectral.Shannon
set_option backward.isDefEq.respectTransparency false in
theorem LSP_lintegral_fin_nat_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← lintegral_prod_mul]
          · exact (hf 0).aemeasurable
          · exact (Finset.measurable_prod _ fun i _ =>
              (hf i.succ).comp (measurable_pi_apply i)).aemeasurable
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]
theorem LSP_lintegral_fintype_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact LSP_lintegral_fin_nat_prod (fun i => f (e i)) (fun i => hf _)
theorem LSP_pi_withDensity {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)] (f : ∀ i, α i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) [∀ i, IsFiniteMeasure ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    LSP_lintegral_fintype_prod _ hf]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]
theorem LSP_card_fiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (d : ℕ) (z : G) :
    (Finset.univ.filter (fun s : Fin (d + 1) → G => ∑ i, s i = z)).card = Fintype.card G ^ d := by
  rw [← Fintype.card_subtype]
  have e : {s : Fin (d + 1) → G // ∑ i, s i = z} ≃ (Fin d → G) :=
    { toFun := fun s => Fin.tail s.1
      invFun := fun t => ⟨Fin.cons (z - ∑ i, t i) t, by simp [Fin.sum_univ_succ]⟩
      left_inv := fun s => by
        apply Subtype.ext
        have h := s.2
        rw [Fin.sum_univ_succ] at h
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [Fin.tail]; exact sub_eq_of_eq_add h.symm
        · simp [Fin.tail]
      right_inv := fun t => by simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
end LeakageSpectral.Shannon
end LSmodPi
section LSmodRep
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace LeakageSpectral.Shannon
section Rep
variable {A B : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace B]
omit [Nonempty A] in
theorem LSR_lintegral_fintype_restrict (μ : Measure A) (s : Set A) (F : A → ℝ≥0∞) :
    ∫⁻ x in s, F x ∂μ = ∑ x, F x * μ ({x} ∩ s) := by
  rw [lintegral_fintype]
  congr 1; ext x
  rw [Measure.restrict_apply (measurableSet_singleton x)]
omit [DiscreteMeasurableSpace A] in
theorem LSR_finite (ν : Measure B) (h : A → B → ℝ≥0∞)
    (hint : ∀ a, ∫⁻ b, h a b ∂ν = (Fintype.card A : ℝ≥0∞)⁻¹)
    (P : Measure (A × B)) (hPapp : ∀ s t, MeasurableSet s → MeasurableSet t →
      P (s ×ˢ t) = ∑ a, (Measure.dirac a s) * ∫⁻ b in t, h a b ∂ν) : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, hPapp _ _ MeasurableSet.univ MeasurableSet.univ]
    simp only [Measure.restrict_univ, hint, Measure.dirac_apply_of_mem (Set.mem_univ _), one_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp)]; exact ENNReal.one_lt_top
omit [Nonempty A] in
theorem LSR_meas_uncurry (h : A → B → ℝ≥0∞) (hm : ∀ a, Measurable (h a)) :
    Measurable (fun x : A × B => h x.1 x.2) :=
  measurable_from_prod_countable_right (fun a => hm a)
theorem LSR_rep (ν : Measure B) [IsProbabilityMeasure ν] (h : A → B → ℝ≥0∞)
    (hm : ∀ a, Measurable (h a)) (hsum : ∀ᵐ b ∂ν, ∑ a, h a b = 1)
    (hint : ∀ a, ∫⁻ b, h a b ∂ν = (Fintype.card A : ℝ≥0∞)⁻¹)
    (P : Measure (A × B)) (hPapp : ∀ s t, MeasurableSet s → MeasurableSet t →
      P (s ×ˢ t) = ∑ a, (Measure.dirac a s) * ∫⁻ b in t, h a b ∂ν) :
    P.snd = ν ∧ P.fst = (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a ∧
    P = (P.fst.prod ν).withDensity (fun x => (Fintype.card A : ℝ≥0∞) * h x.1 x.2) := by
  classical
  have hfin : ∀ a, IsFiniteMeasure (ν.withDensity (h a)) := fun a =>
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint a]
        exact ENNReal.inv_lt_top.2 (by simp [Fintype.card_pos])⟩
  have hsnd : P.snd = ν := by
    ext t ht
    rw [Measure.snd_apply ht, ← Set.univ_prod, hPapp _ _ MeasurableSet.univ ht]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), one_mul]
    rw [← lintegral_finsetSum _ (fun a _ => (hm a))]
    rw [setLIntegral_congr_fun_ae ht (hsum.mono fun b hb _ => hb)]
    simp
  have hfst : P.fst = (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a := by
    ext s hs
    rw [Measure.fst_apply hs, ← Set.prod_univ, hPapp _ _ hs MeasurableSet.univ]
    simp only [Measure.restrict_univ, hint, Measure.smul_apply, Measure.coe_finsetSum,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨hsnd, hfst, ?_⟩
  have : IsFiniteMeasure P := LSR_finite ν h hint P hPapp
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [hPapp _ _ hs ht, withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict,
    lintegral_prod (fun z : A × B => (Fintype.card A : ℝ≥0∞) * h z.1 z.2)
      ((measurable_const.mul (LSR_meas_uncurry h hm)).aemeasurable), LSR_lintegral_fintype_restrict, hfst]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_const_mul _ (hm a)]
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  by_cases has : a ∈ s
  · have h1 : ∑ x, Measure.dirac x ({a} ∩ s) = 1 := by
      rw [Set.singleton_inter_of_mem has]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [h1, Measure.dirac_apply_of_mem has]
    have hm0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
    simp only [mul_one, one_mul]
    rw [mul_right_comm, ENNReal.mul_inv_cancel hm0 (by simp), one_mul]
  · rw [Set.singleton_inter_of_notMem has]
    simp [Measure.dirac_apply' _ hs, has]
theorem LSR_post (ν : Measure B) [IsProbabilityMeasure ν] (h : A → B → ℝ≥0∞)
    (hm : ∀ a, Measurable (h a)) (hsum : ∀ᵐ b ∂ν, ∑ a, h a b = 1)
    (hint : ∀ a, ∫⁻ b, h a b ∂ν = (Fintype.card A : ℝ≥0∞)⁻¹)
    (P : Measure (A × B)) (hPapp : ∀ s t, MeasurableSet s → MeasurableSet t →
      P (s ×ˢ t) = ∑ a, (Measure.dirac a s) * ∫⁻ b in t, h a b ∂ν) :
    P.snd = ν ∧ P.fst = (Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a ∧
    (∀ a, firstMarginal P a = (Fintype.card A : ℝ)⁻¹) ∧ P ≪ P.fst.prod P.snd ∧
    (∀ᵐ z ∂(P.fst.prod P.snd), P.rnDeriv (P.fst.prod P.snd) z = (Fintype.card A : ℝ≥0∞) * h z.1 z.2) ∧
    (∀ a, ∀ᵐ b ∂ν, likelihoodRatio P a b = (Fintype.card A : ℝ) * (h a b).toReal) ∧
    (∀ a, ∀ᵐ b ∂ν, posterior P a b = (h a b).toReal) := by
  classical
  obtain ⟨hsnd, hfst, hPw⟩ := LSR_rep ν h hm hsum hint P hPapp
  have : IsFiniteMeasure P := LSR_finite ν h hint P hPapp
  have hm0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hfa : ∀ a, P.fst {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    intro a
    rw [hfst]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hfm : ∀ a, firstMarginal P a = (Fintype.card A : ℝ)⁻¹ := by
    intro a; unfold firstMarginal; rw [hfa a]; simp
  have hac : P ≪ P.fst.prod P.snd := by
    rw [hsnd]
    intro t ht
    rw [hPw]
    exact withDensity_absolutelyContinuous _ _ ht
  have hrn : ∀ᵐ z ∂(P.fst.prod P.snd),
      P.rnDeriv (P.fst.prod P.snd) z = (Fintype.card A : ℝ≥0∞) * h z.1 z.2 := by
    rw [hsnd]
    have := Measure.rnDeriv_withDensity (P.fst.prod ν)
      (f := fun x : A × B => (Fintype.card A : ℝ≥0∞) * h x.1 x.2)
      (measurable_const.mul (LSR_meas_uncurry h hm))
    rw [← hPw] at this
    exact this
  have hrn' : ∀ a, ∀ᵐ b ∂ν, P.rnDeriv (P.fst.prod P.snd) (a, b) =
      (Fintype.card A : ℝ≥0∞) * h a b := by
    have h2 := Measure.ae_ae_of_ae_prod (μ := P.fst) (ν := ν)
      (p := fun z => P.rnDeriv (P.fst.prod P.snd) z = (Fintype.card A : ℝ≥0∞) * h z.1 z.2)
      (by have := hrn; rw [hsnd] at this ⊢; exact this)
    intro a
    by_contra hne
    have : P.fst {x | ¬ ∀ᵐ b ∂ν, P.rnDeriv (P.fst.prod P.snd) (x, b) =
        (Fintype.card A : ℝ≥0∞) * h x b} = 0 := ae_iff.1 h2
    have h3 : P.fst {a} = 0 := measure_mono_null (by simpa using hne) this
    rw [hfa a] at h3
    simp at h3
  have hlik : ∀ a, ∀ᵐ b ∂ν, likelihoodRatio P a b = (Fintype.card A : ℝ) * (h a b).toReal := by
    intro a
    filter_upwards [hrn' a] with b hb
    unfold likelihoodRatio
    rw [hb, ENNReal.toReal_mul]; simp
  refine ⟨hsnd, hfst, hfm, hac, hrn, hlik, ?_⟩
  intro a
  filter_upwards [hlik a] with b hb
  unfold posterior
  rw [hb, hfm a, ← mul_assoc, inv_mul_cancel₀ (by simp [Fintype.card_ne_zero]), one_mul]
end Rep
end LeakageSpectral.Shannon
end LSmodRep
section LSmodGen
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace LeakageSpectral.Shannon
section Gen
variable {A B : Type*} [AddCommGroup A] [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
  [MeasurableSpace B]
  (ν : Measure B) [IsProbabilityMeasure ν] (h : A → B → ℝ≥0∞)
  (hm : ∀ a, Measurable (h a)) (hsum : ∀ᵐ b ∂ν, ∑ a, h a b = 1)
  (hint : ∀ a, ∫⁻ b, h a b ∂ν = (Fintype.card A : ℝ≥0∞)⁻¹)
  (P : Measure (A × B)) (hPapp : ∀ s t, MeasurableSet s → MeasurableSet t →
      P (s ×ˢ t) = ∑ a, (Measure.dirac a s) * ∫⁻ b in t, h a b ∂ν)
omit [AddCommGroup A] [MeasurableSpace A] [DiscreteMeasurableSpace A] [IsProbabilityMeasure ν] in
include hsum in
theorem LSG_sum_toReal : ∀ᵐ b ∂ν, (∑ a, (h a b).toReal = 1) ∧ ∀ a, (h a b).toReal ≤ 1 := by
  filter_upwards [hsum] with b hb
  have hle : ∀ a, h a b ≤ 1 := fun a => hb ▸ Finset.single_le_sum (f := fun a => h a b) (fun _ _ => zero_le) (Finset.mem_univ a)
  have hne : ∀ a ∈ Finset.univ, h a b ≠ ∞ := fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hle a)
  refine ⟨?_, fun a => ?_⟩
  · rw [← ENNReal.toReal_sum hne, hb]; simp
  · have := ENNReal.toReal_mono ENNReal.one_ne_top (hle a); simpa using this
include hm hsum hint hPapp in
theorem LSG_post_ae : ∀ᵐ b ∂P.snd, ∀ a, posterior P a b = (h a b).toReal := by
  obtain ⟨hsnd, -, -, -, -, -, hpost⟩ := LSR_post ν h hm hsum hint P hPapp
  rw [hsnd]
  exact ae_all_iff.2 hpost
include hm hsum hint hPapp in
theorem LSG_chiMI : chiSquareMI P =
    ∫ b, ∑ a, ((h a b).toReal - (Fintype.card A : ℝ)⁻¹) ^ 2 / (Fintype.card A : ℝ)⁻¹ ∂ν := by
  obtain ⟨hsnd, -, hfm, -, -, -, -⟩ := LSR_post ν h hm hsum hint P hPapp
  unfold chiSquareMI
  have hpa := LSG_post_ae ν h hm hsum hint P hPapp
  rw [hsnd] at hpa ⊢
  refine integral_congr_ae ?_
  filter_upwards [hpa] with b hb
  unfold chiSquareDiv
  rw [tsum_fintype]
  simp only [hb, hfm]
include hm hsum hint hPapp in
theorem LSG_energy (w : AddChar A ℂ) : fourierEnergy P w =
    ∫ b, ‖∑ a, ((h a b).toReal : ℂ) * w a‖ ^ 2 ∂ν := by
  obtain ⟨hsnd, -⟩ := LSR_post ν h hm hsum hint P hPapp
  unfold fourierEnergy posteriorDFT
  have hpa := LSG_post_ae ν h hm hsum hint P hPapp
  rw [hsnd] at hpa ⊢
  refine integral_congr_ae ?_
  filter_upwards [hpa] with b hb
  simp only [hb]
omit [MeasurableSpace A] [DiscreteMeasurableSpace A] in
include hm hsum in
theorem LSG_energy_integrable (w : AddChar A ℂ) :
    Integrable (fun b => ‖∑ a, ((h a b).toReal : ℂ) * w a‖ ^ 2) ν := by
  refine Integrable.of_bound (C := 1) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Measurable.pow_const (Measurable.norm ?_) _
    refine Finset.measurable_sum _ fun a _ => ?_
    exact (Complex.measurable_ofReal.comp (hm a).ennreal_toReal).mul_const _
  · filter_upwards [LSG_sum_toReal ν h hsum] with b hb
    have h1 := LSF_dft_norm_le (fun a => (h a b).toReal) (fun a => ENNReal.toReal_nonneg) hb.1 w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖∑ a, ((h a b).toReal : ℂ) * w a‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 1 := one_pow 2
include hm hsum hint hPapp in
theorem LSG_parseval : chiSquareMI P = ∑ w : NontrivialChar A, fourierEnergy P w.1 := by
  rw [LSG_chiMI ν h hm hsum hint P hPapp]
  simp_rw [LSG_energy ν h hm hsum hint P hPapp]
  rw [← integral_finsetSum _ (fun w _ => LSG_energy_integrable ν h hm hsum w.1)]
  refine integral_congr_ae ?_
  filter_upwards [LSG_sum_toReal ν h hsum] with b hb
  exact LSF_parseval (fun a => (h a b).toReal) hb.1
omit [AddCommGroup A] [DiscreteMeasurableSpace A] in
theorem LSG_integral_prod_discrete (F : A × B → ℝ) (hF : Measurable F)
    (hFi : ∀ a, Integrable (fun b => F (a, b)) ν) :
    ∫ z, F z ∂(((Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a).prod ν) =
      ∑ a, (Fintype.card A : ℝ)⁻¹ * ∫ b, F (a, b) ∂ν := by
  rw [Measure.prod_smul_left, ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype,
    integral_smul_measure, integral_finsetSum_measure, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
      hF.aestronglyMeasurable]
    simp
  · intro a _
    rw [Measure.dirac_prod]
    exact (integrable_map_measure hF.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).2 (hFi a)
omit [AddCommGroup A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem LSG_int_bdd (F : B → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ᵐ b ∂ν, |F b| ≤ C) :
    Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hC)
theorem LSG_klFun_bdd (x : ℝ) (M : ℝ) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    |InformationTheory.klFun x| ≤ (M + 1) ^ 2 := by
  have h1 := LSK_klFun_le_sq (x - 1) (by linarith)
  rw [show 1 + (x - 1) = x by ring] at h1
  rw [abs_of_nonneg (InformationTheory.klFun_nonneg hx0)]
  nlinarith
include hm hsum hint hPapp in
theorem LSG_shannon : shannonMI P * Real.log 2 =
    ∫ b, ∑ a, (Fintype.card A : ℝ)⁻¹ *
      InformationTheory.klFun ((Fintype.card A : ℝ) * (h a b).toReal) ∂ν := by
  obtain ⟨hsnd, hfst, -, hac, hrn, -, -⟩ := LSR_post ν h hm hsum hint P hPapp
  have : IsFiniteMeasure P := LSR_finite ν h hint P hPapp
  unfold shannonMI
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', InformationTheory.toReal_klDiv_eq_integral_klFun hac,
    integral_congr_ae (hrn.mono fun z hz => by rw [hz])]
  rw [hsnd, hfst]
  have hmeas : Measurable fun z : A × B =>
      InformationTheory.klFun (((Fintype.card A : ℝ≥0∞) * h z.1 z.2).toReal) :=
    InformationTheory.measurable_klFun.comp
      ((measurable_const.mul (LSR_meas_uncurry h hm)).ennreal_toReal)
  rw [LSG_integral_prod_discrete ν _ hmeas]
  · rw [integral_finsetSum _ ?_]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_const_mul]
      simp [ENNReal.toReal_mul]
    · intro a _
      refine (LSG_int_bdd ν _ ((InformationTheory.measurable_klFun.comp
        (measurable_const.mul (hm a).ennreal_toReal)).const_mul _)
        ((Fintype.card A : ℝ)⁻¹ * ((Fintype.card A : ℝ) + 1) ^ 2) ?_)
      filter_upwards [LSG_sum_toReal ν h hsum] with b hb
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (LSG_klFun_bdd _ _ (by positivity) ?_) (by positivity)
      have := hb.2 a
      have hm0 : (0 : ℝ) ≤ Fintype.card A := by positivity
      nlinarith
  · intro a
    refine LSG_int_bdd ν _ (hmeas.comp measurable_prodMk_left) (((Fintype.card A : ℝ) + 1) ^ 2) ?_
    filter_upwards [LSG_sum_toReal ν h hsum] with b hb
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine LSG_klFun_bdd _ _ (by positivity) ?_
    have := hb.2 a
    have hm0 : (0 : ℝ) ≤ Fintype.card A := by positivity
    nlinarith
theorem LSG_pt_chi (m p : ℝ) (hm : 0 < m) :
    (p - m⁻¹) ^ 2 / m⁻¹ = m⁻¹ * (m * p - 1) ^ 2 := by
  field_simp
theorem LSG_pt_bound (m p δ : ℝ) (hm : 0 < m) (hδ : δ ≤ 1) (hp : |m * p - 1| ≤ δ) :
    |m⁻¹ * InformationTheory.klFun (m * p) - (p - m⁻¹) ^ 2 / m⁻¹ / 2| ≤
      12 * δ * ((p - m⁻¹) ^ 2 / m⁻¹) := by
  rw [LSG_pt_chi m p hm]
  have h1 := LSK_klFun_sub_sq_le (m * p - 1) (hp.trans hδ)
  rw [show 1 + (m * p - 1) = m * p by ring] at h1
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have h2 : 12 * |m * p - 1| ^ 3 ≤ 12 * δ * (m * p - 1) ^ 2 := by
    have : |m * p - 1| ^ 3 = |m * p - 1| * (m * p - 1) ^ 2 := by
      rw [pow_succ', sq_abs]
    rw [this]
    have := sq_nonneg (m * p - 1)
    nlinarith
  rw [show m⁻¹ * InformationTheory.klFun (m * p) - m⁻¹ * (m * p - 1) ^ 2 / 2 =
    m⁻¹ * (InformationTheory.klFun (m * p) - (m * p - 1) ^ 2 / 2) by ring, abs_mul,
    abs_of_pos hmi]
  calc m⁻¹ * |InformationTheory.klFun (m * p) - (m * p - 1) ^ 2 / 2|
      ≤ m⁻¹ * (12 * δ * (m * p - 1) ^ 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hmi.le
    _ = 12 * δ * (m⁻¹ * (m * p - 1) ^ 2) := by ring
omit [MeasurableSpace A] [DiscreteMeasurableSpace A] in
include hm hsum in
theorem LSG_chi_integrable :
    Integrable (fun b => ∑ a, ((h a b).toReal - (Fintype.card A : ℝ)⁻¹) ^ 2 /
      (Fintype.card A : ℝ)⁻¹) ν := by
  have hm0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine LSG_int_bdd ν _ (Finset.measurable_sum _ fun a _ =>
    (((hm a).ennreal_toReal.sub_const _).pow_const 2).div_const _)
    (∑ _a : A, (Fintype.card A : ℝ)) ?_
  filter_upwards [LSG_sum_toReal ν h hsum] with b hb
  rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => by positivity)]
  refine Finset.sum_le_sum fun a _ => ?_
  have h0 := hb.2 a
  have h1 : (0 : ℝ) ≤ (h a b).toReal := ENNReal.toReal_nonneg
  have hmi : (Fintype.card A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have hmi0 : 0 < (Fintype.card A : ℝ)⁻¹ := inv_pos.2 hm0
  rw [div_le_iff₀ hmi0, mul_inv_cancel₀ hm0.ne']
  nlinarith
include hm hsum hint hPapp in
theorem LSG_b3 (δ : ℝ) (hδ : δ ≤ 1)
    (hb : ∀ᵐ b ∂ν, ∀ a, |(Fintype.card A : ℝ) * (h a b).toReal - 1| ≤ δ) :
    |shannonMI P * Real.log 2 - chiSquareMI P / 2| ≤ 12 * δ * chiSquareMI P := by
  have hm0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hsh := LSG_shannon ν h hm hsum hint P hPapp
  have hch := LSG_chiMI ν h hm hsum hint P hPapp
  have hKi : Integrable (fun b => ∑ a, (Fintype.card A : ℝ)⁻¹ *
      InformationTheory.klFun ((Fintype.card A : ℝ) * (h a b).toReal)) ν := by
    refine integrable_finsetSum _ fun a _ => ?_
    refine (LSG_int_bdd ν _ ((InformationTheory.measurable_klFun.comp
        (measurable_const.mul (hm a).ennreal_toReal)).const_mul _)
        ((Fintype.card A : ℝ)⁻¹ * ((Fintype.card A : ℝ) + 1) ^ 2) ?_)
    filter_upwards [LSG_sum_toReal ν h hsum] with b hb
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (LSG_klFun_bdd _ _ (by positivity) ?_) (by positivity)
    have := hb.2 a
    nlinarith
  have hCi := LSG_chi_integrable ν h hm hsum
  have hdiff : shannonMI P * Real.log 2 - chiSquareMI P / 2 =
      ∫ b, ∑ a, ((Fintype.card A : ℝ)⁻¹ *
        InformationTheory.klFun ((Fintype.card A : ℝ) * (h a b).toReal) -
        ((h a b).toReal - (Fintype.card A : ℝ)⁻¹) ^ 2 / (Fintype.card A : ℝ)⁻¹ / 2) ∂ν := by
    rw [hsh, hch, ← integral_div, ← integral_sub hKi (hCi.div_const 2)]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [Finset.sum_sub_distrib, Finset.sum_div]
  have hpt : ∀ᵐ b ∂ν, |∑ a, ((Fintype.card A : ℝ)⁻¹ *
        InformationTheory.klFun ((Fintype.card A : ℝ) * (h a b).toReal) -
        ((h a b).toReal - (Fintype.card A : ℝ)⁻¹) ^ 2 / (Fintype.card A : ℝ)⁻¹ / 2)| ≤
      12 * δ * ∑ a, ((h a b).toReal - (Fintype.card A : ℝ)⁻¹) ^ 2 / (Fintype.card A : ℝ)⁻¹ := by
    filter_upwards [hb] with b hb'
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => LSG_pt_bound _ _ δ hm0 hδ (hb' a))
  rw [hdiff, hch, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ (hCi.const_mul _) hpt)
  exact ((hKi.sub (hCi.div_const 2)).congr (ae_of_all _ fun b => by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_div])).abs
include hm hsum hint hPapp in
theorem LSG_sq_integral :
    ∫ z, (likelihoodRatio P z.1 z.2 - 1) ^ 2 ∂(P.fst.prod P.snd) = chiSquareMI P := by
  obtain ⟨hsnd, hfst, -, -, hrn, -, -⟩ := LSR_post ν h hm hsum hint P hPapp
  have hm0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold likelihoodRatio
  rw [integral_congr_ae (hrn.mono fun z hz => by
    show ((P.rnDeriv (P.fst.prod P.snd) (z.1, z.2)).toReal - 1) ^ 2 =
      (((Fintype.card A : ℝ≥0∞) * h z.1 z.2).toReal - 1) ^ 2
    rw [hz])]
  rw [hsnd, hfst, LSG_chiMI ν h hm hsum hint P hPapp]
  have hmeas : Measurable fun z : A × B => (((Fintype.card A : ℝ≥0∞) * h z.1 z.2).toReal - 1) ^ 2 :=
    (((measurable_const.mul (LSR_meas_uncurry h hm)).ennreal_toReal).sub_const _).pow_const _
  have hbd : ∀ a, Integrable (fun b => (((Fintype.card A : ℝ≥0∞) * h a b).toReal - 1) ^ 2) ν := by
    intro a
    refine LSG_int_bdd ν _ ((((measurable_const.mul (hm a)).ennreal_toReal).sub_const _).pow_const _)
      (((Fintype.card A : ℝ) + 1) ^ 2) ?_
    filter_upwards [LSG_sum_toReal ν h hsum] with b hb
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have := hb.2 a
    have h0 : (0 : ℝ) ≤ (h a b).toReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (sq_nonneg _)]
    have h2 : (Fintype.card A : ℝ) * (h a b).toReal ≤ Fintype.card A := by nlinarith
    have h3 : 0 ≤ (Fintype.card A : ℝ) * (h a b).toReal := by positivity
    nlinarith
  rw [LSG_integral_prod_discrete ν _ hmeas hbd, integral_finsetSum _ (fun a _ => ?_)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [LSG_pt_chi _ _ hm0]
  · refine LSG_int_bdd ν _ ((((hm a).ennreal_toReal.sub_const _).pow_const 2).div_const _)
      (Fintype.card A : ℝ) ?_
    filter_upwards [LSG_sum_toReal ν h hsum] with b hb
    have h0 := hb.2 a
    have h1 : (0 : ℝ) ≤ (h a b).toReal := ENNReal.toReal_nonneg
    have hmi : (Fintype.card A : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
    have hmi0 : 0 < (Fintype.card A : ℝ)⁻¹ := inv_pos.2 hm0
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hmi0, mul_inv_cancel₀ hm0.ne']
    nlinarith
end Gen
end LeakageSpectral.Shannon
end LSmodGen
section LSmodModel
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace LeakageSpectral.Shannon
section Local
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : Type*} [MeasurableSpace L] (τ : Kernel G L) [IsMarkovKernel τ]
noncomputable def LSM_nu : Measure L := (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ s, τ s
theorem LSM_nu_univ : LSM_nu τ Set.univ = 1 := by
  unfold LSM_nu
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)
instance LSM_nu_prob : IsProbabilityMeasure (LSM_nu τ) := ⟨LSM_nu_univ τ⟩
theorem LSM_ac (s : G) : τ s ≪ LSM_nu τ := by
  intro T hT
  unfold LSM_nu at hT
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul] at hT
  rcases mul_eq_zero.1 hT with h | h
  · simp at h
  · exact (Finset.sum_eq_zero_iff.1 h) s (Finset.mem_univ _)
noncomputable def LSM_rn (s : G) : L → ℝ≥0∞ := (τ s).rnDeriv (LSM_nu τ)
theorem LSM_wd (s : G) : (LSM_nu τ).withDensity (LSM_rn τ s) = τ s :=
  Measure.withDensity_rnDeriv_eq _ _ (LSM_ac τ s)
noncomputable def LSM_h (s : G) (l : L) : ℝ≥0∞ := (Fintype.card G : ℝ≥0∞)⁻¹ * LSM_rn τ s l
theorem LSM_hm (s : G) : Measurable (LSM_h τ s) :=
  measurable_const.mul (Measure.measurable_rnDeriv _ _)
theorem LSM_setInt (s : G) (T : Set L) (hT : MeasurableSet T) :
    ∫⁻ l in T, LSM_h τ s l ∂LSM_nu τ = (Fintype.card G : ℝ≥0∞)⁻¹ * τ s T := by
  unfold LSM_h
  rw [lintegral_const_mul (f := LSM_rn τ s) _ (Measure.measurable_rnDeriv (τ s) (LSM_nu τ)),
    ← withDensity_apply _ hT,
    LSM_wd]
theorem LSM_hint (s : G) : ∫⁻ l, LSM_h τ s l ∂LSM_nu τ = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [← setLIntegral_univ, LSM_setInt τ s _ MeasurableSet.univ, measure_univ, mul_one]
theorem LSM_hsum : ∀ᵐ l ∂LSM_nu τ, ∑ s, LSM_h τ s l = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Finset.measurable_sum _ fun s _ => LSM_hm τ s) measurable_const fun T hT _ => ?_
  rw [lintegral_finsetSum _ (fun s _ => LSM_hm τ s)]
  simp_rw [LSM_setInt τ _ T hT]
  rw [← Finset.mul_sum]
  simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
    Set.univ_inter, one_mul]
  unfold LSM_nu
  simp [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
theorem LSM_app (S : Set G) (T : Set L) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    localJoint τ (S ×ˢ T) = ∑ s, Measure.dirac s S * ∫⁻ l in T, LSM_h τ s l ∂LSM_nu τ := by
  unfold localJoint
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    Measure.prod_prod, LSM_setInt τ _ T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
theorem LSM_post :
    (localJoint τ).snd = LSM_nu τ ∧
    (localJoint τ).fst = (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a ∧
    (∀ a, firstMarginal (localJoint τ) a = (Fintype.card G : ℝ)⁻¹) ∧
    localJoint τ ≪ (localJoint τ).fst.prod (localJoint τ).snd ∧
    (∀ᵐ z ∂((localJoint τ).fst.prod (localJoint τ).snd),
      (localJoint τ).rnDeriv ((localJoint τ).fst.prod (localJoint τ).snd) z =
        (Fintype.card G : ℝ≥0∞) * LSM_h τ z.1 z.2) ∧
    (∀ a, ∀ᵐ b ∂LSM_nu τ, likelihoodRatio (localJoint τ) a b =
      (Fintype.card G : ℝ) * (LSM_h τ a b).toReal) ∧
    (∀ a, ∀ᵐ b ∂LSM_nu τ, posterior (localJoint τ) a b = (LSM_h τ a b).toReal) :=
  LSR_post (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ) (LSM_hint τ) (localJoint τ) (LSM_app τ)
end Local
theorem LSM_char_sum {G : Type*} [AddCommGroup G] {ι : Type*} (w : AddChar G ℂ) (s : Finset ι)
    (f : ι → G) : w (∑ i ∈ s, f i) = ∏ i ∈ s, w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
section Global
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
  (d : ℕ)
open Classical
noncomputable def LSM_gnu : Measure (∀ i : Fin (d + 1), L i) := Measure.pi fun i => LSM_nu (τ i)
instance LSM_gnu_prob : IsProbabilityMeasure (LSM_gnu τ d) := by
  unfold LSM_gnu; infer_instance
noncomputable def LSM_gh (z : G) (x : ∀ i : Fin (d + 1), L i) : ℝ≥0∞ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin (d + 1) → G => ∑ i, s i = z), ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i)
theorem LSM_ghm (z : G) : Measurable (LSM_gh τ d z) := by
  unfold LSM_gh
  exact Finset.measurable_sum _ fun s _ => Finset.measurable_prod _ fun i _ =>
    (LSM_hm (τ i) (s i)).comp (measurable_pi_apply i)
theorem LSM_g_ae (Q : ∀ i : Fin (d + 1), L i → Prop)
    (hQ : ∀ i : Fin (d + 1), ∀ᵐ l ∂LSM_nu (τ i), Q i l) :
    ∀ᵐ x ∂LSM_gnu τ d, ∀ i, Q i (x i) := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (hQ i)
theorem LSM_prod_sum (F : Fin (d + 1) → G → ℝ≥0∞) :
    ∑ s : Fin (d + 1) → G, ∏ i, F i (s i) = ∏ i, ∑ a, F i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem LSM_fiber_sum {M : Type*} [AddCommMonoid M] (F : G → (Fin (d + 1) → G) → M) :
    (∑ z, ∑ s ∈ Finset.univ.filter (fun s : Fin (d + 1) → G => ∑ i, s i = z), F z s) =
      ∑ s : Fin (d + 1) → G, F (∑ i, s i) s := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Fin (d + 1) → G => ∑ i, s i)
    (fun s => F (∑ i, s i) s)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr ?_ fun s hs => ?_
  · ext s; simp
  · rw [(Finset.mem_filter.1 hs).2]
theorem LSM_ghsum : ∀ᵐ x ∂LSM_gnu τ d, ∑ z, LSM_gh τ d z x = 1 := by
  classical
  filter_upwards [LSM_g_ae τ d (fun i l => ∑ s, LSM_h (τ i) s l = 1) (fun i => LSM_hsum (τ i))]
    with x hx
  unfold LSM_gh
  rw [LSM_fiber_sum d (fun _ s => ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i)),
    LSM_prod_sum d (fun i a => LSM_h (τ i) a (x i))]
  simp [hx]
theorem LSM_ghint (z : G) : ∫⁻ x, LSM_gh τ d z x ∂LSM_gnu τ d = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  classical
  unfold LSM_gh LSM_gnu
  rw [lintegral_finsetSum (f := fun (s : Fin (d + 1) → G) (x : ∀ i : Fin (d + 1), L i) => ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i)) _
    (fun s _ => Finset.measurable_prod _ fun i _ => (LSM_hm (τ i) (s i)).comp (measurable_pi_apply i))]
  have : ∀ s : Fin (d + 1) → G, ∫⁻ x, ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i) ∂Measure.pi (fun i : Fin (d + 1) => LSM_nu (τ i))
      = ((Fintype.card G : ℝ≥0∞)⁻¹) ^ (d + 1) := by
    intro s
    rw [LSP_lintegral_fintype_prod (fun i : Fin (d + 1) => LSM_h (τ i) (s i)) (fun i => LSM_hm (τ i) (s i))]
    simp [LSM_hint]
  simp_rw [this]
  have hc : (Finset.univ.filter (fun s : Fin (d + 1) → G => ∑ i, s i = z)).card =
      Fintype.card G ^ d := by convert LSP_card_fiber d z
  rw [Finset.sum_const, hc, nsmul_eq_mul]
  have hm0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hmt : (Fintype.card G : ℝ≥0∞) ≠ ∞ := by simp
  rw [pow_succ, ← mul_assoc, Nat.cast_pow, ← mul_pow, ENNReal.mul_inv_cancel hm0 hmt, one_pow, one_mul]
theorem LSM_pi_app (s : Fin (d + 1) → G) (T : Set (∀ i : Fin (d + 1), L i)) (hT : MeasurableSet T) :
    (Measure.pi fun i : Fin (d + 1) => τ i (s i)) T =
      ∫⁻ x in T, ∏ i : Fin (d + 1), LSM_rn (τ i) (s i) (x i) ∂LSM_gnu τ d := by
  have : (Measure.pi fun i : Fin (d + 1) => τ i (s i)) =
      Measure.pi fun i : Fin (d + 1) => (LSM_nu (τ i)).withDensity (LSM_rn (τ i) (s i)) := by
    congr 1; funext i; rw [LSM_wd]
  have hfin : ∀ i : Fin (d + 1), IsFiniteMeasure ((LSM_nu (τ i)).withDensity (LSM_rn (τ i) (s i))) :=
    fun i => by rw [LSM_wd]; infer_instance
  rw [this, LSP_pi_withDensity (fun i : Fin (d + 1) => LSM_nu (τ i)) (fun i => LSM_rn (τ i) (s i))
    (fun i => Measure.measurable_rnDeriv _ _), withDensity_apply _ hT]
  rfl
theorem LSM_gapp (S : Set G) (T : Set (∀ i : Fin (d + 1), L i)) (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    globalJoint τ d (S ×ˢ T) = ∑ z, Measure.dirac z S * ∫⁻ x in T, LSM_gh τ d z x ∂LSM_gnu τ d := by
  classical
  have hmeas : ∀ s : Fin (d + 1) → G, Measurable fun x : (∀ i : Fin (d + 1), L i) =>
      ∏ i : Fin (d + 1), LSM_rn (τ i) (s i) (x i) := fun s =>
    Finset.measurable_prod _ fun i _ => (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)
  have hR : ∀ z, ∫⁻ x in T, LSM_gh τ d z x ∂LSM_gnu τ d =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (d + 1) → G => ∑ i, s i = z),
        ((Fintype.card G : ℝ≥0∞)⁻¹) ^ (d + 1) * ∫⁻ x in T, ∏ i : Fin (d + 1), LSM_rn (τ i) (s i) (x i) ∂LSM_gnu τ d := by
    intro z
    unfold LSM_gh
    rw [lintegral_finsetSum (f := fun (s : Fin (d + 1) → G) (x : ∀ i : Fin (d + 1), L i) => ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i)) _
      (fun s _ => Finset.measurable_prod _ fun i _ => (LSM_hm (τ i) (s i)).comp (measurable_pi_apply i))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← lintegral_const_mul _ (hmeas s)]
    refine lintegral_congr fun x => ?_
    unfold LSM_h
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hR, Finset.mul_sum]
  rw [LSM_fiber_sum d (fun z s => Measure.dirac z S * (((Fintype.card G : ℝ≥0∞)⁻¹) ^ (d + 1) *
    ∫⁻ x in T, ∏ i : Fin (d + 1), LSM_rn (τ i) (s i) (x i) ∂LSM_gnu τ d))]
  unfold globalJoint
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    Measure.prod_prod, LSM_pi_app τ d _ T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
theorem LSM_gpost :
    (globalJoint τ d).snd = LSM_gnu τ d ∧
    (globalJoint τ d).fst = (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac a ∧
    (∀ a, firstMarginal (globalJoint τ d) a = (Fintype.card G : ℝ)⁻¹) ∧
    globalJoint τ d ≪ (globalJoint τ d).fst.prod (globalJoint τ d).snd ∧
    (∀ᵐ z ∂((globalJoint τ d).fst.prod (globalJoint τ d).snd),
      (globalJoint τ d).rnDeriv ((globalJoint τ d).fst.prod (globalJoint τ d).snd) z =
        (Fintype.card G : ℝ≥0∞) * LSM_gh τ d z.1 z.2) ∧
    (∀ a, ∀ᵐ b ∂LSM_gnu τ d, likelihoodRatio (globalJoint τ d) a b =
      (Fintype.card G : ℝ) * (LSM_gh τ d a b).toReal) ∧
    (∀ a, ∀ᵐ b ∂LSM_gnu τ d, posterior (globalJoint τ d) a b = (LSM_gh τ d a b).toReal) :=
  LSR_post (LSM_gnu τ d) (LSM_gh τ d) (LSM_ghm τ d) (LSM_ghsum τ d) (LSM_ghint τ d) (globalJoint τ d)
    (LSM_gapp τ d)
end Global
end LeakageSpectral.Shannon
end LSmodModel
section LSmodMain
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace LeakageSpectral.Shannon
section Main
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
  (d : ℕ)
theorem LSN_local_ae (i : ℕ) :
    ∀ᵐ l ∂LSM_nu (τ i), (∀ s, posterior (localJoint (τ i)) s l = (LSM_h (τ i) s l).toReal) ∧
      (∀ s, LSM_h (τ i) s l ≠ ∞) ∧ ∑ s, (LSM_h (τ i) s l).toReal = 1 := by
  obtain ⟨-, -, -, -, -, -, hpost⟩ := LSM_post (τ i)
  filter_upwards [ae_all_iff.2 hpost, LSM_hsum (τ i),
    LSG_sum_toReal (LSM_nu (τ i)) (LSM_h (τ i)) (LSM_hsum (τ i))] with l h1 h2 h3
  refine ⟨h1, fun s => ?_, h3.1⟩
  have : LSM_h (τ i) s l ≤ 1 :=
    h2 ▸ Finset.single_le_sum (f := fun a => LSM_h (τ i) a l) (fun _ _ => zero_le) (Finset.mem_univ s)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top this
theorem LSN_dft_local (i : ℕ) (w : AddChar G ℂ) :
    ∀ᵐ l ∂LSM_nu (τ i), posteriorDFT (localJoint (τ i)) w l =
      ∑ a, ((LSM_h (τ i) a l).toReal : ℂ) * w a := by
  filter_upwards [LSN_local_ae τ i] with l hl
  unfold posteriorDFT
  simp only [hl.1]
open Classical in
theorem LSN_eq15 (w : AddChar G ℂ) :
    ∀ᵐ x ∂(globalJoint τ d).snd,
      posteriorDFT (globalJoint τ d) w x = ∏ i : Fin (d + 1), posteriorDFT (localJoint (τ i)) w (x i) := by
  obtain ⟨hsnd, -, -, -, -, -, hpost⟩ := LSM_gpost τ d
  rw [hsnd]
  filter_upwards [ae_all_iff.2 hpost,
    LSM_g_ae τ d (fun i l => (∀ s, posterior (localJoint (τ i)) s l = (LSM_h (τ i) s l).toReal) ∧
      (∀ s, LSM_h (τ i) s l ≠ ∞) ∧ ∑ s, (LSM_h (τ i) s l).toReal = 1) (fun i => LSN_local_ae τ i)]
    with x hg hl
  unfold posteriorDFT
  simp only [hg, (hl _).1]
  unfold LSM_gh
  have hfin : ∀ s : Fin (d + 1) → G, ∏ i : Fin (d + 1), LSM_h (τ i) (s i) (x i) ≠ ∞ := fun s =>
    ENNReal.prod_ne_top fun i _ => (hl i).2.1 (s i)
  simp_rw [ENNReal.toReal_sum (fun s _ => hfin s), ENNReal.toReal_prod]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [LSM_fiber_sum d (fun z s => (∏ i : Fin (d + 1), ((LSM_h (τ i) (s i) (x i)).toReal : ℂ)) * w z)]
  simp_rw [LSM_char_sum w Finset.univ, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem LSN_energy_global (w : AddChar G ℂ) :
    fourierEnergy (globalJoint τ d) w = ∏ i : Fin (d + 1), fourierEnergy (localJoint (τ i)) w := by
  have h15 := LSN_eq15 τ d w
  obtain ⟨hsnd, -⟩ := LSM_gpost τ d
  unfold fourierEnergy
  rw [integral_congr_ae (h15.mono fun x hx => by
    show ‖posteriorDFT (globalJoint τ d) w x‖ ^ 2 =
      ∏ i : Fin (d + 1), ‖posteriorDFT (localJoint (τ i)) w (x i)‖ ^ 2
    rw [hx, norm_prod, Finset.prod_pow])]
  rw [hsnd]
  unfold LSM_gnu
  rw [integral_fintype_prod_eq_prod (f := fun (i : Fin (d + 1)) (l : L i) =>
    ‖posteriorDFT (localJoint (τ i)) w l‖ ^ 2)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(LSM_post (τ i)).1]
theorem LSN_chi_local (i : ℕ) :
    chiSquareMI (localJoint (τ i)) = ∑ w : NontrivialChar G, fourierMode (τ i) w :=
  LSG_parseval (LSM_nu (τ i)) (LSM_h (τ i)) (LSM_hm (τ i)) (LSM_hsum (τ i)) (LSM_hint (τ i))
    (localJoint (τ i)) (LSM_app (τ i))
theorem LSN_diagonal :
    chiSquareMI (globalJoint τ d) = ∑ w : NontrivialChar G, ∏ i : Fin (d + 1), fourierMode (τ i) w := by
  rw [LSG_parseval (LSM_gnu τ d) (LSM_gh τ d) (LSM_ghm τ d) (LSM_ghsum τ d) (LSM_ghint τ d)
    (globalJoint τ d) (LSM_gapp τ d)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LSN_energy_global]
  rfl
theorem LSN_mode_nonneg (i : ℕ) (w : NontrivialChar G) : 0 ≤ fourierMode (τ i) w :=
  integral_nonneg fun _ => by positivity
open Classical in
theorem LSN_collision (Q : Fin (d + 1) → NontrivialChar G → ℝ) :
    collisionProb Q = ∑ w : NontrivialChar G, ∏ i, Q i w := by
  unfold collisionProb
  rw [← Finset.sum_image (f := fun W : Fin (d + 1) → NontrivialChar G => ∏ i, Q i (W i))
    (g := fun w : NontrivialChar G => fun _ : Fin (d + 1) => w)
    (fun a _ b _ hab => congrFun hab 0)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext W
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hW; exact ⟨W 0, funext fun i => hW 0 i⟩
  · rintro ⟨w, rfl⟩ i j; rfl
theorem LSN_theorem1 :
    chiSquareMI (globalJoint τ d) =
      spectralAlignment τ d * ∏ i : Fin (d + 1), chiSquareMI (localJoint (τ i)) := by
  classical
  rw [LSN_diagonal]
  unfold spectralAlignment
  rw [LSN_collision]
  simp_rw [LSN_chi_local τ]
  by_cases h0 : ∏ i : Fin (d + 1), ∑ w : NontrivialChar G, fourierMode (τ (i : ℕ)) w = 0
  · rw [h0, mul_zero]
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => LSN_mode_nonneg τ i w)).1 hi
    exact Finset.sum_eq_zero fun w _ => Finset.prod_eq_zero (Finset.mem_univ i) (hz w (Finset.mem_univ _))
  · unfold spectrum
    simp_rw [Finset.prod_div_distrib]
    rw [← Finset.sum_div, div_mul_cancel₀ _ h0]
end Main
section Sharp
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : Type*} [MeasurableSpace L] (τ : Kernel G L) [IsMarkovKernel τ]
theorem LSN_f_eq (r : ℝ) : f r = InformationTheory.klFun r := by
  unfold f; rw [InformationTheory.klFun_apply]; ring
theorem LSN_fg (r : ℝ) (hr : 0 ≤ r) : f r * g r = (r - 1) ^ 2 := by
  unfold g
  by_cases h1 : r = 1
  · subst h1; simp [f]
  · rw [if_neg h1]
    have : f r ≠ 0 := by
      rw [LSN_f_eq]; intro h; exact h1 ((InformationTheory.klFun_eq_zero_iff hr).1 h)
    field_simp
theorem LSN_sharp (hI : 0 < shannonMI (localJoint τ)) :
    chiSquareMI (localJoint τ) = sharpness τ * shannonMI (localJoint τ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfm : Measurable f := by unfold f; fun_prop
  have hr : Measurable fun x : G × L => likelihoodRatio (localJoint τ) x.1 x.2 :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hdm : Measurable fun x : G × L => ENNReal.ofReal (f (likelihoodRatio (localJoint τ) x.1 x.2) /
      (Real.log 2 * shannonMI (localJoint τ))) :=
    ((hfm.comp hr).div_const _).ennreal_ofReal
  unfold sharpness sharpnessMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdm.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpt : ∀ x : G × L, (ENNReal.ofReal (f (likelihoodRatio (localJoint τ) x.1 x.2) /
      (Real.log 2 * shannonMI (localJoint τ)))).toReal • g (likelihoodRatio (localJoint τ) x.1 x.2) =
      (likelihoodRatio (localJoint τ) x.1 x.2 - 1) ^ 2 / (Real.log 2 * shannonMI (localJoint τ)) := by
    intro x
    have h0 : 0 ≤ likelihoodRatio (localJoint τ) x.1 x.2 := ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal (div_nonneg (by rw [LSN_f_eq]; exact InformationTheory.klFun_nonneg h0)
      (by positivity)), smul_eq_mul, div_mul_eq_mul_div, LSN_fg _ h0]
  simp_rw [hpt]
  rw [integral_div, LSG_sq_integral (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ) (LSM_hint τ)
    (localJoint τ) (LSM_app τ)]
  field_simp
end Sharp
section Final
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
theorem LSN_dft_bound (i : ℕ) (hρ : rhoStar τ ≠ ⊤) :
    ∀ᵐ l ∂LSM_nu (τ i), ∀ w : NontrivialChar G,
      ‖posteriorDFT (localJoint (τ i)) w.1 l‖ ≤ (rhoStar τ).toReal := by
  rw [ae_all_iff]
  intro w
  have h1 := ENNReal.ae_le_essSup (μ := (localJoint (τ i)).snd)
    (fun l => ‖posteriorDFT (localJoint (τ i)) w.1 l‖ₑ)
  have hle : essSup (fun l => ‖posteriorDFT (localJoint (τ i)) w.1 l‖ₑ) (localJoint (τ i)).snd ≤
      rhoStar τ := by
    unfold rhoStar
    exact le_iSup₂_of_le (f := fun (i : ℕ) (w : NontrivialChar G) =>
      essSup (fun l => ‖posteriorDFT (localJoint (τ i)) w.1 l‖ₑ) (localJoint (τ i)).snd) i w le_rfl
  rw [(LSM_post (τ i)).1] at h1 hle
  filter_upwards [h1] with l hl
  simpa using ENNReal.toReal_mono hρ (hl.trans hle)
theorem LSN_card_nc : (Fintype.card (NontrivialChar G) : ℝ) = (Fintype.card G : ℝ) - 1 := by
  rw [LSF_card_nontrivial, Nat.cast_sub (Fintype.card_pos), Nat.cast_one]
theorem LSN_eq16_pt (d : ℕ) (hρ : rhoStar τ ≠ ⊤) :
    ∀ᵐ x ∂(globalJoint τ d).snd, ∀ z : G,
        |posterior (globalJoint τ d) z x / firstMarginal (globalJoint τ d) z - 1| ≤
            ∑ w : NontrivialChar G, ‖posteriorDFT (globalJoint τ d) w.1 x‖ ∧
          ∑ w : NontrivialChar G, ‖posteriorDFT (globalJoint τ d) w.1 x‖ ≤
            ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) := by
  obtain ⟨hsnd, -, hfm, -, -, -, hpost⟩ := LSM_gpost τ d
  have h15 : ∀ᵐ x ∂(globalJoint τ d).snd, ∀ w : NontrivialChar G,
      posteriorDFT (globalJoint τ d) w.1 x =
        ∏ i : Fin (d + 1), posteriorDFT (localJoint (τ i)) w.1 (x i) :=
    ae_all_iff.2 fun w => LSN_eq15 τ d w.1
  rw [hsnd] at h15 ⊢
  filter_upwards [h15, LSM_g_ae τ d (fun i l => ∀ w : NontrivialChar G,
      ‖posteriorDFT (localJoint (τ i)) w.1 l‖ ≤ (rhoStar τ).toReal) (fun i => LSN_dft_bound τ i hρ),
    ae_all_iff.2 hpost, LSG_sum_toReal (LSM_gnu τ d) (LSM_gh τ d) (LSM_ghsum τ d)]
    with x h15x hlx hpx hsx
  intro z
  constructor
  · rw [hfm z]
    have hs1 : ∑ a, posterior (globalJoint τ d) a x = 1 := by simp_rw [hpx]; exact hsx.1
    exact LSF_inversion_bound (fun a => posterior (globalJoint τ d) a x) hs1 z
  · have hρ0 : 0 ≤ (rhoStar τ).toReal := ENNReal.toReal_nonneg
    calc ∑ w : NontrivialChar G, ‖posteriorDFT (globalJoint τ d) w.1 x‖
        = ∑ w : NontrivialChar G, ∏ i : Fin (d + 1), ‖posteriorDFT (localJoint (τ i)) w.1 (x i)‖ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [h15x w, norm_prod]
      _ ≤ ∑ _w : NontrivialChar G, (rhoStar τ).toReal ^ (d + 1) := by
          refine Finset.sum_le_sum fun w _ => ?_
          calc ∏ i : Fin (d + 1), ‖posteriorDFT (localJoint (τ i)) w.1 (x i)‖
              ≤ ∏ _i : Fin (d + 1), (rhoStar τ).toReal :=
                Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hlx i w
            _ = (rhoStar τ).toReal ^ (d + 1) := by simp
      _ = ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, LSN_card_nc]
theorem LSN_rho_lt (hρ : rhoStar τ < 1) : (rhoStar τ).toReal < 1 := by
  have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hρ
  simpa using this
theorem LSN_delta_tendsto (hρ : rhoStar τ < 1) :
    Filter.Tendsto (fun d : ℕ => ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1))
      Filter.atTop (nhds 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg (LSN_rho_lt τ hρ)
  have h2 := (h1.comp (Filter.tendsto_add_atTop_nat 1)).const_mul ((Fintype.card G : ℝ) - 1)
  simpa using h2
theorem LSN_chi_nonneg (d : ℕ) : 0 ≤ chiSquareMI (globalJoint τ d) := by
  rw [LSN_diagonal]
  exact Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => LSN_mode_nonneg τ i w
theorem LSN_b3 (d : ℕ) (hρ : rhoStar τ < 1)
    (hδ : ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) ≤ 1) :
    |shannonMI (globalJoint τ d) * Real.log 2 - chiSquareMI (globalJoint τ d) / 2| ≤
      12 * (((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1)) *
        chiSquareMI (globalJoint τ d) := by
  obtain ⟨hsnd, -, hfm, -, -, -, hpost⟩ := LSM_gpost τ d
  have hm0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine LSG_b3 (LSM_gnu τ d) (LSM_gh τ d) (LSM_ghm τ d) (LSM_ghsum τ d) (LSM_ghint τ d)
    (globalJoint τ d) (LSM_gapp τ d) _ hδ ?_
  have h16 := LSN_eq16_pt τ d hρ.ne_top
  rw [hsnd] at h16
  filter_upwards [h16, ae_all_iff.2 hpost] with x hx hpx
  intro a
  have := hx a
  rw [hpx a, hfm a, div_inv_eq_mul, mul_comm] at this
  exact this.1.trans this.2
noncomputable def LSN_eps (d : ℕ) : ℝ :=
  open Classical in
  if chiSquareMI (globalJoint τ d) = 0 then 0
  else 2 * Real.log 2 * shannonMI (globalJoint τ d) / chiSquareMI (globalJoint τ d) - 1
theorem LSN_eps_spec (d : ℕ) (hρ : rhoStar τ < 1)
    (hδ : ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) ≤ 1) :
    |LSN_eps τ d| ≤ 24 * (((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1)) ∧
      shannonMI (globalJoint τ d) = (1 + LSN_eps τ d) / (2 * Real.log 2) * chiSquareMI (globalJoint τ d) := by
  have hb := LSN_b3 τ d hρ hδ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ0 : 0 ≤ ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) := by
    have : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have := ENNReal.toReal_nonneg (a := rhoStar τ)
    positivity
  have hc0 := LSN_chi_nonneg τ d
  unfold LSN_eps
  by_cases h0 : chiSquareMI (globalJoint τ d) = 0
  · rw [if_pos h0]
    rw [h0] at hb
    simp only [mul_zero, zero_div, sub_zero, abs_nonpos_iff, mul_eq_zero, hl2.ne', or_false] at hb
    refine ⟨by simp; positivity, by rw [hb, h0]; simp⟩
  · rw [if_neg h0]
    have hcp : 0 < chiSquareMI (globalJoint τ d) := lt_of_le_of_ne hc0 (Ne.symm h0)
    constructor
    · rw [show 2 * Real.log 2 * shannonMI (globalJoint τ d) / chiSquareMI (globalJoint τ d) - 1 =
          2 * (shannonMI (globalJoint τ d) * Real.log 2 - chiSquareMI (globalJoint τ d) / 2) /
            chiSquareMI (globalJoint τ d) by field_simp]
      rw [abs_div, abs_mul, abs_of_pos hcp, div_le_iff₀ hcp]
      norm_num
      nlinarith
    · field_simp
      ring
end Final
theorem LSN_theorem_2 {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
    (hdep : ∀ i, 0 < shannonMI (localJoint (τ i))) (hρ : rhoStar τ < 1) :
    (∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ᶠ d in Filter.atTop,
          shannonMI (globalJoint τ d) =
            (1 + ε d) / (2 * Real.log 2) * spectralAlignment τ d *
              ∏ i : Fin (d + 1), (sharpness (τ i) * shannonMI (localJoint (τ i)))) ∧
      (fun d => shannonMI (globalJoint τ d)) =Θ[Filter.atTop]
        fun d => spectralAlignment τ d *
          ∏ i : Fin (d + 1), (sharpness (τ i) * shannonMI (localJoint (τ i))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδt := LSN_delta_tendsto τ hρ
  have hev1 : ∀ᶠ d in Filter.atTop,
      ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) ≤ 1 :=
    hδt.eventually (ge_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ d in Filter.atTop,
      ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) ≤ 1 / 48 :=
    hδt.eventually (ge_mem_nhds (by norm_num))
  have hid : ∀ d, ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1) ≤ 1 →
      shannonMI (globalJoint τ d) = (1 + LSN_eps τ d) / (2 * Real.log 2) * spectralAlignment τ d *
        ∏ i : Fin (d + 1), (sharpness (τ i) * shannonMI (localJoint (τ i))) := by
    intro d hd
    rw [(LSN_eps_spec τ d hρ hd).2, LSN_theorem1, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i _ => LSN_sharp (τ i) (hdep i)
  have hε : Filter.Tendsto (LSN_eps τ) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hδt.const_mul 24)
    filter_upwards [hev1] with d hd
    rw [Real.norm_eq_abs]
    exact (LSN_eps_spec τ d hρ hd).1
  refine ⟨⟨LSN_eps τ, hε, hev1.mono fun d hd => hid d hd⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (1 / Real.log 2) ?_
    filter_upwards [hev1, hev2] with d hd hd2
    have he := (LSN_eps_spec τ d hρ hd).1
    have he' : |LSN_eps τ d| ≤ 1 / 2 := by linarith
    rw [hid d hd, mul_assoc, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2), div_le_div_iff₀ (by positivity) hl2]
    have := abs_le.1 he'
    rw [abs_le] at *
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + LSN_eps τ d)]
    nlinarith
  · refine Asymptotics.IsBigO.of_bound (4 * Real.log 2) ?_
    filter_upwards [hev1, hev2] with d hd hd2
    have he := (LSN_eps_spec τ d hρ hd).1
    have he' : |LSN_eps τ d| ≤ 1 / 2 := by linarith
    have := abs_le.1 he'
    rw [hid d hd, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc ((1 + LSN_eps τ d) / (2 * Real.log 2))]
    generalize spectralAlignment τ d *
      ∏ i : Fin (d + 1), (sharpness (τ i) * shannonMI (localJoint (τ i))) = X
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2),
      abs_of_pos (by linarith : (0 : ℝ) < 1 + LSN_eps τ d)]
    have hc : 4 * Real.log 2 * ((1 + LSN_eps τ d) / (2 * Real.log 2)) = 2 * (1 + LSN_eps τ d) := by
      field_simp; ring
    have hX := abs_nonneg X
    calc |X| ≤ 2 * (1 + LSN_eps τ d) * |X| := by nlinarith
      _ = 4 * Real.log 2 * ((1 + LSN_eps τ d) / (2 * Real.log 2) * |X|) := by rw [← mul_assoc, hc]
end LeakageSpectral.Shannon
end LSmodMain
section LSmodMiles
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace LeakageSpectral.Shannon
section LocalM
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : Type*} [MeasurableSpace L] (τ : Kernel G L) [IsMarkovKernel τ]
theorem LSX_parseval_local :
    chiSquareMI (localJoint τ) = ∑ w : NontrivialChar G, fourierMode τ w :=
  LSG_parseval (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ) (LSM_hint τ) (localJoint τ) (LSM_app τ)
theorem LSX_lik (s : G) : ∀ᵐ l ∂(localJoint τ).snd,
    likelihoodRatio (localJoint τ) s l = ((τ s).rnDeriv (localJoint τ).snd l).toReal := by
  obtain ⟨hsnd, -, -, -, -, hlik, -⟩ := LSM_post τ
  rw [hsnd]
  filter_upwards [hlik s] with l hl
  rw [hl]
  unfold LSM_h LSM_rn
  rw [ENNReal.toReal_mul, ← mul_assoc, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
theorem LSX_chi_pos (hI : 0 < shannonMI (localJoint τ)) : 0 < chiSquareMI (localJoint τ) := by
  have hm0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hch := LSG_chiMI (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ) (LSM_hint τ) (localJoint τ) (LSM_app τ)
  have hsh := LSG_shannon (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ) (LSM_hint τ) (localJoint τ) (LSM_app τ)
  have hnn : 0 ≤ chiSquareMI (localJoint τ) := by
    rw [hch]; exact integral_nonneg fun b => Finset.sum_nonneg fun a _ => by positivity
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hci := LSG_chi_integrable (LSM_nu τ) (LSM_h τ) (LSM_hm τ) (LSM_hsum τ)
  rw [hch] at h0
  have hz := (integral_eq_zero_iff_of_nonneg (fun b => Finset.sum_nonneg fun a _ => by positivity) hci).1
    h0.symm
  have : shannonMI (localJoint τ) * Real.log 2 = 0 := by
    rw [hsh]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with b hb
    simp only [Pi.zero_apply] at hb
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).1 hb
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 := hall a (Finset.mem_univ a)
    rw [LSG_pt_chi _ _ hm0] at h1
    have h2 : (Fintype.card G : ℝ) * (LSM_h τ a b).toReal = 1 := by
      have := mul_eq_zero.1 h1
      rcases this with h | h
      · exact absurd h (inv_ne_zero hm0.ne')
      · nlinarith [sq_nonneg ((Fintype.card G : ℝ) * (LSM_h τ a b).toReal - 1)]
    rw [h2, InformationTheory.klFun_one, mul_zero]
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith
theorem LSX_prob (hI : 0 < shannonMI (localJoint τ)) : IsProbabilityMeasure (sharpnessMeasure τ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨-, -, -, hac, -, -, -⟩ := LSM_post τ
  have hfin : IsFiniteMeasure (localJoint τ) := LSR_finite (LSM_nu τ) (LSM_h τ) (LSM_hint τ) _ (LSM_app τ)
  have hkl : shannonMI (localJoint τ) * Real.log 2 =
      ∫ x, InformationTheory.klFun ((localJoint τ).rnDeriv ((localJoint τ).fst.prod (localJoint τ).snd) x).toReal
        ∂((localJoint τ).fst.prod (localJoint τ).snd) := by
    unfold shannonMI
    rw [div_mul_cancel₀ _ hl2.ne', InformationTheory.toReal_klDiv_eq_integral_klFun hac]
  have hint : Integrable (fun x => InformationTheory.klFun
      ((localJoint τ).rnDeriv ((localJoint τ).fst.prod (localJoint τ).snd) x).toReal)
      ((localJoint τ).fst.prod (localJoint τ).snd) := by
    by_contra hni
    rw [integral_undef hni] at hkl
    nlinarith
  constructor
  unfold sharpnessMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpt : ∀ x : G × L, f (likelihoodRatio (localJoint τ) x.1 x.2) /
      (Real.log 2 * shannonMI (localJoint τ)) =
      (Real.log 2 * shannonMI (localJoint τ))⁻¹ * InformationTheory.klFun
        ((localJoint τ).rnDeriv ((localJoint τ).fst.prod (localJoint τ).snd) x).toReal := by
    intro x; rw [LSN_f_eq, div_eq_inv_mul]; rfl
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (ae_of_all _ fun x => mul_nonneg (by positivity) (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)),
    integral_const_mul, ← hkl]
  rw [inv_mul_eq_div, mul_comm (Real.log 2), div_self (by positivity), ENNReal.ofReal_one]
theorem LSX_lemma_1 (hdep : 0 < shannonMI (localJoint τ)) :
    IsProbabilityMeasure (sharpnessMeasure τ) ∧
      (∀ s : G, ∀ᵐ l ∂(localJoint τ).snd,
        likelihoodRatio (localJoint τ) s l = ((τ s).rnDeriv (localJoint τ).snd l).toReal) ∧
      chiSquareMI (localJoint τ) = sharpness τ * shannonMI (localJoint τ) :=
  ⟨LSX_prob τ hdep, LSX_lik τ, LSN_sharp τ hdep⟩
end LocalM
section GlobalM
variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
  (d : ℕ)
theorem LSX_eq_14 :
    chiSquareMI (globalJoint τ d) = ∑ w : NontrivialChar G, fourierEnergy (globalJoint τ d) w.1 :=
  LSG_parseval (LSM_gnu τ d) (LSM_gh τ d) (LSM_ghm τ d) (LSM_ghsum τ d) (LSM_ghint τ d)
    (globalJoint τ d) (LSM_gapp τ d)
theorem LSX_spec (hdep : ∀ i : Fin (d + 1), 0 < shannonMI (localJoint (τ i))) (i : Fin (d + 1)) :
    (∀ w, 0 ≤ spectrum (τ i) w) ∧ ∑ w, spectrum (τ i) w = 1 := by
  have hpos : 0 < ∑ w : NontrivialChar G, fourierMode (τ i) w := by
    rw [← LSX_parseval_local]; exact LSX_chi_pos (τ i) (hdep i)
  refine ⟨fun w => div_nonneg (LSN_mode_nonneg τ i w) hpos.le, ?_⟩
  unfold spectrum
  rw [← Finset.sum_div, div_self hpos.ne']
theorem LSX_renyi (hdep : ∀ i : Fin (d + 1), 0 < shannonMI (localJoint (τ i))) :
    ∀ q : NontrivialChar G → ℝ, (∀ i : Fin (d + 1), spectrum (τ i) = q) →
        spectralAlignment τ d = (2 : ℝ) ^ (-(d : ℝ) * renyiEntropy ((d : ℝ) + 1) q) := by
  intro q hq
  have h0 := LSX_spec τ d hdep 0
  rw [hq 0] at h0
  obtain ⟨hq0, hq1⟩ := h0
  have hk : spectralAlignment τ d = ∑ w, q w ^ (d + 1) := by
    unfold spectralAlignment
    rw [LSN_collision]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_congr rfl fun i _ => congrFun (hq i) w]
    simp
  rw [hk]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [hq1]
  · have hne : ((d : ℝ) + 1) ≠ 1 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      linarith
    unfold renyiEntropy
    rw [if_neg hne]
    have hrp : ∀ w, q w ^ ((d : ℝ) + 1) = q w ^ (d + 1) := fun w => by
      rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp_rw [hrp]
    have hS : 0 < ∑ w, q w ^ (d + 1) := by
      by_contra hle
      rw [not_lt] at hle
      have hz : ∀ w, q w ^ (d + 1) = 0 := fun w =>
        le_antisymm ((Finset.single_le_sum (f := fun w => q w ^ (d + 1))
          (fun w _ => pow_nonneg (hq0 w) _) (Finset.mem_univ w)).trans hle) (pow_nonneg (hq0 w) _)
      have : ∑ w, q w = 0 := Finset.sum_eq_zero fun w _ =>
        (pow_eq_zero_iff (Nat.succ_ne_zero d)).1 (hz w)
      linarith
    have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show -(d : ℝ) * (1 / (1 - ((d : ℝ) + 1)) * Real.logb 2 (∑ w, q w ^ (d + 1))) =
      Real.logb 2 (∑ w, q w ^ (d + 1)) by field_simp; ring]
    rw [Real.rpow_logb (by norm_num) (by norm_num) hS]
theorem LSX_theorem_1 (hdep : ∀ i : Fin (d + 1), 0 < shannonMI (localJoint (τ i))) :
    (∀ i : Fin (d + 1), (∀ w, 0 ≤ spectrum (τ i) w) ∧ ∑ w, spectrum (τ i) w = 1) ∧
      chiSquareMI (globalJoint τ d) =
        spectralAlignment τ d * ∏ i : Fin (d + 1), chiSquareMI (localJoint (τ i)) ∧
      ∀ q : NontrivialChar G → ℝ, (∀ i : Fin (d + 1), spectrum (τ i) = q) →
        spectralAlignment τ d = (2 : ℝ) ^ (-(d : ℝ) * renyiEntropy ((d : ℝ) + 1) q) :=
  ⟨LSX_spec τ d hdep, LSN_theorem1 τ d, LSX_renyi τ d hdep⟩
end GlobalM
end LeakageSpectral.Shannon
end LSmodMiles
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open LeakageSpectral.Shannon in
theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
    {L : ℕ → Type*} [∀ i, MeasurableSpace (L i)] (τ : ∀ i, Kernel G (L i)) [∀ i, IsMarkovKernel (τ i)]
    (hdep : ∀ i, 0 < shannonMI (localJoint (τ i))) (hρ : rhoStar τ < 1) :
    (∀ d : ℕ, ∀ᵐ x ∂(globalJoint τ d).snd, ∀ z : G,
        |posterior (globalJoint τ d) z x / firstMarginal (globalJoint τ d) z - 1| ≤
            ∑ w : NontrivialChar G, ‖posteriorDFT (globalJoint τ d) w.1 x‖ ∧
          ∑ w : NontrivialChar G, ‖posteriorDFT (globalJoint τ d) w.1 x‖ ≤
            ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1)) ∧
      Filter.Tendsto (fun d : ℕ => ((Fintype.card G : ℝ) - 1) * (rhoStar τ).toReal ^ (d + 1))
        Filter.atTop (nhds 0) := ⟨fun d => LSN_eq16_pt τ d hρ.ne_top, LSN_delta_tendsto τ hρ⟩
