-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.FPw.gaussianInner_polynomial_jet
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:19:18.665862+00:00
-- url     : https://prove2.me/submissions/aff65b9c-9e97-4e3e-856e-b41f412d60b6

import Definitions.hex_98.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaIPZeroRight
import Definitions.hex_20.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FourierProjections_PaPolyTranslate
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.I2.FPw
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical

lemma pdm : ∀ (n : ℕ) (m : Fin n → ι) (β : ι →₀ ℕ) (a : ℂ),
    MvPolynomial.constantCoeff (paPD n m (MvPolynomial.monomial β a)) =
      if Finsupp.toMultiset β = (List.ofFn m : Multiset ι) then a * paFact β else 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro m β a
    simp only [paPD, List.ofFn_zero, Multiset.coe_nil, MvPolynomial.constantCoeff_monomial]
    by_cases h : β = 0
    · subst h; simp [paFact]
    · rw [if_neg h, if_neg]
      intro h2
      apply h
      exact (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) (by rw [h2, map_zero])
  | succ n ih =>
    intro m β a
    simp only [paPD, MvPolynomial.pderiv_monomial]
    rw [ih]
    set i := m (Fin.last n) with hi
    have hof : (List.ofFn m : Multiset ι) = (List.ofFn (Fin.init m) : Multiset ι) + {i} := by
      rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]; rfl
    by_cases h0 : β i = 0
    · rw [if_neg (c := Finsupp.toMultiset β = _)]
      · simp [h0]
      · intro h
        have : i ∈ Finsupp.toMultiset β := by rw [h, hof]; simp
        rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at this
        exact this h0
    · have hb : β = (β - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      have htm : Finsupp.toMultiset β = Finsupp.toMultiset (β - Finsupp.single i 1) + {i} := by
        conv_lhs => rw [hb]
        rw [map_add, Finsupp.toMultiset_single, one_smul]
      have hiff : (Finsupp.toMultiset β = (List.ofFn m : Multiset ι)) ↔ Finsupp.toMultiset (β - Finsupp.single i 1) = (List.ofFn (Fin.init m) : Multiset ι) := by
        rw [htm, hof]; exact add_left_inj _
      have hf : paFact β = β i * paFact (β - Finsupp.single i 1) := by
        unfold paFact
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => ((β - Finsupp.single i 1 : ι →₀ ℕ) j).factorial) (Finset.mem_univ i), ← mul_assoc]
        congr 1
        · have : (β - Finsupp.single i 1 : ι →₀ ℕ) i = β i - 1 := by simp
          rw [this]; exact (Nat.mul_factorial_pred h0).symm
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_erase.mp hj).1
          simp [hj']
      by_cases h : Finsupp.toMultiset β = (List.ofFn m : Multiset ι)
      · rw [if_pos h, if_pos (hiff.mp h), hf]; push_cast; ring
      · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma pfd (p : MvPolynomial ι ℂ) (y : EuclideanSpace ℂ ι) :
    HasFDerivAt (paPF p) (∑ i, paPF (MvPolynomial.pderiv i p) y • (EuclideanSpace.proj (𝕜 := ℂ) i)) y := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]
    refine (hasFDerivAt_const a y).congr_fderiv ?_
    symm; exact Finset.sum_eq_zero fun i _ => by simp [paPF]
  | add p q hp hq =>
    have : paPF (p+q) = fun v => paPF p v + paPF q v := by funext v; simp [paPF]
    rw [this]
    refine (hp.add hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← add_smul]; simp [paPF]
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = fun v => paPF p v * (EuclideanSpace.proj (𝕜 := ℂ) j) v := by
      funext v; simp [paPF]
    rw [this]
    refine (hp.mul (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt).congr_fderiv ?_
    have h2 : ∀ i, paPF (MvPolynomial.pderiv i (p * MvPolynomial.X j)) y =
        paPF (MvPolynomial.pderiv i p) y * (EuclideanSpace.proj (𝕜 := ℂ) j) y + (if i = j then paPF p y else 0) := by
      intro i
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases h : i = j
      · subst h; simp [paPF]
      · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp [paPF, h]
    simp only [h2, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [add_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

lemma pfc (p : MvPolynomial ι ℂ) (k : WithTop ℕ∞) : ContDiff ℂ k (paPF p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]; exact contDiff_const
  | add p q hp hq =>
    have : paPF (p+q) = fun v => paPF p v + paPF q v := by funext v; simp [paPF]
    rw [this]; exact hp.add hq
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = fun v => paPF p v * (EuclideanSpace.proj (𝕜 := ℂ) j) v := by
      funext v; simp [paPF]
    rw [this]; exact hp.mul (EuclideanSpace.proj (𝕜 := ℂ) j).contDiff

lemma pfi [DecidableEq ι] : ∀ (n : ℕ) (m : Fin n → ι) (p : MvPolynomial ι ℂ) (x : EuclideanSpace ℂ ι),
    iteratedFDeriv ℂ n (paPF p) x (fun k => EuclideanSpace.single (m k) (1:ℂ)) = paPF (paPD n m p) x := by
  intro n
  induction n with
  | zero => intro m p x; simp [paPD]
  | succ n ih =>
    intro m p x
    rw [iteratedFDeriv_succ_apply_right]
    set v : EuclideanSpace ℂ ι := EuclideanSpace.single (m (Fin.last n)) (1:ℂ) with hv
    have hcd : ContDiff ℂ (⊤ : ℕ∞) (fun y => fderiv ℂ (paPF p) y) := (pfc p ⊤).fderiv_right (by simp)
    have h1 := (ContinuousLinearMap.apply ℂ ℂ v).iteratedFDeriv_comp_left (i := n) hcd.contDiffAt (x := x) (by exact_mod_cast le_top)
    have h2 : (ContinuousLinearMap.apply ℂ ℂ v) ∘ (fun y => fderiv ℂ (paPF p) y) = paPF (MvPolynomial.pderiv (m (Fin.last n)) p) := by
      funext y
      simp only [Function.comp, ContinuousLinearMap.apply_apply]
      rw [(pfd p y).fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (m (Fin.last n))]
      · simp [hv]
      · intro j _ hj; simp [hv, hj]
      · simp
    rw [h2] at h1
    have h3 := ih (Fin.init m) (MvPolynomial.pderiv (m (Fin.last n)) p) x
    rw [h1] at h3
    exact h3

lemma pdpf (α : ι →₀ ℕ) (p : MvPolynomial ι ℂ) : paD α (paPF p) = MvPolynomial.constantCoeff
    (paPD _ (fun k => (Finsupp.toMultiset α).toList.get (k.cast (Multiset.length_toList _).symm)) p) := by
  classical
  unfold paD polyDeriv
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
  rw [pfi]
  simp only [paPF]
  have : (fun i => (0 : EuclideanSpace ℂ ι) i) = 0 := by funext i; simp
  rw [this, MvPolynomial.eval_zero]

lemma ofFn_cast (l : List ι) (N : ℕ) (h : N = l.length) : List.ofFn (fun k : Fin N => l.get (k.cast h)) = l := by
  subst h; simp

lemma pdmono [DecidableEq ι] (α β : ι →₀ ℕ) : paD α (paMono β) = if α = β then (paFact α : ℂ) else 0 := by
  unfold paMono
  rw [pdpf, pdm, ofFn_cast, Multiset.coe_toList, one_mul]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h, if_neg]
    exact fun h2 => h ((Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp) h2).symm

lemma paD_sum (α : ι →₀ ℕ) {κ : Type} (s : Finset κ) (c : κ → ℂ) (p : κ → MvPolynomial ι ℂ) :
    paD α (∑ b ∈ s, c b • paPF (p b)) = ∑ b ∈ s, c b * paD α (paPF (p b)) := by
  unfold paD polyDeriv
  have hf : (∑ b ∈ s, c b • paPF (p b)) = fun y => ∑ b ∈ s, c b • paPF (p b) y := by
    funext y; simp [Finset.sum_apply]
  rw [hf]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [iteratedFDeriv_fun_sum_apply (fun b _ => ((pfc (p b) _).const_smul (c b)).contDiffAt)]
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (fun y => c b • paPF (p b) y) = c b • paPF (p b) from rfl, iteratedFDeriv_const_smul_apply (pfc (p b) _).contDiffAt]
  simp [mul_left_comm]

lemma pjm (c : ℕ) (m : ι →₀ ℕ) : paJet c (paMono m) = if m ∈ paS c then paMono m else 0 := by
  classical
  unfold paJet
  simp only [pdmono]
  have : ∀ α ∈ paS (ι := ι) c, ((if α = m then (paFact α : ℂ) else 0) / (paFact α : ℂ)) • paMono α = if α = m then paMono m else 0 := by
    intro α _
    by_cases h : α = m
    · subst h
      have : (paFact α : ℂ) ≠ 0 := by
        unfold paFact; exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
      simp [this]
    · simp [h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

lemma pjet (c : ℕ) (H : EuclideanSpace ℂ ι → ℂ) {α : ι →₀ ℕ} (hα : α ∈ paS c) : paD α (paJet c H) = paD α H := by
  classical
  unfold paJet
  have h := paD_sum α (paS c) (fun b => paD b H / paFact b) (fun b => MvPolynomial.monomial b 1)
  simp only [← paMono.eq_def] at h
  rw [h]
  simp only [pdmono, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hα]
  have : (paFact α : ℂ) ≠ 0 := by
    unfold paFact; exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  field_simp

def Good (F : EuclideanSpace ℂ ι → ℂ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ v, ‖F v‖ ≤ C * (1 + ‖v‖) ^ d

lemma g_add {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) : Good (F + G) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  obtain ⟨cg, C', d', hC', h'⟩ := hG
  refine ⟨cf.add cg, C + C', max d d', add_nonneg hC hC', fun v => ?_⟩
  have h1 : (1:ℝ) ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h v).trans ?_) ((h' v).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC'

lemma g_mul {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) : Good (F * G) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  obtain ⟨cg, C', d', hC', h'⟩ := hG
  refine ⟨cf.mul cg, C * C', d + d', mul_nonneg hC hC', fun v => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_add]
  calc ‖F v‖ * ‖G v‖ ≤ (C * (1 + ‖v‖) ^ d) * (C' * (1 + ‖v‖) ^ d') :=
        mul_le_mul (h v) (h' v) (norm_nonneg _) (mul_nonneg hC (by positivity))
    _ = _ := by ring

lemma g_const (a : ℂ) : Good (fun _ : EuclideanSpace ℂ ι => a) :=
  ⟨continuous_const, ‖a‖, 0, norm_nonneg _, fun _ => by simp⟩

lemma g_poly (p : MvPolynomial ι ℂ) : Good (paPF p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]; exact g_const a
  | add p q hp hq =>
    have : paPF (p+q) = paPF p + paPF q := by funext v; simp [paPF]
    rw [this]; exact g_add hp hq
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = paPF p * fun v => v j := by
      funext v; simp [paPF]
    rw [this]
    refine g_mul hp ⟨(EuclideanSpace.proj (𝕜 := ℂ) j).continuous, 1, 1, zero_le_one, fun v => ?_⟩
    rw [one_mul, pow_one]
    exact (PiLp.norm_apply_le v j).trans (le_add_of_nonneg_left zero_le_one)

lemma g_mem {c : ℕ} {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) : Good F := by
  unfold paPoly at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨α, _, rfl⟩ := hx; exact g_poly _
  | zero => exact g_const 0
  | add x y _ _ hx hy => exact g_add hx hy
  | smul a x _ hx => exact g_mul (g_const a) hx

lemma g_int {q : ℕ} (hq : 1 ≤ q) {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) :
    Integrable (fun v => F v * (paW q v : ℂ)) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  have hg : Integrable (fun v : EuclideanSpace ℂ ι => Real.exp (-(1:ℝ) * ‖v‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℂ ι) (b := ((1 : ℝ) : ℂ))
      (by simp) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  have hc : Continuous (fun v => F v * (paW q v : ℂ)) := by
    unfold paW; exact cf.mul (by fun_prop)
  refine (hg.const_mul (C * Real.exp ((d:ℝ)^2/4))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ paW q v by unfold paW; positivity)]
  have hw : paW q v ≤ Real.exp (-2 * ‖v‖^2) := by
    unfold paW
    apply Real.exp_le_exp.mpr
    have h3 : (2:ℝ) ≤ q * Real.pi := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖v‖]
  have h1 : (1 + ‖v‖)^d ≤ Real.exp (d * ‖v‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  calc ‖F v‖ * paW q v ≤ (C * Real.exp (d * ‖v‖)) * Real.exp (-2 * ‖v‖^2) :=
        mul_le_mul ((h v).trans (mul_le_mul_of_nonneg_left h1 hC)) hw (by unfold paW; positivity) (by positivity)
    _ ≤ C * Real.exp ((d:ℝ)^2/4) * Real.exp (-(1:ℝ) * ‖v‖ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        nlinarith [sq_nonneg (‖v‖ - d/2)]

lemma g_conj {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) : Good (fun v => (starRingEnd ℂ) (F v)) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  exact ⟨Complex.continuous_conj.comp cf, C, d, hC, fun v => by simpa using h v⟩

lemma g_ip {q : ℕ} (hq : 1 ≤ q) {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) :
    Integrable (fun v => F v * (starRingEnd ℂ) (G v) * (paW q v : ℂ)) :=
  g_int hq (g_mul hF (g_conj hG))

lemma g_sq {q : ℕ} (hq : 1 ≤ q) {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) :
    Integrable (fun v => ‖F v‖ ^ 2 * paW q v) := by
  refine (g_ip hq hF hF).norm.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only []
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ paW q v by unfold paW; positivity), sq]

lemma pn_sq {q : ℕ} {F : EuclideanSpace ℂ ι → ℂ} : (paIP q F F).re = ∫ v, ‖F v‖ ^ 2 * paW q v := by
  have : paIP q F F = ((∫ v, ‖F v‖ ^ 2 * paW q v : ℝ) : ℂ) := by
    unfold paIP
    rw [← integral_complex_ofReal]
    congr 1; funext v
    rw [Complex.mul_conj']; push_cast; ring
  rw [this, Complex.ofReal_re]

lemma orth {q : ℕ} (m α : ι →₀ ℕ) (hne : m ≠ α) : paIP q (paMono m) (paMono α) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ α j := by
    by_contra h
    exact hne (Finsupp.ext fun j => not_not.mp fun h' => h ⟨j, h'⟩)
  set k : ℤ := (m j : ℤ) - (α j : ℤ) with hk
  have hk0 : k ≠ 0 := by omega
  set ζ : ℂ := Complex.exp ((Real.pi / k : ℝ) * Complex.I) with hζ
  have hζn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let u : ι → Circle := fun i => if i = j then Circle.exp (Real.pi / k) else 1
  let R : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    LinearIsometryEquiv.piLpCongrRight 2 (fun i => (rotation (u i)))
  have hR : ∀ v i, (R v) i = (u i : ℂ) * v i := by
    intro v i; simp [R, rotation_apply]
  have hmono : ∀ (β : ι →₀ ℕ) v, paMono β (R v) = ζ ^ (β j) * paMono β v := by
    intro β v
    unfold paMono paPF
    simp only [MvPolynomial.eval_monomial, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [hR, mul_pow, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [u, hζ, Circle.coe_exp]
    · intro i _ hi; simp [u, hi]
    · simp
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hemb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have h1 := hmp.integral_comp hemb (fun v => paMono m v * (starRingEnd ℂ) (paMono α v) * (paW q v : ℂ))
  have h2 : ζ ^ (m j) * (starRingEnd ℂ) (ζ ^ (α j)) = -1 := by
    have hc : (starRingEnd ℂ) ζ = Complex.exp (-((Real.pi / k : ℝ) * Complex.I)) := by
      rw [hζ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [map_pow, hc, hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have : ((m j : ℕ) : ℂ) * ((Real.pi / k : ℝ) * Complex.I) + ((α j : ℕ) : ℂ) * -((Real.pi / k : ℝ) * Complex.I) = Real.pi * Complex.I := by
      have hkc : (k:ℂ) = (m j : ℂ) - (α j : ℂ) := by rw [hk]; push_cast; ring
      have hkne : (k:ℂ) ≠ 0 := by exact_mod_cast hk0
      push_cast
      rw [show ((m j : ℂ)) = (k:ℂ) + (α j : ℂ) by rw [hkc]; ring]
      field_simp
      ring
    rw [this, Complex.exp_pi_mul_I]
  have h3 : ∀ v, paMono m (R v) * (starRingEnd ℂ) (paMono α (R v)) * (paW q (R v) : ℂ) =
      -(paMono m v * (starRingEnd ℂ) (paMono α v) * (paW q v : ℂ)) := by
    intro v
    have hw : paW q (R v) = paW q v := by unfold paW; rw [R.norm_map]
    rw [hmono, hmono, hw, map_mul]
    linear_combination (paMono m v * (starRingEnd ℂ) (paMono α v) * (paW q v : ℂ)) * h2
  simp only [h3, integral_neg] at h1
  unfold paIP
  have h4 := neg_eq_self.mp h1
  exact h4

lemma high {q c : ℕ} {m : ι →₀ ℕ} (hm : m ∉ paS c) (hq : 1 ≤ q)
    {G : EuclideanSpace ℂ ι → ℂ} (hG : G ∈ paPoly c) : paIP q (paMono m) G = 0 := by
  have : Good G ∧ paIP q (paMono m) G = 0 := by
    unfold paPoly at hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      exact ⟨g_poly _, orth m α (fun h => hm (h ▸ hα))⟩
    | zero => exact ⟨g_const 0, by simp [paIP]⟩
    | add x y _ _ hx hy =>
      refine ⟨g_add hx.1 hy.1, ?_⟩
      have gm : Good (paMono m) := g_poly _
      have e : paIP q (paMono m) (x+y) = paIP q (paMono m) x + paIP q (paMono m) y := by
        unfold paIP
        rw [← integral_add (g_ip hq gm hx.1) (g_ip hq gm hy.1)]
        congr 1; funext v; simp [mul_add, add_mul]
      rw [e, hx.2, hy.2, add_zero]
    | smul a x _ hx =>
      refine ⟨g_mul (g_const a) hx.1, ?_⟩
      have e : paIP q (paMono m) (a • x) = (starRingEnd ℂ) a * paIP q (paMono m) x := by
        unfold paIP
        rw [← integral_const_mul]
        congr 1; funext v; simp [map_mul]; ring
      rw [e, hx.2, mul_zero]
  exact this.2

theorem _root_.solution {q c d : ℕ} (hq : 1 ≤ q) {S G : EuclideanSpace ℂ ι → ℂ} (hS : S ∈ paPoly d)
    (hG : G ∈ paPoly c) : paIP q S G = paIP q (paJet c S) G  := by
  classical
  have gG := g_mem hG
  have lin : ∀ (S : EuclideanSpace ℂ ι → ℂ), S ∈ paPoly d → Good S ∧ ∃ T : EuclideanSpace ℂ ι → ℂ, Good T ∧ paJet c S = T ∧ paIP q S G = paIP q T G ∧ ∃ p : MvPolynomial ι ℂ, S = paPF p := by
    intro S hS
    unfold paPoly at hS
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, _, rfl⟩ := hx
      refine ⟨g_poly _, paJet c (paMono m), ?_, rfl, ?_, MvPolynomial.monomial m 1, rfl⟩
      · rw [pjm]; split
        · exact g_poly _
        · exact g_const 0
      · rw [pjm]; split
        · rfl
        · rename_i h
          rw [high h hq hG]; simp [paIP]
    | zero =>
      have hz : paJet c (0 : EuclideanSpace ℂ ι → ℂ) = 0 := by
        have h0 : (0 : EuclideanSpace ℂ ι → ℂ) = paPF 0 := by funext v; simp [paPF]
        unfold paJet
        refine Finset.sum_eq_zero fun α _ => ?_
        conv_lhs => rw [h0, pdpf]
        have : ∀ (n : ℕ) (mm : Fin n → ι), paPD n mm (0 : MvPolynomial ι ℂ) = 0 := by
          intro n; induction n with
          | zero => intro mm; rfl
          | succ n ih => intro mm; simp [paPD, ih]
        simp [this]
      exact ⟨g_const 0, 0, g_const 0, hz, rfl, 0, by funext v; simp [paPF]⟩
    | add x y _ _ hx hy =>
      obtain ⟨gx, Tx, gTx, jx, ix, px, ex⟩ := hx
      obtain ⟨gy, Ty, gTy, jy, iy, py, ey⟩ := hy
      refine ⟨g_add gx gy, Tx + Ty, g_add gTx gTy, ?_, ?_, px + py, by rw [ex, ey]; funext v; simp [paPF]⟩
      · rw [← jx, ← jy]
        have hs : ∀ α : ι →₀ ℕ, paD α (x + y) = paD α x + paD α y := by
          intro α
          have h := paD_sum α (Finset.univ : Finset (Fin 2)) (fun _ => 1) ![px, py]
          simp only [Fin.sum_univ_two, one_smul, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
          rw [ex, ey]; exact h
        unfold paJet
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ => by rw [hs, add_div, add_smul]
      · have e : ∀ a b : EuclideanSpace ℂ ι → ℂ, Good a → Good b → paIP q (a+b) G = paIP q a G + paIP q b G := by
          intro a b ga gb
          unfold paIP
          rw [← integral_add (g_ip hq ga gG) (g_ip hq gb gG)]
          congr 1; funext v; simp [add_mul]
        rw [e x y gx gy, e _ _ gTx gTy, ix, iy]
    | smul a x _ hx =>
      obtain ⟨gx, Tx, gTx, jx, ix, px, ex⟩ := hx
      refine ⟨g_mul (g_const a) gx, a • Tx, g_mul (g_const a) gTx, ?_, ?_, MvPolynomial.C a * px, by rw [ex]; funext v; simp [paPF]⟩
      · rw [← jx]
        have hs : ∀ α : ι →₀ ℕ, paD α (a • x) = a * paD α x := by
          intro α
          have h := paD_sum α (Finset.univ : Finset (Fin 1)) (fun _ => a) (fun _ => px)
          simp only [Finset.univ_unique, Finset.sum_singleton] at h
          rw [ex]; exact h
        unfold paJet
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun α _ => by rw [hs, smul_smul, mul_div_assoc]
      · have e : ∀ b : EuclideanSpace ℂ ι → ℂ, paIP q (a • b) G = a * paIP q b G := by
          intro b
          unfold paIP
          rw [← integral_const_mul]
          congr 1; funext v; simp; ring
        rw [e, e, ix]
  obtain ⟨_, T, _, jT, iT, _⟩ := lin S hS
  rw [jT, iT]
