-- Prove2me | solution 1 for FasterRandDD.theorem_S4
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:39:14.315669+00:00
-- url     : https://prove2.me/submissions/7e02f645-84ad-46fa-8e57-70712873fb1c

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open FasterRandDD

open MeasureTheory Set NormedSpace
open scoped NNReal
namespace RIAProof
variable {H : Type} [Fintype H] [DecidableEq H]
local notation "A" => Matrix H H ℂ
variable {T : ℝ}
def Lip (T : ℝ) (f : ℝ → A) := ∃ k, LipschitzOnWith k f (Icc 0 T)

lemma Lip.prod {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn j.continuousOn
  refine ⟨(b * l + k * c).toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hb x hx)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))))
    ((norm_mul_le _ _).trans (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
      (hc y hy) (norm_nonneg _) (by positivity)))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact le_of_eq (by ring)

lemma prim {f : ℝ → A} (ht : 0 ≤ T) (hi : IntervalIntegrable f volume 0 T)
    (b : ℝ) (hb : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ b) : Lip T (ria f) := by
  refine ⟨b.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [← uIcc_of_le ht] at hx hy hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hi.mono_set (uIcc_subset_uIcc hy hx))
  unfold ria
  rw [← e,add_sub_cancel_left,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => (hb z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))).trans (Real.le_coe_toNNReal _))

lemma endpoint {f : ℝ → A} {C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C) :
    ‖f T - f 0‖ ≤ C * T := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk hd
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound : ‖∫ x in (0:ℝ)..T, deriv (L ∘ f) x‖ ≤ C * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hd] with x hx
    intro m
    obtain ⟨d,h,b⟩ := hx (uIoc_subset_uIcc m)
    rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
    simpa [hL] using (L.le_of_opNorm_le (le_of_eq hL) d).trans (by simpa using b : 1 * ‖d‖ ≤ C)
  simpa [eq,abs_of_nonneg ht] using bound

lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma isom {U : ℝ → A} {B : ℝ → A} (hU : Lip T U) (hu : U 0 = 1)
    (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (B x))
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • (B x * U x))) x) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := by
  intro t h
  have hstar : Lip T (fun x => star (U x)) := by
    obtain ⟨k,hk⟩ := hU
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  obtain ⟨k,hk⟩ := hstar.prod hU
  have ac := (hk.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl h.2)).absolutelyContinuousOnInterval
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc 0 t → HasDerivAt (fun u => star (U u) * U u) 0 x := by
    filter_upwards [hd] with x hx
    rw [uIcc_of_le h.1]
    intro m
    have m' : x ∈ Icc 0 T := ⟨m.1,m.2.trans h.2⟩
    have d := hx m'
    have a := d.star.mul d
    simpa only [Pi.mul_def, star_neg, star_smul,star_mul,(hs x m').star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,neg_neg,smul_mul_assoc,mul_neg,
      mul_smul_comm,mul_assoc,add_neg_cancel] using a
  obtain ⟨c,hc⟩ := ac.const_of_ae_hasDerivAt_zero hz
  have e := (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simp only [hu,star_one,one_mul] at e
  have b : ‖star (U t) * U t‖ ≤ 1 := e ▸ unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma backwards (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P (T-x)
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (Complex.I • (W x * P)) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((T-x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (Complex.I • (W x * P)) x := by
    have e : W = fun u => exp ((T-u) • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [Function.comp_def,neg_smul,mul_smul_comm] using
      (hasDerivAt_exp_smul_const ((-Complex.I) • P) (T-x)).scomp x
        ((hasDerivAt_id' x).const_sub T)
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖Complex.I • (W x * P)‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le (W x) P).trans
    (mul_le_mul_of_nonneg_right (b x) (norm_nonneg P))

lemma combine {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x + Complex.I • g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  refine ⟨k+l,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,← smul_sub,NNReal.coe_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy)

lemma forward (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P x
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (-(Complex.I • (P * W x))) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact unitBound
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (-(Complex.I • (P * W x))) x := by
    have e : W = fun u => exp (u • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [smul_mul_assoc] using hasDerivAt_exp_smul_const' ((-Complex.I) • P) x
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖-(Complex.I • (P * W x))‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le P (W x)).trans
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg P))

lemma affine {f : ℝ → A} {C D : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hd0 : 0 ≤ D) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C + D*x) :
    ‖f T - f 0‖ ≤ C * T + D * (T^2 / 2) := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have hi : IntervalIntegrable (fun x => D*x) volume 0 T := by
    exact (continuous_const.mul continuous_id').intervalIntegrable _ _
  have bound := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv
    (intervalIntegrable_const (c := C) |>.add hi) (by
      filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Icc] with x hx m
      · obtain ⟨d,h,b⟩ := hx m
        rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
        exact (le_abs_self _).trans ((L.le_of_opNorm_le (le_of_eq hL) d).trans
          (by simpa using b : 1 * ‖d‖ ≤ C + D*x)))
  rw [eq, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at bound
  simpa [smul_eq_mul,mul_comm] using bound

noncomputable def D (p : A) : A →L[ℝ] A :=
  Complex.I • ((ContinuousLinearMap.mul ℝ A).flip p - ContinuousLinearMap.mul ℝ A p)

lemma D_eq (p x : A) : D p x = Complex.I • (x*p - p*x) := rfl

lemma D_bound (p x : A) (k : ℕ) : ‖(D p)^[k] x‖ ≤ (2*‖p‖)^k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',D_eq,norm_smul,Complex.norm_I,one_mul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (norm_nonneg p)]

lemma iter_reg (V : ℝ → A) (ht : 0 ≤ T) (hi : IntervalIntegrable V volume 0 T)
    (J : ℝ) (hj : ∀ x ∈ Icc 0 T, ‖V x‖ ≤ J) (k : ℕ) :
    Lip T (iterInt V (k+1)) ∧
    ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt (iterInt V (k+1)) (iterInt V k x) x := by
  have h : IntervalIntegrable (iterInt V k) volume 0 T ∧
      ∃ b, ∀ x ∈ Icc 0 T, ‖iterInt V k x‖ ≤ b := by
    induction k with
    | zero => exact ⟨hi,J,hj⟩
    | succ k ih =>
      obtain ⟨i,b,hb⟩ := ih
      obtain ⟨l,hl⟩ := prim ht i b hb
      exact ⟨ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht]; exact hl.continuousOn),
        isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn⟩
  obtain ⟨i,b,hb⟩ := h
  refine ⟨prim ht i b hb,?_⟩
  filter_upwards [i.ae_hasDerivAt_integral] with x hx
  intro m
  exact hx (by rwa [uIcc_of_le ht]) 0 left_mem_uIcc

-- Add one endpoint-vanishing correction to trade an integral for a commutator.
lemma step_path (p : A) (hp : IsSelfAdjoint p) (V : ℝ → A)
    (ht : 0 ≤ T) (hi : IntervalIntegrable V volume 0 T)
    (J : ℝ) (hj : ∀ x ∈ Icc 0 T, ‖V x‖ ≤ J)
    (K : ℕ) (hc : IntegralCondition V T K) (R : ℝ → A) (a b : A) :
    let W := fun x => freeEvol p (T-x)
    let E := freeEvol p
    let Good := fun k : ℕ => ∃ F : ℝ → A, Lip T F ∧ F 0 = a ∧ F T = b ∧
      ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt F
        (R x - Complex.I • (W x * ((D p)^[k] (iterInt V k x) * E x))) x
    ∀ k < K, Good k → Good (k+1) := by
  intro W E Good k hk g
  obtain ⟨F,fl,f0,ft,fd⟩ := g
  obtain ⟨_,wl,wd⟩ := backwards p hp T
  obtain ⟨_,el,ed⟩ := forward p hp T
  obtain ⟨il,idv⟩ := iter_reg V ht hi J hj k
  let L := (D p)^k
  let X := fun t => L (iterInt V (k+1) t)
  have xl : Lip T X := by
    obtain ⟨l,h⟩ := il
    exact ⟨_,L.lipschitz.comp_lipschitzOnWith h⟩
  have x0 : X 0 = 0 := by simp [X,iterInt]
  have xt : X T = 0 := by simp [X,hc (k+1) (by omega) hk]
  refine ⟨fun t => F t + Complex.I • (W t * (X t * E t)),
    combine fl (wl.prod (xl.prod el)),by simp [x0,f0],by simp [xt,ft],?_⟩
  filter_upwards [fd,idv] with x df di
  intro m
  have dx : HasDerivAt X (L (iterInt V k x)) x := L.hasFDerivAt.comp_hasDerivAt x (di m)
  have d := (df m).add (((wd x).mul (dx.mul (ed x))).const_smul Complex.I)
  have eq (z : A) : (D p)^[k] z = L z := by
    simp [L]
  rw [Function.iterate_succ_apply',eq]
  rw [eq] at d
  convert d using 1 <;> try rfl
  simp only [W,E,X,D_eq,Pi.mul_apply,mul_add,mul_sub,sub_mul,
    mul_neg,smul_add,smul_sub,smul_neg,mul_smul_comm,smul_mul_assoc,
    smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel

lemma symS (V : ℝ → A) (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (V x))
    (t : ℝ) (ht : t ∈ Icc 0 T) : star (ria V t) = ria V t := by
  let L : A →ₗᵢ[ℝ] A := (starₗᵢ ℝ).toLinearIsometry
  change L (∫ x in (0:ℝ)..t, V x) = _
  rw [← L.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun x hx => (hs x ⟨hx.1,hx.2.trans ht.2⟩).star_eq

lemma sandwich (w a u : A) {C : ℝ} (hw : ‖w‖ ≤ 1) (ha : ‖a‖ ≤ C) (hu : ‖u‖ ≤ 1) :
    ‖w * (a * u)‖ ≤ C := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
  rw [one_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
    (by simpa using ha))

lemma splitD (w p v s u e : A) :
    (Complex.I • (w*p)) * (u + Complex.I • (s * (u-e))) +
    w * (-(Complex.I • ((p+v)*u)) + Complex.I •
      (v * (u-e) + s * (-(Complex.I • ((p+v)*u)) - -(Complex.I • (p*e))))) =
    w * ((s*(p+v)-p*s)*(u-e)) + w * ((s*v)*e) - Complex.I • (w*(v*e)) := by
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_neg,smul_add,smul_sub,smul_neg,
    mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel

lemma diffD (w p v u : A) :
    (Complex.I • (w*p))*u + w * (-(Complex.I • ((p+v)*u))) =
    -(Complex.I • (w*(v*u))) := by
  simp only [mul_add,add_mul,mul_neg,smul_add,mul_smul_comm,smul_mul_assoc,mul_assoc]
  abel
end RIAProof
open RIAProof

theorem matrixS2 {H : Type} [Fintype H] [DecidableEq H]
    (H0 : Matrix H H ℂ) (hH0 : IsSelfAdjoint H0)
    (V : ℝ → Matrix H H ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hVsa : ∀ t ∈ Set.Icc (0 : ℝ) T, IsSelfAdjoint (V t))
    (K : ℕ) (hK : 1 ≤ K) (hcond : IntegralCondition V T K)
    (J ι ν σ : ℝ)
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t‖ ≤ J)
    (hι : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖iterInt V K t‖ ≤ ι)
    (hν : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t * ria V t‖ ≤ ν)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖ria V t‖ ≤ σ)
    (U : ℝ → Matrix H H ℂ) (ul : Lip T U) (u0 : U 0 = 1)
    (ud : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • ((H0 + V x)*U x))) x) :
    ‖U T - freeEvol H0 T‖ ≤
      T * (2 * ‖H0‖) ^ K * ι + T * ν + T ^ 2 / 2 * J * (2 * ‖H0‖ + J) * σ := by
  let B := fun t => H0 + V t
  let G := fun t => B t * U t
  have jc := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,hT⟩)
  have sc := (norm_nonneg _).trans (hσ 0 ⟨le_rfl,hT⟩)
  have hb (t) (ht : t ∈ Icc 0 T) : ‖B t‖ ≤ ‖H0‖ + J :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hJ t ht))
  have ub := isom (B := B) ul u0 (fun t ht => hH0.add (hVsa t ht)) ud
  obtain ⟨wb,wl,wd⟩ := backwards H0 hH0 T
  let W := fun x => freeEvol H0 (T-x)
  let S := ria V
  let E := freeEvol H0
  have ez : E 0 = 1 := by simp [E,freeEvol]
  obtain ⟨eb,el,ed⟩ := forward H0 hH0 T
  have err (t : ℝ) (m : t ∈ Icc 0 T) : ‖U t - E t‖ ≤ J*t := by
    obtain ⟨bw,lw,dw⟩ := backwards H0 hH0 t
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl m.2
    have ltU : Lip t U := by
      obtain ⟨k,h⟩ := ul
      exact ⟨k,h.mono sub⟩
    have b := endpoint m.1 jc (lw.prod ltU) (by
      filter_upwards [ud] with x dx
      intro hx
      refine ⟨-(Complex.I • (freeEvol H0 (t-x) * (V x * U x))), ?_, ?_⟩
      · rw [← diffD _ H0]
        exact (dw x).mul (dx (sub hx))
      · rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
        exact sandwich _ _ _ (bw x) (hJ x (sub hx)) (ub x (sub hx)))
    simpa only [sub_self,sub_zero,u0,mul_one,show freeEvol H0 0 = 1 from ez,one_mul] using b
  -- Separate the nonlinear remainder from the term propagated by free evolution.
  let R := fun x => W x * ((S x * B x - H0 * S x) * (U x - E x)) +
    W x * ((S x * V x) * E x)
  have rb (x : ℝ) (m : x ∈ Icc 0 T) :
      ‖R x‖ ≤ J * (2 * ‖H0‖ + J) * σ * x + ν := by
    have sv : ‖S x * V x‖ ≤ ν := by
      rw [← norm_star,star_mul,(hVsa x m).star_eq,show star (S x) = S x from symS V hVsa x m]
      exact hν x m
    have c : ‖S x * B x - H0 * S x‖ ≤ (2 * ‖H0‖ + J) * σ := by
      apply (norm_sub_le _ _).trans
      apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hσ x m) (hb x m) (norm_nonneg _) sc))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hσ x m) (norm_nonneg _)))).trans
      exact le_of_eq (by ring)
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (sandwich _ _ _ (wb x) sv (eb x))
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (wb x) (norm_nonneg _)).trans
    rw [one_mul]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul c (err x m) (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by ring)
  let Good := fun k : ℕ => ∃ F : ℝ → Matrix H H ℂ, Lip T F ∧ F 0 = E T ∧ F T = U T ∧
      ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt F
        (R x - Complex.I • (W x * ((D H0)^[k] (iterInt V k x) * E x))) x
  have base : Good 0 := by
    have sl := prim hT hVint J hJ
    have dl : Lip T (fun t => U t - E t) := by
      obtain ⟨k,h⟩ := ul
      obtain ⟨l,g⟩ := el
      exact ⟨_,h.sub g⟩
    have st : S T = 0 := hcond 1 le_rfl hK
    refine ⟨fun x => W x * (U x + Complex.I • (S x * (U x - E x))),
      wl.prod (combine ul (sl.prod dl)),?_,?_,?_⟩
    · simp [W,u0,ez,E,freeEvol]
    · simp [W,st,show freeEvol H0 0 = 1 from ez]
    filter_upwards [ud,hVint.ae_hasDerivAt_integral] with x dx ds
    intro m
    have du := dx m
    have dv : HasDerivAt S (V x) x := ds (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    change HasDerivAt _ (R x - Complex.I • (W x * (V x * E x))) x
    unfold R B
    rw [← splitD]
    exact (wd x).mul (du.add ((dv.mul (du.sub (ed x))).const_smul Complex.I))
  have all (k : ℕ) (hk : k ≤ K) : Good k := by
    induction k with
    | zero => exact base
    | succ k ih =>
      exact step_path H0 hH0 V hT hVint J hJ K hcond R (E T) (U T) k hk (ih (by omega))
  obtain ⟨F,fl,f0,ft,fd⟩ := all K le_rfl
  have ic := (norm_nonneg _).trans (hι 0 ⟨le_rfl,hT⟩)
  have nc := (norm_nonneg _).trans (hν 0 ⟨le_rfl,hT⟩)
  have final := affine (C := (2 * ‖H0‖)^K * ι + ν) (D := J * (2 * ‖H0‖ + J) * σ)
    hT (by positivity) (by positivity) fl (by
      filter_upwards [fd] with x dx
      intro m
      refine ⟨_,dx m, (norm_sub_le _ _).trans ?_⟩
      rw [norm_smul,Complex.norm_I,one_mul]
      have h := (D_bound H0 (iterInt V K x) K).trans
        (mul_le_mul_of_nonneg_left (hι x m) (by positivity))
      apply (add_le_add (rb x m) (sandwich _ _ _ (wb x) h (eb x))).trans
      exact le_of_eq (by ring))
  rw [ft,f0] at final
  exact final.trans (le_of_eq (by ring))

namespace Pulse
open RIAProof
open scoped NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

lemma join {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) {u v : ℝ → A}
    (hu : Lip a u) (hv : ∃ l, LipschitzOnWith l v (Icc a b)) (eq : u a = v a) :
    Lip b (fun x => if x ≤ a then u x else v x) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  let c := max k l
  have h := lipschitzOnWith_iff_norm_sub_le.mp (hk.weaken (show k ≤ c from le_max_left _ _))
  have g := lipschitzOnWith_iff_norm_sub_le.mp (hl.weaken (show l ≤ c from le_max_right _ _))
  have cross (x y : ℝ) (hx : x ∈ Icc 0 a) (hy : y ∈ Icc a b) :
      ‖u x - v y‖ ≤ (c:ℝ)*‖x-y‖ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u a) _).trans
    have e := g (show a ∈ Icc a b from ⟨le_rfl,hb⟩) hy
    rw [← eq] at e
    apply (add_le_add (h hx (show a ∈ Icc 0 a from ⟨ha,le_rfl⟩)) e).trans
    rw [← mul_add,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hy.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hy.1))]
    exact le_of_eq (by ring)
  refine ⟨c,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  split_ifs with p q q
  · exact h ⟨hx.1,p⟩ ⟨hy.1,q⟩
  · exact cross x y ⟨hx.1,p⟩ ⟨(not_le.mp q).le,hy.2⟩
  · rw [norm_sub_rev,norm_sub_rev x]
    exact cross y x ⟨hy.1,q⟩ ⟨(not_le.mp p).le,hx.2⟩
  · exact g ⟨(not_le.mp p).le,hx.2⟩ ⟨(not_le.mp q).le,hy.2⟩

lemma path (p : A) (v : ℝ → A) (τ : ℝ) (ht : 0 ≤ τ)
    (F : ℕ → A) (hs : ∀ i, IsSelfAdjoint (F i))
    (hc : ∀ i : ℕ, ∀ t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ), p+v t = F i)
    (n : ℕ) :
    ∃ U : ℝ → A, Lip (n*τ) U ∧ U 0 = 1 ∧
      (∀ᵐ x : ℝ, x ∈ Icc 0 (n*τ) → HasDerivAt U (-(Complex.I • ((p+v x)*U x))) x) ∧
      U (n*τ) = (List.ofFn (fun i : Fin n => freeEvol (F i.val) τ)).reverse.prod := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    refine ⟨fun _ => 1,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩,rfl,?_,by simp⟩
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro m
    exact (hx (le_antisymm m.2 m.1)).elim
  | succ n ih =>
    obtain ⟨U,ul,u0,ud,ue⟩ := ih
    let a := (n:ℝ)*τ
    let R := fun x => freeEvol (F n) (x-a) * U a
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : a ≤ a+τ := by linarith
    have eq : R a = U a := by simp [R,freeEvol]
    have dr (x : ℝ) : HasDerivAt R (-(Complex.I • (F n * R x))) x := by
      have d := (forward (F n) (hs n) τ).2.2 (x-a)
      simpa [Function.comp_def,R,smul_mul_assoc,mul_assoc] using
        ((d.scomp x ((hasDerivAt_id' x).sub_const a)).mul_const (U a))
    have rl : ∃ l, LipschitzOnWith l R (Icc a (a+τ)) := by
      have c : ContinuousOn R (Icc a (a+τ)) := fun x _ => (dr x).continuousAt.continuousWithinAt
      obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
      refine ⟨(‖F n‖*M).toNNReal,(convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x _ => (dr x).hasDerivWithinAt) ?_⟩
      intro x hx
      change ‖-(Complex.I • (F n * R x))‖ ≤ ((‖F n‖*M).toNNReal:ℝ)
      rw [norm_neg,norm_smul,Complex.norm_I,one_mul]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hM x hx)
        (norm_nonneg _)).trans (Real.le_coe_toNNReal _))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨fun x => if x ≤ a then U x else R x,join ha hb ul rl eq.symm,
      by simpa [ha] using u0,?_,?_⟩
    · filter_upwards [ud,volume.ae_ne a,volume.ae_ne (a+τ)] with x dx xa xb
      intro m
      rcases lt_or_gt_of_ne xa with l|l
      · rw [if_pos l.le]
        apply (dx ⟨m.1,l.le⟩).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with y hy using if_pos (le_of_lt hy)
      · rw [if_neg (not_le.mpr l),hc n x ⟨l,by rw [add_mul,one_mul]; exact lt_of_le_of_ne m.2 xb⟩]
        apply (dr x).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l] with y hy using if_neg (not_le.mpr hy)
    · have e : (if a+τ ≤ a then U (a+τ) else R (a+τ)) = R (a+τ) := by
        split
        · rw [show a+τ = a by linarith,eq]
        · rfl
      change (if a+τ ≤ a then U (a+τ) else R (a+τ)) = _
      rw [e,List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.prod_append]
      simp only [R,add_sub_cancel_left,List.reverse_singleton,List.prod_singleton,Fin.val_last,
        Fin.val_castSucc]
      rw [show U a = _ from ue]
end Pulse
namespace CD
noncomputable section
abbrev Reg (f : ℝ → ℝ) := ∀ a b, IntervalIntegrable f volume a b
def Peak (f : ℝ → ℝ) (L m : ℝ) := IsGreatest ((fun t => |f t|) '' Icc 0 L) m
def Copy (f g : ℝ → ℝ) (L d : ℝ) :=
  (∀ t ∈ Ico 0 L, g t = f t) ∧ (∀ t ∈ Ico 0 L, g (L+t) = d * f t)
structure Shape (f : ℝ → ℝ) (L : ℝ) (k : ℕ) (m : ℝ) : Prop where
  len : 0 ≤ L
  reg : Reg f
  cond : IntegralCondition f L k
  pos : ∀ t ∈ Ico 0 L, 0 ≤ iterInt f k t
  mass : iterInt f (k+1) L = m

variable {f g : ℝ → ℝ} {L d m : ℝ} {k : ℕ}
lemma regI (hf : Reg f) (i : ℕ) : Reg (iterInt f i) := by
  induction i with
  | zero => exact hf
  | succ i ih => exact fun a b => (intervalIntegral.continuous_primitive ih 0).intervalIntegrable a b

lemma splitI (hf : Reg f) (a t : ℝ) :
    (∫ x in (0:ℝ)..(a+t), f x) =
    (∫ x in (0:ℝ)..a, f x) + ∫ x in (0:ℝ)..t, f (a+x) := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]

lemma cong {t : ℝ} (ht : t ∈ Icc 0 L) (h : ∀ x ∈ Ico 0 L, f x = g x) :
    (∫ x in (0:ℝ)..t, f x) = ∫ x in (0:ℝ)..t, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne t] with x hx
  rw [uIoc_of_le ht.1]
  intro m
  exact h x ⟨m.1.le,(lt_of_le_of_ne m.2 hx).trans_le ht.2⟩

lemma first (h : Copy f g L d) (i : ℕ) :
    ∀ t ∈ Icc 0 L, iterInt g (i+1) t = iterInt f (i+1) t := by
  induction i with
  | zero => exact fun _ ht => cong ht h.1
  | succ i ih => exact fun _ ht => cong ht (fun x hx => ih x (Ico_subset_Icc_self hx))

lemma second (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) (i : ℕ) (hi : i ≤ k) :
    ∀ t ∈ Icc 0 L, iterInt g (i+1) (L+t) =
      iterInt f (i+1) L + d * iterInt f (i+1) t := by
  induction i with
  | zero =>
    intro t ht
    change (∫ x in (0:ℝ)..(L+t), iterInt g 0 x) = iterInt f 1 L + d * ∫ x in (0:ℝ)..t, iterInt f 0 x
    rw [splitI (regI hg 0),← intervalIntegral.integral_const_mul]
    congr 1
    · exact first h 0 L ⟨hl,le_rfl⟩
    · exact cong ht h.2
  | succ i ih =>
    intro t ht
    change (∫ x in (0:ℝ)..(L+t), iterInt g (i+1) x) =
      iterInt f (i+2) L + d * ∫ x in (0:ℝ)..t, iterInt f (i+1) x
    rw [splitI (regI hg _),← intervalIntegral.integral_const_mul]
    congr 1
    · exact first h (i+1) L ⟨hl,le_rfl⟩
    · apply cong ht
      intro x hx
      rw [ih (by omega) x (Ico_subset_Icc_self hx),hc (i+1) (by omega) hi,zero_add]

lemma inheritC (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) : IntegralCondition g (L+L) k := by
  rintro (_|i) hi hk
  · omega
  rw [second hg hl h hc i (by omega) L ⟨hl,le_rfl⟩,hc _ hi hk]
  ring

lemma inheritP (hg : Reg g) (hl : 0 ≤ L) (h : Copy f g L d)
    (hc : IntegralCondition f L k) (hd : |d| = 1) {i : ℕ} (hi : 1 ≤ i) (hk : i ≤ k)
    (hp : Peak (iterInt f i) L m) : Peak (iterInt g i) (L+L) m := by
  obtain _|i := i
  · omega
  obtain ⟨⟨x,hx,rfl⟩,hu⟩ := hp
  constructor
  · exact ⟨x,⟨hx.1,by linarith [hx.2]⟩,congrArg abs (first h i x hx)⟩
  · rintro _ ⟨t,⟨a,b⟩,rfl⟩
    change |iterInt g (i+1) t| ≤ _
    by_cases e : t ≤ L
    · rw [first h i t ⟨a,e⟩]
      exact hu ⟨t,⟨a,e⟩,rfl⟩
    · have y : t-L ∈ Icc 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t,second hg hl h hc i (by omega) _ y,hc _ hi hk,
        zero_add,abs_mul,hd,one_mul]
      exact hu ⟨t-L,y,rfl⟩

lemma between (s : Shape f L k m) (t : ℝ) (ht : t ∈ Icc 0 L) :
    iterInt f (k+1) t ∈ Icc 0 m := by
  have p (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) :
      0 ≤ ∫ x in u..v, iterInt f k x := by
    rw [intervalIntegral.integral_of_le huv]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne v)] with x hx ne
    exact s.pos x ⟨hu.trans hx.1.le,(lt_of_le_of_ne hx.2 ne).trans_le hv⟩
  refine ⟨p _ _ le_rfl ht.1 ht.2,?_⟩
  rw [← s.mass]
  have e := intervalIntegral.integral_add_adjacent_intervals
    (regI s.reg k 0 t) (regI s.reg k t L)
  exact (le_add_of_nonneg_right (p t L ht.1 ht.2 le_rfl)).trans e.le

lemma plus (s : Shape f L k m) (hg : Reg g) (h : Copy f g L 1) :
    Shape g (L+L) k (2*m) := by
  have hl := s.len
  refine ⟨by linarith,hg,inheritC hg hl h s.cond,?_,?_⟩
  · intro t ht
    obtain ⟨a,b⟩ := ht
    by_cases e : t < L
    · cases k with
      | zero => change 0 ≤ g t; rw [h.1 t ⟨a,e⟩]; exact s.pos t ⟨a,e⟩
      | succ k => rw [first h k t ⟨a,e.le⟩]; exact s.pos t ⟨a,e⟩
    · have y : t-L ∈ Ico 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t]
      cases k with
      | zero =>
        change 0 ≤ g _
        rw [h.2 _ y,one_mul]
        exact s.pos _ y
      | succ k =>
        rw [second hg hl h s.cond k (by omega) _ (Ico_subset_Icc_self y),
          s.cond (k+1) (by omega) le_rfl,zero_add,one_mul]
        exact s.pos _ y
  · rw [second hg hl h s.cond k le_rfl L ⟨hl,le_rfl⟩,s.mass]; ring

lemma minus (s : Shape f L k m) (hg : Reg g) (h : Copy f g L (-1)) :
    Shape g (L+L) (k+1) (L*m) ∧ Peak (iterInt g (k+1)) (L+L) m := by
  have hl := s.len
  have sec := second hg hl h s.cond k le_rfl
  have range (t : ℝ) (ht : t ∈ Icc 0 (L+L)) : iterInt g (k+1) t ∈ Icc 0 m := by
    obtain ⟨a,b⟩ := ht
    by_cases e : t ≤ L
    · rw [first h k t ⟨a,e⟩]; exact between s t ⟨a,e⟩
    · have y : t-L ∈ Icc 0 L := ⟨by linarith,by linarith⟩
      rw [← add_sub_cancel L t,sec _ y,s.mass]
      obtain ⟨l,u⟩ := between s _ y
      exact ⟨by linarith,by linarith⟩
  constructor
  · refine ⟨by linarith,hg,?_,fun t ht => (range t (Ico_subset_Icc_self ht)).1,?_⟩
    · intro i hi hk
      by_cases e : i ≤ k
      · exact inheritC hg hl h s.cond i hi e
      · rw [show i = k+1 by omega,sec L ⟨hl,le_rfl⟩]; ring
    · change (∫ x in (0:ℝ)..L+L, iterInt g (k+1) x) = _
      rw [splitI (regI hg _)]
      have e := first h (k+1) L ⟨hl,le_rfl⟩
      change (∫ x in (0:ℝ)..L, iterInt g (k+1) x) = (∫ x in (0:ℝ)..L, iterInt f (k+1) x) at e
      have eq : (∫ x in (0:ℝ)..L, iterInt g (k+1) (L+x)) =
          ∫ x in (0:ℝ)..L, m - iterInt f (k+1) x := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hl]
        intro x hx
        dsimp only
        rw [sec x hx,s.mass]; ring
      rw [e,eq,intervalIntegral.integral_sub intervalIntegrable_const (regI s.reg _ _ _),
        intervalIntegral.integral_const,smul_eq_mul]; ring
  · constructor
    · refine ⟨L,⟨hl,by linarith⟩,?_⟩
      change |iterInt g (k+1) L| = m
      rw [abs_of_nonneg (range L ⟨hl,by linarith⟩).1,first h k L ⟨hl,le_rfl⟩,s.mass]
    · rintro _ ⟨t,ht,rfl⟩
      exact (abs_of_nonneg (range t ht).1).le.trans (range t ht).2

def half (f : ℝ → ℝ) (L d : ℝ) (t : ℝ) := if t < L then f t else d * f (t-L)
lemma copies (f : ℝ → ℝ) (L d : ℝ) : Copy f (half f L d) L d := by
  exact ⟨fun t ht => if_pos ht.2, fun t ht => by
    simp [half,not_lt.mpr (le_add_of_nonneg_right ht.1)]⟩

lemma rh (hf : Reg f) (L d : ℝ) : Reg (half f L d) := by
  intro a b
  have h : IntervalIntegrable (fun t => d * f (t-L)) volume a b :=
    by simpa using ((hf (a-L) (b-L)).comp_sub_right L (by finiteness)).const_mul d
  rw [intervalIntegrable_iff] at h ⊢
  have i := intervalIntegrable_iff.mp (hf a b)
  let inst : DecidablePred (fun x => x ∈ Iio L) := fun x => inferInstanceAs (Decidable (x < L))
  exact Integrable.piecewise (s := Iio L) (measurableSet_Iio (a := L))
    (Integrable.integrableOn i) (Integrable.integrableOn h)

lemma rs (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) : Reg (cddSign c k τ) := by
  intro a b
  let F := fun n => ∏ i : Fin k, c (digit4 n i)
  have hm : Measurable (cddSign c k τ) :=
    (measurable_of_countable F).comp (measurable_id.div_const τ).nat_floor
  obtain ⟨C,hc⟩ := (Set.finite_range (fun v : Fin k → Fin 4 => ∏ i, c (v i))).isCompact.isBounded.exists_norm_le
  exact (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => hc _ ⟨fun i => digit4 ⌊t/τ⌋₊ i,rfl⟩))

lemma block (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) (j : Fin 4)
    (t : ℝ) (ht : t ∈ Ico 0 (4^k*τ)) (hτ : 0 ≤ τ) :
    cddSign c (k+1) τ ((j:ℝ)*(4^k*τ)+t) = c j * cddSign c k τ t := by
  have hp : 0 < τ := by
    rcases hτ.eq_or_lt with h|h
    · subst τ; simp at ht
    exact h
  have ht0 := div_nonneg ht.1 hτ
  have e : ⌊((j:ℝ)*(4^k*τ)+t)/τ⌋₊ = ⌊t/τ⌋₊ + 4^k*j.val := by
    rw [show ((j:ℝ)*(4^k*τ)+t)/τ = t/τ + ((↑(4^k*j.val : ℕ)):ℝ) by
      push_cast; field_simp; ring, Nat.floor_add_natCast ht0]
  have u : ⌊t/τ⌋₊ < 4^k := (Nat.floor_lt ht0).mpr (by
    push_cast; rw [div_lt_iff₀ hp]; linarith [ht.2])
  have top : digit4 (⌊t/τ⌋₊ + 4^k*j.val) k = j := by
    apply Fin.ext
    simp [digit4,Nat.add_mul_div_left _ _ (by positivity : 0 < 4^k),
      Nat.div_eq_of_lt u,Nat.mod_eq_of_lt j.isLt]
  have low (i : Fin k) : digit4 (⌊t/τ⌋₊ + 4^k*j.val) i.val = digit4 ⌊t/τ⌋₊ i.val := by
    obtain ⟨z,hz⟩ := pow_dvd_pow 4 (show i.val+1 ≤ k from i.isLt)
    apply Fin.ext
    simp only [digit4]
    rw [hz,pow_succ,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  unfold cddSign
  rw [Fin.prod_univ_castSucc]
  simp only [e,Fin.val_last,Fin.val_castSucc,top,low]
  rw [mul_comm]

lemma two (c : Fin 4 → ℝ) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (a b : ℝ)
    (e0 : c 0 = 1) (e1 : c 1 = a) (e2 : c 2 = b) (e3 : c 3 = b*a) :
    let L := 4^k*τ
    Copy (half (cddSign c k τ) L a) (cddSign c (k+1) τ) (L+L) b := by
  intro L
  have q (j : Fin 4) (t : ℝ) (h : t ∈ Ico 0 L) := block c k τ j t h ht
  constructor <;> intro t h <;> unfold half <;> split
  · simpa [e0] using q 0 t ⟨h.1,by assumption⟩
  · have v := q 1 (t-L) ⟨by linarith,by linarith [h.2]⟩
    norm_num [e1,← show L = 4^k*τ from rfl] at v
    simpa using v
  · have v := q 2 t ⟨h.1,by assumption⟩
    norm_num [e2,← show L = 4^k*τ from rfl] at v
    rw [← two_mul]; exact v
  · have v := q 3 (t-L) ⟨by linarith,by linarith [h.2]⟩
    norm_num [e3,← show L = 4^k*τ from rfl] at v
    rw [show L+L+t = 3*L+(t-L) by ring,← mul_assoc b a]
    exact v

lemma init (c : Fin 4 → ℝ) (τ : ℝ) (ht : 0 ≤ τ) : Shape (cddSign c 0 τ) (4^0*τ) 0 τ := by
  refine ⟨by simpa,rs _ _ _,fun i _ _ => by omega,?_,?_⟩
  · intro t _
    simp [iterInt,cddSign]
  · simp [iterInt,cddSign]

lemma xx (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) :
    Shape (cddSign signX k τ) (4^k*τ) k (2^(k*(k+1))*τ^(k+1)) ∧
    (1 ≤ k → Peak (iterInt (cddSign signX k τ) k) (4^k*τ) (2^(k*(k-1)+1)*τ^k)) := by
  induction k with
  | zero => exact ⟨by simpa using init signX τ ht,fun h => by omega⟩
  | succ k ih =>
    have h := plus ih.1 (rh ih.1.reg _ _) (copies _ _ 1)
    have u := minus h (rs _ _ _) (two signX k τ ht 1 (-1) rfl rfl rfl (by rw [mul_one]; rfl))
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ) = 4^(k+1)*τ by ring] at u
    constructor
    · convert u.1 using 1
      rw [show (k+1)*(k+1+1) = k*(k+1)+2*k+2 by ring,pow_add,pow_add, pow_mul (2:ℝ) 2 k]
      norm_num
      ring
    · intro _
      convert u.2 using 1
      rw [Nat.add_sub_cancel,mul_comm (k+1) k,pow_succ]
      ring

lemma yy (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) :
    Shape (cddSign signY k τ) (4^k*τ) k (2^(k^2)*τ^(k+1)) ∧
    (1 ≤ k → Peak (iterInt (cddSign signY k τ) k) (4^k*τ) (2^((k-1)^2)*τ^k)) := by
  induction k with
  | zero => exact ⟨by simpa using init signY τ ht,fun h => by omega⟩
  | succ k ih =>
    have h := minus ih.1 (rh ih.1.reg _ _) (copies _ _ (-1))
    have e := two signY k τ ht (-1) 1 rfl rfl rfl (by rw [one_mul]; rfl)
    have u := plus h.1 (rs _ _ _) e
    have v := inheritP (rs _ _ _) h.1.len e h.1.cond (by norm_num) (by omega) le_rfl h.2
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ) = 4^(k+1)*τ by ring] at u v
    constructor
    · convert u using 1
      rw [show (k+1)^2 = k^2+2*k+1 by ring,pow_add,pow_add,pow_mul]
      norm_num
      ring
    · intro _
      simpa using v

def massZ (i : ℕ) (τ : ℝ) := (2:ℝ)^(i*(i-1)/2)*τ^(i+1)
lemma mz (i : ℕ) (τ : ℝ) :
    massZ (i+1) τ = (2^i*τ)*massZ i τ := by
  unfold massZ
  have e : (i+1)*(i+1-1)/2 = i+i*(i-1)/2 := by
    cases i with
    | zero => decide
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have a : (j+1+1)*(j+1) = 2*(j+1)+(j+1)*j := by ring
      omega
  rw [e,pow_add,pow_succ τ (i+1)]
  ring

def Zdata (f : ℝ → ℝ) (i : ℕ) (τ : ℝ) :=
  Shape f (2^i*τ) i (massZ i τ) ∧
    ∀ j, 1 ≤ j → j ≤ i → Peak (iterInt f j) (2^i*τ) (massZ (j-1) τ)

lemma doubleZ {i : ℕ} {τ : ℝ} (s : Zdata f i τ) (hg : Reg g)
    (h : Copy f g (2^i*τ) (-1)) : Zdata g (i+1) τ := by
  have v := minus s.1 hg h
  unfold Zdata
  rw [show (2:ℝ)^(i+1)*τ = 2^i*τ+2^i*τ by ring,mz i]
  refine ⟨v.1,?_⟩
  intro j hj ji
  by_cases e : j ≤ i
  · exact inheritP hg s.1.len h s.1.cond (by norm_num) hj e (s.2 j hj e)
  rw [show j = i+1 by omega,Nat.add_sub_cancel]
  exact v.2

lemma zz (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) : Zdata (cddSign signZ k τ) (2*k) τ := by
  induction k with
  | zero =>
    exact ⟨by simpa [massZ] using init signZ τ ht,fun j a b => by omega⟩
  | succ k ih =>
    have e : (2:ℝ)^(2*k)*τ = 4^k*τ := by rw [pow_mul]; norm_num
    have h := doubleZ ih (rh ih.1.reg _ _) (copies _ _ (-1))
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    apply doubleZ h (rs _ _ _)
    rw [e,show (2:ℝ)^(2*k+1)*τ = 4^k*τ+4^k*τ by rw [pow_succ]; linarith]
    exact two signZ k τ ht (-1) (-1) rfl rfl rfl (by norm_num; rfl)
end
end CD
open CD
namespace CD
def axis : Fin 3 → Fin 4 → ℝ := ![signX,signY,signZ]
lemma unitSign (a : Fin 3) (r : Fin 4) : |axis a r| = 1 := by
  fin_cases a <;> fin_cases r <;> norm_num [axis,signX,signY,signZ]
lemma unitProd (a : Fin 3) (k : ℕ) (τ t : ℝ) : |cddSign (axis a) k τ t| = 1 := by
  unfold cddSign
  rw [Finset.abs_prod]
  simp [unitSign]
lemma firstPeak (a : Fin 3) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hk : 1 ≤ k) :
    ∃ m ≤ 2*τ, Peak (iterInt (cddSign (axis a) k τ) 1) (4^k*τ) m := by
  induction k, hk using Nat.le_induction with
  | base =>
    fin_cases a
    · exact ⟨_,by norm_num,(xx 1 τ ht).2 le_rfl⟩
    · exact ⟨_,by norm_num; linarith,(yy 1 τ ht).2 le_rfl⟩
    · have z := zz 1 τ ht
      have h := z.2 1 le_rfl (by decide)
      norm_num [massZ] at h
      exact ⟨τ,by linarith,by rw [pow_one]; exact h⟩
  | succ k hk ih =>
    obtain ⟨m,hm,hp⟩ := ih
    let c := axis a
    have cond : IntegralCondition (cddSign c k τ) (4^k*τ) k := by
      unfold c
      fin_cases a
      · exact (xx k τ ht).1.cond
      · exact (yy k τ ht).1.cond
      · have z := (zz k τ ht).1.cond
        rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at z
        exact fun i h u => z i h (by omega)
    have z0 : c 0 = 1 := by unfold c; fin_cases a <;> rfl
    have z3 : c 3 = c 2 * c 1 := by
      unfold c
      fin_cases a
      · change (-1:ℝ) = -1 * 1; ring
      · change (-1:ℝ) = 1 * -1; ring
      · change (1:ℝ) = -1 * -1; ring
    have hl : 0 ≤ (4:ℝ)^k*τ := by positivity
    have h := copies (cddSign c k τ) (4^k*τ) (c 1)
    have hr := rh (rs c k τ) (4^k*τ) (c 1)
    have p := inheritP hr hl h cond (unitSign a 1) le_rfl hk hp
    have q := inheritP (rs c (k+1) τ) (add_nonneg hl hl) (two c k τ ht _ _ z0 rfl rfl z3)
      (inheritC hr hl h cond) (unitSign a 2) le_rfl hk p
    rw [show (4:ℝ)^k*τ+4^k*τ+(4^k*τ+4^k*τ)=4^(k+1)*τ by ring] at q
    exact ⟨m,hm,q⟩

lemma bounds (a : Fin 3) (k : ℕ) (τ : ℝ) (ht : 0 ≤ τ) (hk : 1 ≤ k) :
    let f := cddSign (axis a) k τ
    let L := 4^k*τ
    IntegralCondition f L k ∧
    ∀ t ∈ Icc 0 L, |iterInt f k t| ≤ 2^(k*(k-1)+1)*τ^k := by
  intro f L
  have aux (i : ℕ) (hi : i ≤ k*(k-1)+1)
      (p : Peak (iterInt f k) L (2^i*τ^k)) (t : ℝ) (h : t ∈ Icc 0 L) :
      |iterInt f k t| ≤ 2^(k*(k-1)+1)*τ^k :=
    (p.2 ⟨t,h,rfl⟩).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  have h1 : (k-1)^2 ≤ k*(k-1) := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (k-1)*(k-2) ≤ k*(k-1) := Nat.mul_le_mul (by omega) (by omega)
  unfold f
  fin_cases a
  · exact ⟨(xx k τ ht).1.cond,aux _ le_rfl ((xx k τ ht).2 hk)⟩
  · exact ⟨(yy k τ ht).1.cond,aux ((k-1)^2) (by omega) ((yy k τ ht).2 hk)⟩
  · have z := zz k τ ht
    unfold Zdata at z
    rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at z
    have p := z.2 k hk (by omega)
    unfold massZ at p
    rw [show k-1-1=k-2 by omega,show k-1+1=k by omega] at p
    exact ⟨fun i l u => z.1.cond i l (by omega),aux ((k-1)*(k-2)/2) (by omega) p⟩
end CD
namespace XY
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma left {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (one_mul _).le)
variable {n : ℕ}
noncomputable def tensor (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun i j => ∏ k, f k (i k) (j k)
lemma tmul (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor f * tensor g = tensor (fun k => f k * g k) := by
  ext i j
  simp only [tensor,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k z => f k (i k) z * g k z (j k))).symm
lemma tone : tensor (fun _ : Fin n => 1) = 1 := by
  ext i j
  simp [tensor,Matrix.one_apply,Finset.prod_ite_zero,funext_iff,Qubits]
lemma ph (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
lemma psq (a : Fin 4) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
lemma strH (f : Fin n → Fin 4) : (pauliString f)ᴴ = pauliString f := by
  ext i j
  simp only [pauliString,of_apply,conjTranspose_apply,star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun m => m (i k) (j k)) (ph (f k))
lemma strSq (f : Fin n → Fin 4) : pauliString f * pauliString f = 1 := by
  change tensor (fun k => pauli (f k)) * tensor (fun k => pauli (f k)) = _
  rw [tmul]; simp only [psq,tone]

noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

noncomputable def act (g x : A) := g*x*gᴴ
lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

variable {b : Type} [Fintype b] [DecidableEq b]
lemma liftSq (f : Fin n → Fin 4) (b : Type) [Fintype b] [DecidableEq b] :
    liftSys b (pauliString f) * liftSys b (pauliString f) = 1 := by
  unfold liftSys
  rw [← mul_kronecker_mul,strSq,one_mul,one_kronecker_one]
lemma liftH (f : Fin n → Fin 4) (b : Type) [DecidableEq b] :
    (liftSys b (pauliString f))ᴴ = liftSys b (pauliString f) := by
  unfold liftSys
  rw [conjTranspose_kronecker,strH,conjTranspose_one]

lemma term (B : Fin n → Fin 3 → Matrix b b ℂ) (j : Fin n) (a : Fin 3) :
    ‖localPauli n j a.succ ⊗ₖ B j a‖ ≤ ‖B j a‖ := by
  let f : Fin n → Fin 4 := Pi.single j a.succ
  have h : ‖liftSys b (pauliString f)‖ ≤ 1 := usmall (by rw [liftH,liftSq])
  have v := (left h ((1 : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ B j a)).trans (bn _ _)
  unfold liftSys at v
  rw [← mul_kronecker_mul,mul_one,one_mul] at v
  exact v

open CD
lemma axis2 (a : Fin 3) (r : Fin 4) :
    pauli r * pauli a.succ * pauli r = axis a r • pauli a.succ := by
  ext i j
  fin_cases a <;> fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [axis,signX,signY,signZ,pauli]

lemma globalAct (j : Fin n) (a : Fin 3) (r : Fin 4) :
    act (globalPauli n r) (localPauli n j a.succ) = axis a r • localPauli n j a.succ := by
  ext i l
  unfold act globalPauli localPauli
  rw [strH]
  let g := fun k => pauli ((Pi.single j a.succ : Fin n → Fin 4) k)
  change (tensor (fun _ : Fin n => pauli r) * tensor g * tensor (fun _ : Fin n => pauli r)) i l =
    (axis a r • tensor g) i l
  rw [tmul,tmul,Matrix.smul_apply]
  simp only [tensor,of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k => g k (i k) (l k)) (Finset.mem_univ j),
      show g j = pauli a.succ by simp [g],axis2,Matrix.smul_apply,smul_mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  have e : g k = 1 := by simp [g,Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1,pauli]
  rw [e,mul_one,psq]

noncomputable def frameN (n k i : ℕ) :=
  (List.ofFn fun j : Fin k => globalPauli n (digit4 i j.val)).reverse.prod
noncomputable def weight (a : Fin 3) (k i : ℕ) := ∏ j : Fin k, axis a (digit4 i j.val)
lemma nextFrame (n k i : ℕ) :
    frameN n (k+1) i = globalPauli n (digit4 i k) * frameN n k i := by
  unfold frameN
  rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.prod_append]
  simp

lemma action (j : Fin n) (a : Fin 3) (k i : ℕ) :
    act (frameN n k i) (localPauli n j a.succ) = weight a k i • localPauli n j a.succ := by
  induction k with
  | zero => simp [act,frameN,weight]
  | succ k ih =>
    rw [nextFrame]
    have mulAct (u v x : Matrix (Qubits n) (Qubits n) ℂ) :
        act (u*v) x = act u (act v x) := by simp [act,conjTranspose_mul,mul_assoc]
    rw [mulAct,ih]
    unfold act
    rw [mul_smul_comm,smul_mul_assoc,show globalPauli n (digit4 i k) * localPauli n j a.succ *
      (globalPauli n (digit4 i k))ᴴ = _ from globalAct j a (digit4 i k),smul_smul]
    unfold weight
    rw [Fin.prod_univ_castSucc]
    rfl

lemma props (P : Matrix (Qubits n × b) (Qubits n × b) ℂ)
    (hc : ∀ r, Commute P (liftSys b (globalPauli n r))) (k i : ℕ) :
    let g := liftSys b (frameN n k i)
    g*gᴴ = 1 ∧ gᴴ*g = 1 ∧ Commute P g := by
  induction k with
  | zero => simp [frameN,liftSys]
  | succ k ih =>
    rw [nextFrame]
    let r := digit4 i k
    let u := liftSys b (globalPauli n r)
    let v := liftSys b (frameN n k i)
    have hu : uᴴ = u := liftH _ _
    have hh : u*u = 1 := liftSq _ _
    have e : liftSys b (globalPauli n r * frameN n k i) = u*v := by
      unfold u v liftSys
      rw [← mul_kronecker_mul,one_mul]
    obtain ⟨h1,h2,h3⟩ := ih
    change v*vᴴ = 1 at h1
    change vᴴ*v = 1 at h2
    change let g := liftSys b (globalPauli n r * frameN n k i)
           g*gᴴ = 1 ∧ gᴴ*g = 1 ∧ Commute P g
    rw [e]
    refine ⟨?_,?_,(hc r).mul_right h3⟩
    · simp only [conjTranspose_mul,hu,mul_assoc,← mul_assoc v vᴴ,h1,one_mul,hh]
    · simp only [conjTranspose_mul,hu,mul_assoc,← mul_assoc u u,hh,one_mul,h2]

noncomputable def mix (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ) :=
  ∑ j, ∑ a : Fin 3, c a • (localPauli n j a.succ ⊗ₖ B j a)

lemma mixAct (B : Fin n → Fin 3 → Matrix b b ℂ) (k i : ℕ) :
    act (liftSys b (frameN n k i)) (localCoupling B) = mix B (fun a => weight a k i) := by
  simp only [act,mix,localCoupling,Finset.mul_sum,Finset.sum_mul,liftSys,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,mul_one]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  rw [show frameN n k i * localPauli n j a.succ * (frameN n k i)ᴴ = _ from action j a k i,
    smul_kronecker]

omit [Fintype b] [DecidableEq b] in
lemma mixH (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j a, (B j a).IsHermitian)
    (c : Fin 3 → ℝ) : IsSelfAdjoint (mix B c) := by
  change (mix B c)ᴴ = _
  simp only [mix,conjTranspose_sum,conjTranspose_smul,star_trivial,localPauli,
    conjTranspose_kronecker,strH,fun j a => (hB j a).eq]

lemma mixN (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ)
    (M : ℝ) (h : ∀ a, |c a| ≤ M) : ‖mix B c‖ ≤ couplingStrength B * M := by
  unfold mix couplingStrength
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul (term B j a) (h a) (abs_nonneg _) (norm_nonneg _)

lemma sumReg {α : Type} [Fintype α] (f : α → ℝ → A) (x y : ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume x y) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume x y := by
  simpa only [← Finset.sum_apply] using
    (IntervalIntegrable.sum Finset.univ (f := f) (fun i _ => h i))

lemma mixReg (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ → ℝ)
    (h : ∀ a, Reg (c a)) (x y : ℝ) :
    IntervalIntegrable (fun t => mix B (fun a => c a t)) volume x y := by
  unfold mix
  apply sumReg
  intro j
  apply sumReg
  intro a
  exact (h a x y).smul_continuousOn continuousOn_const

lemma mixI (B : Fin n → Fin 3 → Matrix b b ℂ) (c : Fin 3 → ℝ → ℝ)
    (h : ∀ a, Reg (c a)) (i : ℕ) (t : ℝ) :
    iterInt (fun s => mix B (fun a => c a s)) i t =
      mix B (fun a => iterInt (c a) i t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    simp only [iterInt,ih]
    unfold mix
    have hi (j : Fin n) (a : Fin 3) : IntervalIntegrable
        (fun x => iterInt (c a) i x • (localPauli n j a.succ ⊗ₖ B j a)) volume 0 t :=
      (regI (h a) i 0 t).smul_continuousOn continuousOn_const
    rw [intervalIntegral.integral_finsetSum (fun j _ => sumReg _ _ _ (hi j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_finsetSum (fun a _ => hi j a)]
    simp only [intervalIntegral.integral_smul_const]

lemma conjugate {p x g : A} (h : g*gᴴ=1) (h' : gᴴ*g=1) (hc : Commute p g) (t : ℝ) :
    g * freeEvol (p+x) t * gᴴ = freeEvol (p+act g x) t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u : Aˣ := ⟨g,gᴴ,h,h'⟩
  have e := NormedSpace.exp_units_conj u ((-(Complex.I * (t : ℂ))) • (p+x))
  change NormedSpace.exp (g * _ * gᴴ) = g * _ * gᴴ at e
  unfold freeEvol
  rw [← e,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,← hc.eq,mul_assoc p,h,mul_one]
  rfl
end XY
open XY
theorem solution {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (B : Fin n → Fin 3 → Matrix b b ℂ) (hB : ∀ j α, (B j α).IsHermitian)
    (H0 : Matrix (Qubits n × b) (Qubits n × b) ℂ) (hH0 : H0.IsHermitian)
    (hcomm : ∀ α : Fin 4, Commute H0 (liftSys b (globalPauli n α)))
    (K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 ≤ τ) :
    let J := couplingStrength B
    let β := ‖H0‖
    let T : ℝ := 4 ^ K * τ
    let D := ddPropagator H0 (localCoupling B) (cddFrame n K) (fun _ => τ)
    ‖D - freeEvol H0 T‖ ≤
      T * (2 * β) ^ K * J * 2 ^ (K * (K - 1) + 1) * τ ^ K +
        (2 * J * T + J * T ^ 2 * (2 * β + J)) * J * τ := by
  intro J β T D
  let c := fun a => cddSign (axis a) K τ
  let V := fun t => mix B (fun a => c a t)
  let F := fun i => H0 + mix B (fun a => weight a K i)
  have hs (i : ℕ) : IsSelfAdjoint (F i) := hH0.isSelfAdjoint.add (mixH B hB _)
  have cells (i : ℕ) (t : ℝ) (m : t ∈ Ioo ((i:ℝ)*τ) (((i:ℝ)+1)*τ)) :
      H0 + V t = F i := by
    have hp : 0 < τ := by linarith [m.1,m.2]
    have e : ⌊t / τ⌋₊ = i := (Nat.floor_eq_iff
      (div_nonneg (le_trans (by positivity) m.1.le) hτ)).mpr
        ⟨(le_div_iff₀ hp).mpr m.1.le,(div_lt_iff₀ hp).mpr m.2⟩
    simp only [V,c,cddSign,e,F,weight]
  obtain ⟨U,ul,u0,ud,ue⟩ := Pulse.path H0 V τ hτ F hs cells (4^K)
  rw [show ((↑(4^K : ℕ)):ℝ)*τ = T by simp [T]] at ul ud ue
  have eD : U T = D := by
    rw [ue]
    unfold D ddPropagator
    congr 2
    apply congrArg List.ofFn
    funext i
    obtain ⟨l,r,h⟩ := props H0 hcomm K i.val
    change freeEvol (F i.val) τ = liftSys b (frameN n K i.val) *
      freeEvol (H0+localCoupling B) τ * (liftSys b (frameN n K i.val))ᴴ
    rw [conjugate l r h,mixAct]
  have reg (a) : Reg (c a) := rs _ _ _
  have cond : IntegralCondition V T K := by
    intro i hi hk
    unfold V
    rw [mixI B c reg]
    have z : ∀ a, iterInt (c a) i T = 0 := fun a => (bounds a K τ hτ hK).1 i hi hk
    simp [mix,z]
  have nv (t : ℝ) : ‖V t‖ ≤ J := by
    simpa only [mul_one] using mixN B (fun a => c a t) 1 (fun a => (unitProd a K τ t).le)
  have n1 (t : ℝ) (m : t ∈ Icc 0 T) : ‖ria V t‖ ≤ J * (2*τ) := by
    change ‖iterInt (fun s => mix B (fun a => c a s)) 1 t‖ ≤ _
    rw [mixI B c reg]
    apply mixN
    intro a
    obtain ⟨u,hu,pu⟩ := firstPeak a K τ hτ hK
    exact (pu.2 ⟨t,m,rfl⟩).trans hu
  have nk (t : ℝ) (m : t ∈ Icc 0 T) :
      ‖iterInt V K t‖ ≤ J * (2^(K*(K-1)+1)*τ^K) := by
    unfold V
    rw [mixI B c reg]
    exact mixN B _ _ (fun a => (bounds a K τ hτ hK).2 t m)
  have nj := (norm_nonneg _).trans (nv 0)
  have ns (t : ℝ) (m : t ∈ Icc 0 T) : ‖V t * ria V t‖ ≤ J * (J * (2*τ)) :=
    (norm_mul_le _ _).trans (mul_le_mul (nv t) (n1 t m) (norm_nonneg _) nj)
  have result := matrixS2 H0 hH0.isSelfAdjoint V T (by unfold T; positivity)
    (mixReg B c reg 0 T) (fun _ _ => mixH B hB _) K hK cond J _ _ _
    (fun t _ => nv t) nk ns n1 U ul u0 ud
  rw [eD] at result
  apply result.trans
  unfold β
  exact le_of_eq (by ring)
