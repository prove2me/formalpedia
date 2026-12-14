-- Prove2me | solution 1 for HasseHSG.Generator.theorem_5_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:09:25.636601+00:00
-- url     : https://prove2.me/submissions/483c93cc-a41e-42a8-b854-06180a03d567

import Mathlib
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference

open HasseHSG.Generator

namespace P2M_9ba2a679

open MvPolynomial

section General

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

lemma coeff_prod_translate (c : σ → R) (k : σ → ℕ) (b : σ →₀ ℕ) :
    coeff b (∏ j, (X j + C (c j)) ^ (k j)) = ∏ j, ((k j).choose (b j) : R) * c j ^ (k j - b j) := by
  classical
  have h1 : ∀ j, (X j + C (c j) : MvPolynomial σ R) ^ (k j) =
      ∑ e ∈ Finset.range (k j + 1), monomial (Finsupp.single j e) (((k j).choose e : R) * c j ^ (k j - e)) := by
    intro j
    rw [add_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [X_pow_eq_monomial, ← C_pow, ← map_natCast (C : R →+* MvPolynomial σ R), mul_assoc, ← C_mul,
      mul_comm, C_mul_monomial, mul_one, mul_comm]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod]
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  have hiff : ∀ x : σ → ℕ, (∑ i, Finsupp.single i (x i) = b) ↔ (x = ⇑b) := by
    intro x
    constructor
    · intro h
      funext i
      have := congrArg (fun g : σ →₀ ℕ => g i) h
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply] using this
    · intro h
      subst h
      ext i
      simp
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · rw [Fintype.mem_piFinset] at hb
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    rw [Finset.mem_range, not_lt] at hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma coeff_eval₂_translate {S : Type*} [CommSemiring S] (φ : S →+* R) (c : σ → R)
    (f : MvPolynomial σ S) (b : σ →₀ ℕ) :
    coeff b (eval₂ (C.comp φ) (fun j => X j + C (c j)) f) =
      ∑ m ∈ f.support, φ (f.coeff m) * ∏ j, ((m j).choose (b j) : R) * c j ^ (m j - b j) := by
  rw [eval₂_eq', coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RingHom.comp_apply, coeff_C_mul, coeff_prod_translate]

end General

section Specific

variable {F : Type*} [Field F]

lemma eval₂_ne_zero (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p ≠ 0 := by
  have h1 : Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p =
      algebraMap (Polynomial K) (RatFunc K) (p.comp (Polynomial.C q * Polynomial.X)) := by
    rw [Polynomial.comp, Polynomial.hom_eval₂]
    simp
  rw [h1]
  intro h
  have h2 : p.comp (Polynomial.C q * Polynomial.X) = 0 :=
    RatFunc.algebraMap_injective K (h.trans (map_zero _).symm)
  rw [Polynomial.comp_eq_zero_iff] at h2
  rcases h2 with h2 | ⟨_, h3⟩
  · exact hp h2
  · have := congrArg (fun r => Polynomial.coeff r 1) h3
    simp at this
    exact hq this

/-- The substitution `t ↦ q t` on `F(q)(t)` as a ring homomorphism. -/
noncomputable def Sring (F : Type*) [Field F] : Fqt F →+* Fqt F :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom (algebraMap (Fq F) (Fqt F)) (cK (qVar F) * tVar F)) (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact eval₂_ne_zero (Fq F) (qVar F) RatFunc.X_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sigmaT_eq (g : Fqt F) : sigmaT g = Sring F g := by
  rw [Sring, RatFunc.liftRingHom_apply]
  rfl

noncomputable def sigmaHom {n : ℕ} (a : Fin n → F) : BRing F n →+* BRing F n :=
  eval₂Hom (C.comp (Sring F)) (fun i => X i + C (cShift a i))

lemma sigmaB_eq {n : ℕ} (a : Fin n → F) (g : BRing F n) : sigmaB a g = sigmaHom a g := by
  rw [sigmaB, sigmaHom, coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [sigmaT_eq]


lemma Sring_algebraMap_poly (P : Polynomial (Fq F)) :
    Sring F (algebraMap (Polynomial (Fq F)) (Fqt F) P) =
      algebraMap (Polynomial (Fq F)) (Fqt F) (P.comp (Polynomial.C (qVar F) * Polynomial.X)) := by
  rw [Sring, RatFunc.liftRingHom_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.comp,
    Polynomial.hom_eval₂]
  simp
  rfl

lemma Sring_C (r : Fq F) : Sring F (algebraMap (Fq F) (Fqt F) r) = algebraMap (Fq F) (Fqt F) r := by
  have h : algebraMap (Fq F) (Fqt F) r = algebraMap (Polynomial (Fq F)) (Fqt F) (Polynomial.C r) := rfl
  rw [h, Sring_algebraMap_poly]
  simp

lemma qpow_inj {a b : ℕ} (h : (qVar F) ^ a = (qVar F) ^ b) : a = b := by
  have h' : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ a) =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ b) := by
    simpa [map_pow, RatFunc.algebraMap_X] using h
  have := RatFunc.algebraMap_injective F h'
  simpa using congrArg Polynomial.natDegree this

lemma comp_ntd {r : Fq F} (hr : r ≠ 0) {P : Polynomial (Fq F)} (hP : P ≠ 0) :
    (P.comp (Polynomial.C r * Polynomial.X)).natTrailingDegree = P.natTrailingDegree ∧
    (P.comp (Polynomial.C r * Polynomial.X)).trailingCoeff =
      P.trailingCoeff * r ^ P.natTrailingDegree := by
  have hP' : P.comp (Polynomial.C r * Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hr)]
    exact hP
  have h1 : (P.comp (Polynomial.C r * Polynomial.X)).natTrailingDegree = P.natTrailingDegree := by
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      rw [Polynomial.comp_C_mul_X_coeff]
      exact mul_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP) (pow_ne_zero _ hr)
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      have := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP'
      rw [Polynomial.trailingCoeff, Polynomial.comp_C_mul_X_coeff] at this
      exact left_ne_zero_of_mul this
  refine ⟨h1, ?_⟩
  rw [Polynomial.trailingCoeff, h1, Polynomial.comp_C_mul_X_coeff]
  rfl

lemma ntd_eq_of_fixed {P Q : Polynomial (Fq F)} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Sring F (algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q) =
      algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q) :
    P.natTrailingDegree = Q.natTrailingDegree := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  rw [map_div₀, Sring_algebraMap_poly, Sring_algebraMap_poly] at h
  have hQ' : Q.comp (Polynomial.C (qVar F) * Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hq)]
    exact hQ
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ') (RatFunc.algebraMap_ne_zero hQ),
    ← map_mul, ← map_mul] at h
  have h2 := congrArg Polynomial.trailingCoeff (RatFunc.algebraMap_injective _ h)
  rw [Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul, (comp_ntd hq hP).2,
    (comp_ntd hq hQ).2] at h2
  have hPt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
  have hQt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  apply qpow_inj (F := F)
  have h3 : (P.trailingCoeff * Q.trailingCoeff) * (qVar F) ^ P.natTrailingDegree =
      (P.trailingCoeff * Q.trailingCoeff) * (qVar F) ^ Q.natTrailingDegree := by
    linear_combination h2
  exact mul_left_cancel₀ (mul_ne_zero hPt hQt) h3

lemma fixed_of_Sring {g : Fqt F} (hg : Sring F g = g) :
    ∃ c : Fq F, algebraMap (Fq F) (Fqt F) c = g := by
  classical
  set P := g.num with hPdef
  set Q := g.denom with hQdef
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero g
  have hg' : g = algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q := (RatFunc.num_div_denom g).symm
  by_cases hP : P = 0
  · refine ⟨0, ?_⟩
    rw [hg', hP, map_zero, map_zero, zero_div]
  have h1 := ntd_eq_of_fixed hP hQ (by rw [← hg']; exact hg)
  set c : Fq F := P.trailingCoeff / Q.trailingCoeff with hc
  refine ⟨c, ?_⟩
  have hQt := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  by_contra hne
  have hP' : P - Polynomial.C c * Q ≠ 0 := by
    intro h0
    apply hne
    rw [hg', sub_eq_zero.mp h0, map_mul, mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero hQ),
      mul_one]
    rfl
  have hrep : algebraMap _ (Fqt F) (P - Polynomial.C c * Q) / algebraMap _ (Fqt F) Q =
      g - algebraMap (Fq F) (Fqt F) c := by
    rw [map_sub, map_mul, sub_div, mul_div_assoc, div_self (RatFunc.algebraMap_ne_zero hQ), mul_one,
      ← hg']
    rfl
  have h2 := ntd_eq_of_fixed hP' hQ (by rw [hrep, map_sub, hg, Sring_C])
  have h3 : Q.natTrailingDegree + 1 ≤ (P - Polynomial.C c * Q).natTrailingDegree := by
    apply Polynomial.le_natTrailingDegree hP'
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (h1 ▸ hm), mul_zero, sub_zero]
    · rw [hm]
      have e1 : P.coeff Q.natTrailingDegree = P.trailingCoeff := by
        rw [Polynomial.trailingCoeff, h1]
      have e2 : Q.coeff Q.natTrailingDegree = Q.trailingCoeff := rfl
      rw [e1, e2, hc, div_mul_cancel₀ _ hQt, sub_self]
  omega


lemma coeff_sigmaHom {n : ℕ} (a : Fin n → F) (f : BRing F n) (b : Fin n →₀ ℕ) :
    (sigmaHom a f).coeff b = ∑ m ∈ f.support, Sring F (f.coeff m) *
      ∏ j, ((m j).choose (b j) : Fqt F) * cShift a j ^ (m j - b j) := by
  rw [sigmaHom, coe_eval₂Hom, coeff_eval₂_translate]

lemma sum_le_totalDegree {n : ℕ} {f : BRing F n} {m : Fin n →₀ ℕ} (hm : m ∈ f.support) :
    ∑ j, m j ≤ f.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

lemma eq_of_le_of_sum_le {n : ℕ} {m b : Fin n →₀ ℕ} (hle : b ≤ m) (hs : ∑ j, m j ≤ ∑ j, b j) :
    m = b := by
  by_contra hne
  have hlt : ∑ j, b j < ∑ j, m j := by
    apply Finset.sum_lt_sum (fun j _ => hle j)
    by_contra hcon
    push Not at hcon
    apply hne
    ext j
    exact le_antisymm (hcon j (Finset.mem_univ _)) (hle j)
  omega

lemma coeff_sigmaHom_top {n : ℕ} (a : Fin n → F) (f : BRing F n) (b : Fin n →₀ ℕ)
    (hb : f.totalDegree ≤ ∑ j, b j) : (sigmaHom a f).coeff b = Sring F (f.coeff b) := by
  classical
  rw [coeff_sigmaHom, Finset.sum_eq_single b]
  · simp
  · intro m hm hmb
    by_cases hle : b ≤ m
    · exact absurd (eq_of_le_of_sum_le hle ((sum_le_totalDegree hm).trans hb)) hmb
    · rw [Finsupp.le_def] at hle
      push Not at hle
      obtain ⟨j, hj⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]
  · intro hb'
    rw [notMem_support_iff.mp hb', map_zero, zero_mul]

lemma sigmaHom_C {n : ℕ} (a : Fin n → F) (x : Fqt F) :
    sigmaHom a (C x : BRing F n) = C (Sring F x) := by
  simp [sigmaHom]

end Specific

section Ocal

variable {F : Type*} [Field F]

/-- Elements of `F(q)(t)` without a pole at `s`. -/
def Ocal (s : Fq F) : Subring (Fqt F) where
  carrier := {g | ∃ P Q : Polynomial (Fq F), Q.eval s ≠ 0 ∧
    g = algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q}
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, by simpa using mul_ne_zero h₁ h₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, h₁, rfl⟩ ⟨P₂, Q₂, h₂, rfl⟩
    have hQ₁ : Q₁ ≠ 0 := by rintro rfl; simp at h₁
    have hQ₂ : Q₂ ≠ 0 := by rintro rfl; simp at h₂
    refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, by simpa using mul_ne_zero h₁ h₂, ?_⟩
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hQ₁) (RatFunc.algebraMap_ne_zero hQ₂)]
    simp only [map_add, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, h, rfl⟩
    exact ⟨-P, Q, h, by rw [map_neg]; ring⟩

lemma mem_Ocal_div {s : Fq F} (P Q : Polynomial (Fq F)) (hQ : Q.eval s ≠ 0) :
    algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q ∈ Ocal s := ⟨P, Q, hQ, rfl⟩

lemma mem_Ocal_poly {s : Fq F} (P : Polynomial (Fq F)) : algebraMap _ (Fqt F) P ∈ Ocal s :=
  ⟨P, 1, by simp, by simp⟩

lemma mem_Ocal_const {s : Fq F} (r : Fq F) : algebraMap (Fq F) (Fqt F) r ∈ Ocal s :=
  mem_Ocal_poly (Polynomial.C r)

lemma inv_not_mem_Ocal (s : Fq F) :
    (algebraMap _ (Fqt F) (Polynomial.X - Polynomial.C s))⁻¹ ∉ Ocal s := by
  rintro ⟨P, Q, hQ, h⟩
  have hX : algebraMap _ (Fqt F) (Polynomial.X - Polynomial.C s) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero s)
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  rw [inv_eq_one_div, div_eq_div_iff hX (RatFunc.algebraMap_ne_zero hQ0), one_mul, ← map_mul] at h
  have := congrArg (Polynomial.eval s) (RatFunc.algebraMap_injective _ h)
  simp at this
  exact hQ this

lemma eval_denom_ne_zero {s : Fq F} {P Q P' Q' : Polynomial (Fq F)} (hQ : Q.eval s ≠ 0)
    (hQ' : Q' ≠ 0) (hcop : ¬ (P'.eval s = 0 ∧ Q'.eval s = 0))
    (h : algebraMap _ (Fqt F) P / algebraMap _ (Fqt F) Q =
      algebraMap _ (Fqt F) P' / algebraMap _ (Fqt F) Q') :
    Q'.eval s ≠ 0 := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ0) (RatFunc.algebraMap_ne_zero hQ'),
    ← map_mul, ← map_mul] at h
  have := congrArg (Polynomial.eval s) (RatFunc.algebraMap_injective _ h)
  simp only [Polynomial.eval_mul] at this
  intro h0
  rw [h0, mul_zero] at this
  exact hcop ⟨(mul_eq_zero.mp this.symm).resolve_right hQ, h0⟩

lemma num_denom_not_both (g : Fqt F) (s : Fq F) : ¬ (g.num.eval s = 0 ∧ g.denom.eval s = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom g
  have := congrArg (Polynomial.eval s) huv
  simp [h1, h2] at this

lemma mem_Ocal_of_denom {s : Fq F} {g : Fqt F} (h : g.denom.eval s ≠ 0) : g ∈ Ocal s :=
  ⟨g.num, g.denom, h, (RatFunc.num_div_denom g).symm⟩

lemma Sring_mem_Ocal_iff (g : Fqt F) (s : Fq F) :
    Sring F g ∈ Ocal s ↔ g ∈ Ocal (qVar F * s) := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  constructor
  · rintro ⟨P, Q, hQ, h⟩
    apply mem_Ocal_of_denom
    have e : Sring F g =
        algebraMap _ (Fqt F) (g.num.comp (Polynomial.C (qVar F) * Polynomial.X)) /
        algebraMap _ (Fqt F) (g.denom.comp (Polynomial.C (qVar F) * Polynomial.X)) := by
      conv_lhs => rw [← RatFunc.num_div_denom g]
      rw [map_div₀, Sring_algebraMap_poly, Sring_algebraMap_poly]
    have hd : g.denom.comp (Polynomial.C (qVar F) * Polynomial.X) ≠ 0 := by
      rw [Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hq)]
      exact RatFunc.denom_ne_zero g
    have := eval_denom_ne_zero hQ hd
      (by simpa [Polynomial.eval_comp] using num_denom_not_both g (qVar F * s)) (h.symm.trans e)
    simpa [Polynomial.eval_comp] using this
  · rintro ⟨P, Q, hQ, rfl⟩
    rw [map_div₀, Sring_algebraMap_poly, Sring_algebraMap_poly]
    apply mem_Ocal_div
    simpa [Polynomial.eval_comp] using hQ

lemma cShift_rep {n : ℕ} (a : Fin n → F) (j : Fin n) :
    cShift a j = algebraMap _ (Fqt F) (Polynomial.C ((qVar F - 1) * cF (a j)) * Polynomial.X) /
      algebraMap _ (Fqt F) (1 - Polynomial.C (cF (a j)) * Polynomial.X) := by
  simp only [cShift, map_sub, map_mul, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  simp only [cK, RatFunc.algebraMap_eq_C]
  ring

lemma cShift_mem {n : ℕ} (a : Fin n → F) (j : Fin n) {s : Fq F} (h : 1 - cF (a j) * s ≠ 0) :
    cShift a j ∈ Ocal s := by
  rw [cShift_rep]
  apply mem_Ocal_div
  simpa using h

end Ocal

section Chain

variable {F : Type*} [Field F]

/-- All coefficients have no pole at `s`. -/
def Integ {n : ℕ} (s : Fq F) (f : BRing F n) : Prop := ∀ b, f.coeff b ∈ Ocal s

lemma integ_translate {n : ℕ} (φ : Fqt F →+* Fqt F) (c : Fin n → Fqt F) {s : Fq F}
    {f : BRing F n} (hf : ∀ m, φ (f.coeff m) ∈ Ocal s) (hc : ∀ j, c j ∈ Ocal s) :
    Integ s (eval₂ (C.comp φ) (fun j => X j + C (c j)) f) := by
  intro b
  rw [coeff_eval₂_translate]
  exact Subring.sum_mem _ fun m _ => Subring.mul_mem _ (hf m)
    (Subring.prod_mem _ fun j _ => Subring.mul_mem _ (natCast_mem _ _)
      (Subring.pow_mem _ (hc j) _))

noncomputable def tauInv {n : ℕ} (a : Fin n → F) : BRing F n →+* BRing F n :=
  eval₂Hom (C.comp (RingHom.id (Fqt F))) (fun j => X j + C (-cShift a j))

lemma tauInv_sigmaHom {n : ℕ} (a : Fin n → F) (f : BRing F n) :
    tauInv a (sigmaHom a f) = map (Sring F) f := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [tauInv, sigmaHom]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [tauInv, sigmaHom]

lemma integ_back {n : ℕ} (a : Fin n → F) {h : BRing F n} (hh : sigmaHom a h = h) {s : Fq F}
    (hc : ∀ j, cShift a j ∈ Ocal s) (H : Integ (qVar F * s) h) : Integ s h := by
  rw [← hh, sigmaHom, coe_eval₂Hom]
  exact integ_translate _ _ (fun m => (Sring_mem_Ocal_iff _ _).mpr (H m)) hc

lemma integ_fwd {n : ℕ} (a : Fin n → F) {h : BRing F n} (hh : sigmaHom a h = h) {s : Fq F}
    (hc : ∀ j, cShift a j ∈ Ocal s) (H : Integ s h) : Integ (qVar F * s) h := by
  have h1 : Integ s (tauInv a h) := by
    rw [tauInv, coe_eval₂Hom]
    exact integ_translate _ _ (fun m => H m) (fun j => Subring.neg_mem _ (hc j))
  have h2 : tauInv a h = map (Sring F) h := by
    calc tauInv a h = tauInv a (sigmaHom a h) := by rw [hh]
      _ = map (Sring F) h := tauInv_sigmaHom a h
  rw [h2] at h1
  intro b
  rw [← Sring_mem_Ocal_iff]
  have := h1 b
  rwa [coeff_map] at this

lemma chain_back {n : ℕ} (a : Fin n → F) {h : BRing F n} (hh : sigmaHom a h = h) (s0 : Fq F)
    (hc : ∀ l : ℕ, ∀ j, cShift a j ∈ Ocal ((qVar F) ^ (l + 1) * s0)) :
    ∀ k : ℕ, Integ ((qVar F) ^ (k + 1) * s0) h → Integ (qVar F * s0) h := by
  intro k
  induction k with
  | zero => intro H; simpa using H
  | succ k ih =>
    intro H
    apply ih
    apply integ_back a hh (hc k)
    have e : qVar F * ((qVar F) ^ (k + 1) * s0) = (qVar F) ^ (k + 1 + 1) * s0 := by ring
    rw [e]
    exact H

lemma chain_fwd {n : ℕ} (a : Fin n → F) {h : BRing F n} (hh : sigmaHom a h = h) (s0 : Fq F)
    (hc : ∀ l : ℕ, ∀ j, cShift a j ∈ Ocal ((qVar F)⁻¹ ^ (l + 1) * s0)) :
    ∀ k : ℕ, Integ ((qVar F)⁻¹ ^ k * s0) h → Integ s0 h := by
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  intro k
  induction k with
  | zero => intro H; simpa using H
  | succ k ih =>
    intro H
    apply ih
    have := integ_fwd a hh (hc k) H
    have e : qVar F * ((qVar F)⁻¹ ^ (k + 1) * s0) = (qVar F)⁻¹ ^ k * s0 := by
      rw [pow_succ]
      field_simp
    rwa [e] at this

lemma integ_cofinite {n : ℕ} (f : BRing F n) : ∃ T : Finset (Fq F), ∀ s ∉ T, Integ s f := by
  classical
  refine ⟨f.support.biUnion (fun m => (f.coeff m).denom.roots.toFinset), fun s hs b => ?_⟩
  by_cases hb : b ∈ f.support
  · apply mem_Ocal_of_denom
    intro h0
    apply hs
    rw [Finset.mem_biUnion]
    refine ⟨b, hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.denom_ne_zero _)]
    exact h0
  · rw [notMem_support_iff.mp hb]
    exact Subring.zero_mem _

lemma qpow_ne_const {k : ℕ} (hk : 1 ≤ k) (c : F) : (qVar F) ^ k ≠ algebraMap F (Fq F) c := by
  intro h
  have h' : algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ k) =
      algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c) := by
    simpa [map_pow, RatFunc.algebraMap_X] using h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective F h')
  simp at this
  omega

lemma orbit_good {n : ℕ} (a : Fin n → F) (ha0 : ∀ i, a i ≠ 0) (i j : Fin n) (k : ℕ)
    (hk : 1 ≤ k) :
    1 - cF (a j) * ((qVar F) ^ k * (cF (a i))⁻¹) ≠ 0 ∧
      1 - cF (a j) * ((qVar F)⁻¹ ^ k * (cF (a i))⁻¹) ≠ 0 := by
  have hai : cF (a i) ≠ 0 := by
    simpa [cF] using ha0 i
  have haj : cF (a j) ≠ 0 := by
    simpa [cF] using ha0 j
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  constructor
  · intro h
    apply qpow_ne_const hk (a i / a j)
    rw [map_div₀]
    change (qVar F) ^ k = cF (a i) / cF (a j)
    rw [eq_div_iff haj]
    field_simp at h
    linear_combination -h
  · intro h
    apply qpow_ne_const hk (a j / a i)
    rw [map_div₀]
    change (qVar F) ^ k = cF (a j) / cF (a i)
    rw [eq_div_iff hai]
    have hqk : (qVar F) ^ k ≠ 0 := pow_ne_zero _ hq
    have e : ((qVar F) ^ k * cF (a i)) * (1 - cF (a j) * ((qVar F)⁻¹ ^ k * (cF (a i))⁻¹)) =
        (qVar F) ^ k * cF (a i) - cF (a j) := by
      rw [inv_pow]
      field_simp
    rw [h, mul_zero] at e
    linear_combination -e

end Chain

section Main

variable {F : Type*} [Field F]

lemma cShift_eq_mul_inv {n : ℕ} (a : Fin n → F) (i : Fin n) (hai : a i ≠ 0) :
    cShift a i = algebraMap _ (Fqt F) (Polynomial.C (1 - qVar F) * Polynomial.X) *
      (algebraMap _ (Fqt F) (Polynomial.X - Polynomial.C (cF (a i))⁻¹))⁻¹ := by
  have hα : cF (a i) ≠ 0 := by simpa [cF] using hai
  have hQ : (1 - Polynomial.C (cF (a i)) * Polynomial.X : Polynomial (Fq F)) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  rw [cShift_rep, ← div_eq_mul_inv, div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ)
    (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)), ← map_mul, ← map_mul]
  congr 1
  have h1 : Polynomial.C (cF (a i)) * Polynomial.C (cF (a i))⁻¹ = (1 : Polynomial (Fq F)) := by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hα, Polynomial.C_1]
  simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_1]
  linear_combination (-(Polynomial.C (qVar F) - 1) * Polynomial.X) * h1

theorem totalDegree_eq_zero_of_inv {n : ℕ} (a : Fin n → F) (ha : Function.Injective a)
    (ha0 : ∀ i, a i ≠ 0) (h : BRing F n) (hh : sigmaHom a h = h) : h.totalDegree = 0 := by
  classical
  by_contra hd
  obtain ⟨m0, hm0, hdeg⟩ : ∃ m0 ∈ h.support, ∑ j, m0 j = h.totalDegree := by
    have hne : h.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hd
      simp [totalDegree, he]
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image h.support (fun m => ∑ j, m j) hne
    refine ⟨m0, hm0, le_antisymm (sum_le_totalDegree hm0) ?_⟩
    rw [totalDegree]
    apply Finset.sup_le
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hmax m hm
  obtain ⟨i, hi⟩ : ∃ i, m0 i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hd
    rw [← hdeg]
    simp [hcon]
  have htop : Sring F (h.coeff m0) = h.coeff m0 := by
    have := coeff_sigmaHom_top a h m0 hdeg.ge
    rw [hh] at this
    exact this.symm
  obtain ⟨r, hr⟩ := fixed_of_Sring htop
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    exact (mem_support_iff.mp hm0) hr.symm
  have hα : cF (a i) ≠ 0 := by simpa [cF] using ha0 i
  set s0 : Fq F := (cF (a i))⁻¹ with hs0
  have hs00 : s0 ≠ 0 := inv_ne_zero hα
  have hq : qVar F ≠ 0 := RatFunc.X_ne_zero
  -- integrality along the orbit
  obtain ⟨T, hT⟩ := integ_cofinite h
  have hI1 : Integ (qVar F * s0) h := by
    have hinj : Function.Injective (fun k : ℕ => (qVar F) ^ (k + 1) * s0) := by
      intro k l hkl
      have := qpow_inj (F := F) (mul_right_cancel₀ hs00 hkl)
      omega
    obtain ⟨x, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset T
    exact chain_back a hh s0
      (fun l j => cShift_mem a j (orbit_good a ha0 i j (l + 1) (by omega)).1) k (hT _ hk)
  have hI0 : Integ s0 h := by
    have hinj : Function.Injective (fun k : ℕ => (qVar F)⁻¹ ^ k * s0) := by
      intro k l hkl
      have h1 := mul_right_cancel₀ hs00 hkl
      simp only [inv_pow] at h1
      exact qpow_inj (F := F) (inv_injective h1)
    obtain ⟨x, ⟨k, rfl⟩, hk⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset T
    exact chain_fwd a hh s0
      (fun l j => cShift_mem a j (orbit_good a ha0 i j (l + 1) (by omega)).2) k (hT _ hk)
  -- level 0
  set π : Fqt F := algebraMap _ (Fqt F) (Polynomial.X - Polynomial.C s0) with hπ
  set γ : Fqt F := algebraMap _ (Fqt F) (Polynomial.C (1 - qVar F) * Polynomial.X) with hγ
  have hq1 : (1 : Fq F) - qVar F ≠ 0 := by
    intro h0
    apply qpow_ne_const (F := F) (k := 1) le_rfl 1
    rw [pow_one, map_one]
    exact (sub_eq_zero.mp h0).symm
  have hπ0 : π ≠ 0 := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero s0)
  have hγ0 : γ ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hq1) Polynomial.X_ne_zero
  have hci : cShift a i = γ * π⁻¹ := cShift_eq_mul_inv a i (ha0 i)
  have hπmem : π ∈ Ocal s0 := mem_Ocal_poly _
  have hγmem : γ ∈ Ocal s0 := mem_Ocal_poly _
  have hγinv : γ⁻¹ ∈ Ocal s0 := by
    have e : γ⁻¹ = algebraMap _ (Fqt F) 1 /
        algebraMap _ (Fqt F) (Polynomial.C (1 - qVar F) * Polynomial.X) := by
      rw [map_one, one_div]
    rw [e]
    apply mem_Ocal_div
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero hq1 hs00
  have hcj : ∀ j, j ≠ i → cShift a j ∈ Ocal s0 := by
    intro j hj
    apply cShift_mem
    intro h0
    apply hj
    apply ha
    rw [hs0, sub_eq_zero, ← div_eq_mul_inv, eq_comm, div_eq_one_iff_eq hα] at h0
    exact (algebraMap F (Fq F)).injective h0
  set D := m0 i with hD
  set b : Fin n →₀ ℕ := m0 - Finsupp.single i D with hb
  have hbi : b i = 0 := by
    simp [hb]
    omega
  have hbj : ∀ j, j ≠ i → b j = m0 j := by
    intro j hj
    simp [hb, Ne.symm hj]
  have hcoef : h.coeff b = ∑ m ∈ h.support, Sring F (h.coeff m) *
      ∏ j, ((m j).choose (b j) : Fqt F) * cShift a j ^ (m j - b j) := by
    conv_lhs => rw [← hh]
    exact coeff_sigmaHom a h b
  have hterm0 : Sring F (h.coeff m0) *
      ∏ j, ((m0 j).choose (b j) : Fqt F) * cShift a j ^ (m0 j - b j) =
      algebraMap _ _ r * cShift a i ^ D := by
    rw [htop, ← hr, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hbi,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Finset.prod_eq_one, mul_one]
    intro j hj
    rw [hbj j (Finset.ne_of_mem_erase hj), Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      mul_one]
  have hrest : π ^ (D - 1) * ∑ m ∈ h.support.erase m0, Sring F (h.coeff m) *
      ∏ j, ((m j).choose (b j) : Fqt F) * cShift a j ^ (m j - b j) ∈ Ocal s0 := by
    rw [Finset.mul_sum]
    apply Subring.sum_mem
    intro m hm
    obtain ⟨hmne, hmsupp⟩ := Finset.mem_erase.mp hm
    by_cases hle : b ≤ m
    · have hmi : m i < D := by
        by_contra hcon
        push Not at hcon
        apply hmne
        apply eq_of_le_of_sum_le
        · intro j
          by_cases hj : j = i
          · subst hj
            exact hcon
          · rw [← hbj j hj]
            exact hle j
        · rw [hdeg]
          exact sum_le_totalDegree hmsupp
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hbi, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, hci]
      have e : ∀ P : Fqt F, π ^ (D - 1) * (Sring F (h.coeff m) * ((γ * π⁻¹) ^ m i * P)) =
          Sring F (h.coeff m) * (γ ^ m i * π ^ (D - 1 - m i) * P) := by
        intro P
        have hsplit : π ^ (D - 1) = π ^ (D - 1 - m i) * π ^ m i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsplit, mul_pow, inv_pow]
        field_simp
      rw [e]
      refine Subring.mul_mem _ ((Sring_mem_Ocal_iff _ _).mpr (hI1 m))
        (Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hγmem _)
          (Subring.pow_mem _ hπmem _)) ?_)
      apply Subring.prod_mem
      intro j hj
      exact Subring.mul_mem _ (natCast_mem _ _)
        (Subring.pow_mem _ (hcj j (Finset.ne_of_mem_erase hj)) _)
    · rw [Finsupp.le_def] at hle
      push Not at hle
      obtain ⟨j, hj⟩ := hle
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]), mul_zero, mul_zero]
      exact Subring.zero_mem _
  have hmem1 : π ^ (D - 1) * h.coeff b ∈ Ocal s0 :=
    Subring.mul_mem _ (Subring.pow_mem _ hπmem _) (hI0 b)
  rw [hcoef, ← Finset.add_sum_erase _ _ hm0, mul_add, hterm0] at hmem1
  have hkey : algebraMap _ _ r * γ ^ D * π⁻¹ ∈ Ocal s0 := by
    have h2 := Subring.sub_mem _ hmem1 hrest
    rw [add_sub_cancel_right, hci] at h2
    have e : π ^ (D - 1) * (algebraMap (Fq F) (Fqt F) r * (γ * π⁻¹) ^ D) =
        algebraMap _ _ r * γ ^ D * π⁻¹ := by
      have hsplit : π ^ D = π ^ (D - 1) * π := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
      rw [mul_pow, inv_pow, hsplit]
      field_simp
    rwa [e] at h2
  have hr' : algebraMap (Fq F) (Fqt F) r ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap (Fq F) (Fqt F)).injective]
    exact hr0
  apply inv_not_mem_Ocal s0
  rw [← hπ]
  have e : π⁻¹ = (algebraMap _ _ r⁻¹ * (γ⁻¹) ^ D) * (algebraMap _ _ r * γ ^ D * π⁻¹) := by
    have hγD : γ ^ D ≠ 0 := pow_ne_zero _ hγ0
    rw [map_inv₀, inv_pow]
    field_simp
  rw [e]
  exact Subring.mul_mem _ (Subring.mul_mem _ (mem_Ocal_const _) (Subring.pow_mem _ hγinv _)) hkey

theorem lemma58_core {n : ℕ} (a : Fin n → F) (ha : Function.Injective a)
    (ha0 : ∀ i, a i ≠ 0) (h : BRing F n) (hh : sigmaHom a h = h) :
    ∃ c : Fq F, C (cK c) = h := by
  have hdeg := totalDegree_eq_zero_of_inv a ha ha0 h hh
  rw [totalDegree_eq_zero_iff_eq_C] at hdeg
  have hfix : Sring F (h.coeff 0) = h.coeff 0 := by
    have h1 := hh
    rw [hdeg, sigmaHom_C] at h1
    exact C_injective _ _ h1
  obtain ⟨c, hc⟩ := fixed_of_Sring hfix
  exact ⟨c, by rw [hdeg, ← hc]⟩

end Main

section Thm59

variable {F : Type*} [Field F]

lemma sigmaHom_injective {n : ℕ} (a : Fin n → F) : Function.Injective (sigmaHom a) := by
  intro f g hfg
  have h1 := congrArg (tauInv a) hfg
  rw [tauInv_sigmaHom, tauInv_sigmaHom] at h1
  exact MvPolynomial.map_injective _ (Sring F).injective h1

lemma totalDegree_sigmaHom_le {n : ℕ} (a : Fin n → F) (f : BRing F n) :
    (sigmaHom a f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree]
  apply Finset.sup_le
  intro b hb
  rw [mem_support_iff, coeff_sigmaHom] at hb
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hle : b ≤ m := by
    intro j
    by_contra hlt
    push Not at hlt
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]), mul_zero]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, b j ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => hle j
    _ ≤ f.totalDegree := sum_le_totalDegree hm

lemma exists_top {n : ℕ} {f : BRing F n} (hf : f ≠ 0) :
    ∃ m0 ∈ f.support, ∑ j, m0 j = f.totalDegree := by
  classical
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hf
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image f.support (fun m => ∑ j, m j) hne
  refine ⟨m0, hm0, le_antisymm (sum_le_totalDegree hm0) ?_⟩
  rw [totalDegree]
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hmax m hm

lemma eigen_const {n : ℕ} (a : Fin n → F) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : BRing F n) (hf : f ≠ 0) (lam : Fqt F) (hfl : sigmaHom a f = C lam * f) :
    ∃ f0 : Fqt F, f = C f0 := by
  classical
  obtain ⟨m0, hm0, hdeg⟩ := exists_top hf
  have hcoef : Sring F (f.coeff m0) = lam * f.coeff m0 := by
    have h1 := coeff_sigmaHom_top a f m0 hdeg.ge
    rw [hfl, coeff_C_mul] at h1
    exact h1.symm
  have hfm : f.coeff m0 ≠ 0 := mem_support_iff.mp hm0
  have hlam : lam ≠ 0 := by
    rintro rfl
    have h1 : sigmaHom a f = 0 := by rw [hfl, C_0, zero_mul]
    exact hf (sigmaHom_injective a (h1.trans (map_zero _).symm))
  have hinv : sigmaHom a (C (f.coeff m0)⁻¹ * f) = C (f.coeff m0)⁻¹ * f := by
    rw [map_mul, sigmaHom_C, hfl, map_inv₀, hcoef, ← mul_assoc, ← C_mul]
    congr 2
    field_simp
  obtain ⟨c, hc⟩ := lemma58_core a ha ha0 _ hinv
  refine ⟨f.coeff m0 * cK c, ?_⟩
  rw [C_mul, hc, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hfm, C_1, one_mul]

theorem thm59_core {n : ℕ} (a : Fin n → F) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (h : LField F n) (hh : sigmaL a h = h) : ∃ c : Fq F, embFqL c = h := by
  classical
  set u := IsFractionRing.num (BRing F n) h with hu
  set v : BRing F n := (IsFractionRing.den (BRing F n) h : BRing F n) with hv
  have hv0 : v ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (BRing F n) h).2
  have huv : algebraMap _ (LField F n) u / algebraMap _ (LField F n) v = h :=
    IsFractionRing.mk'_num_den' _ h
  have hrel : IsRelPrime u v := IsFractionRing.num_den_reduced _ h
  have hinjL : Function.Injective (algebraMap (BRing F n) (LField F n)) :=
    IsFractionRing.injective _ _
  have hne : ∀ x : BRing F n, x ≠ 0 → algebraMap (BRing F n) (LField F n) x ≠ 0 :=
    fun x hx => (map_ne_zero_iff _ hinjL).mpr hx
  have hσne : ∀ x : BRing F n, x ≠ 0 → sigmaHom a x ≠ 0 :=
    fun x hx => (map_ne_zero_iff _ (sigmaHom_injective a)).mpr hx
  set p := IsLocalization.sec (nonZeroDivisors (BRing F n)) h with hp
  have hp2 : (p.2 : BRing F n) ≠ 0 := nonZeroDivisors.ne_zero p.2.2
  have hsec : h * algebraMap _ _ (p.2 : BRing F n) = algebraMap _ _ p.1 :=
    IsLocalization.sec_spec _ h
  have hcross : u * (p.2 : BRing F n) = p.1 * v := by
    apply hinjL
    rw [map_mul, map_mul, ← hsec, ← huv]
    field_simp [hne v hv0]
  have hsig : sigmaL a h = algebraMap _ (LField F n) (sigmaHom a u) /
      algebraMap _ (LField F n) (sigmaHom a v) := by
    rw [sigmaL, ← hp, sigmaB_eq, sigmaB_eq,
      div_eq_div_iff (hne _ (hσne _ hp2)) (hne _ (hσne _ hv0)), ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, ← hcross, mul_comm]
  have hkey : sigmaHom a u * v = u * sigmaHom a v := by
    have h1 := hh
    rw [hsig, ← huv, div_eq_div_iff (hne _ (hσne _ hv0)) (hne _ hv0), ← map_mul,
      ← map_mul] at h1
    exact hinjL h1
  have hdvd : v ∣ sigmaHom a v := by
    apply hrel.symm.dvd_of_dvd_mul_left
    exact ⟨sigmaHom a u, by rw [← hkey, mul_comm]⟩
  obtain ⟨w, hw⟩ := hdvd
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact hσne v hv0 hw
  have htd : w.totalDegree = 0 := by
    have h1 := totalDegree_sigmaHom_le a v
    rw [hw, totalDegree_mul_of_isDomain hv0 hw0] at h1
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at htd
  set lam := w.coeff 0 with hlamdef
  have hvl : sigmaHom a v = C lam * v := by rw [hw, htd, mul_comm]
  have hul : sigmaHom a u = C lam * u := by
    apply mul_right_cancel₀ hv0
    rw [hkey, hvl]
    ring
  have hlam : lam ≠ 0 := by
    rintro h0
    rw [h0, C_0, zero_mul] at hvl
    exact hσne v hv0 hvl
  obtain ⟨v0, hv0'⟩ := eigen_const a ha ha0 v hv0 lam hvl
  by_cases hu0 : u = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, ← huv, hu0, map_zero, zero_div]
  obtain ⟨u0, hu0'⟩ := eigen_const a ha ha0 u hu0 lam hul
  have hSu : Sring F u0 = lam * u0 := by
    have h1 := hul
    rw [hu0', sigmaHom_C, ← C_mul] at h1
    exact C_injective _ _ h1
  have hSv : Sring F v0 = lam * v0 := by
    have h1 := hvl
    rw [hv0', sigmaHom_C, ← C_mul] at h1
    exact C_injective _ _ h1
  have hv00 : v0 ≠ 0 := by
    rintro rfl
    apply hv0
    rw [hv0', C_0]
  have hfix : Sring F (u0 / v0) = u0 / v0 := by
    rw [map_div₀, hSu, hSv]
    field_simp
  obtain ⟨c, hc⟩ := fixed_of_Sring hfix
  refine ⟨c, ?_⟩
  rw [← huv, hu0', hv0']
  have e1 : (embFqL (n := n) c : LField F n) = embFqtL (n := n) (u0 / v0) := by
    rw [← hc]
    rfl
  rw [e1, map_div₀]
  rfl

end Thm59

end P2M_9ba2a679

theorem solution {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (h : LField F n) (hh : sigmaL a h = h) :
    ∃ c : Fq F, embFqL c = h :=
  P2M_9ba2a679.thm59_core a ha ha0 h hh
