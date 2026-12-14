-- Prove2me | solution 1 for FullRankSmallSetQLTC.IndependentChecks.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:09:55.14272+00:00
-- url     : https://prove2.me/submissions/98b16aa8-e407-4957-84dd-6486e9db6ffd

import Mathlib
import Definitions.hex_14.hex_a8.Def_FullRankSmallSetQLTC_IndependentChecks_Quaternion

set_option autoImplicit false

open FullRankSmallSetQLTC.IndependentChecks
open Quaternion Pointwise

namespace P2M_75a90203

open FullRankSmallSetQLTC.IndependentChecks

lemma redZ_re (m : ℕ) (a : ℍ[ℤ]) : (redZ m a).re = (a.re : ZMod (2 ^ m)) := rfl
lemma redZ_imI (m : ℕ) (a : ℍ[ℤ]) : (redZ m a).imI = (a.imI : ZMod (2 ^ m)) := rfl
lemma redZ_imJ (m : ℕ) (a : ℍ[ℤ]) : (redZ m a).imJ = (a.imJ : ZMod (2 ^ m)) := rfl
lemma redZ_imK (m : ℕ) (a : ℍ[ℤ]) : (redZ m a).imK = (a.imK : ZMod (2 ^ m)) := rfl

lemma normSq_eq {R : Type*} [CommRing R] (a : ℍ[R]) :
    Quaternion.normSq a = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [Quaternion.normSq_def']

lemma normSq_redZ (m : ℕ) (a : ℍ[ℤ]) :
    Quaternion.normSq (redZ m a) = ((Quaternion.normSq a : ℤ) : ZMod (2 ^ m)) := by
  rw [normSq_eq, normSq_eq, redZ_re, redZ_imI, redZ_imJ, redZ_imK]
  push_cast
  ring

lemma sq_cases (x : ℤ) : (Even x ∧ ∃ q, x ^ 2 = 4 * q) ∨ (Odd x ∧ ∃ q, x ^ 2 = 4 * q + 1) := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact ⟨⟨k, hk⟩, k ^ 2, by subst hk; ring⟩
  · right; exact ⟨⟨k, hk⟩, k ^ 2 + k, by subst hk; ring⟩

lemma im_even {n : ℕ} (hn4 : n % 4 = 1) {a : ℍ[ℤ]} (ha : a ∈ APos n) :
    Even a.imI ∧ Even a.imJ ∧ Even a.imK := by
  obtain ⟨hN, hodd, _⟩ := ha
  rw [normSq_eq] at hN
  rcases sq_cases a.re with ⟨h0, _⟩ | ⟨_, q0, hq0⟩
  · exact absurd h0 (Int.not_even_iff_odd.mpr hodd)
  rcases sq_cases a.imI with ⟨h1, q1, hq1⟩ | ⟨_, q1, hq1⟩ <;>
  rcases sq_cases a.imJ with ⟨h2, q2, hq2⟩ | ⟨_, q2, hq2⟩ <;>
  rcases sq_cases a.imK with ⟨h3, q3, hq3⟩ | ⟨_, q3, hq3⟩ <;>
  rw [hq0, hq1, hq2, hq3] at hN <;>
  first | exact ⟨h1, h2, h3⟩ | (exfalso; omega)

lemma coprime_two_of_odd (x : ℤ) (hx : Odd x) : IsCoprime (2 : ℤ) x := by
  obtain ⟨j, hj⟩ := hx
  exact ⟨-j, 1, by rw [hj]; ring⟩

/-- The integer core of the injectivity argument. -/
lemma core_int (m : ℕ) (hm : 3 ≤ m) (n : ℤ) (hnodd : Odd n)
    (hK : n < (2 ^ (m - 1)) ^ 2)
    (a0 a1 a2 a3 b0 b1 b2 b3 l : ℤ)
    (hNa : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = n)
    (hNb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 = n)
    (ha0 : Odd a0) (ha0p : 0 < a0) (hb0p : 0 < b0)
    (ha1 : Even a1) (ha2 : Even a2) (ha3 : Even a3)
    (h0 : (2 : ℤ) ^ m ∣ b0 - l * a0) (h1 : (2 : ℤ) ^ m ∣ b1 - l * a1)
    (h2 : (2 : ℤ) ^ m ∣ b2 - l * a2) (h3 : (2 : ℤ) ^ m ∣ b3 - l * a3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  set K : ℤ := 2 ^ (m - 1) with hKdef
  have hKpos : 0 < K := by positivity
  have h2K : (2 : ℤ) ^ m = 2 * K := by
    rw [hKdef, ← pow_succ']; congr 1; omega
  have hK4 : K = 4 * 2 ^ (m - 3) := by
    rw [hKdef, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have bnd : ∀ x : ℤ, x ^ 2 ≤ n → |x| < K := fun x hx =>
    abs_lt_of_sq_lt_sq (lt_of_le_of_lt hx hK) hKpos.le
  have ba0 := bnd a0 (by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3])
  have ba1 := bnd a1 (by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3])
  have ba2 := bnd a2 (by nlinarith [sq_nonneg a1, sq_nonneg a0, sq_nonneg a3])
  have ba3 := bnd a3 (by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a0])
  have bb1 := bnd b1 (by nlinarith [sq_nonneg b0, sq_nonneg b2, sq_nonneg b3])
  have bb2 := bnd b2 (by nlinarith [sq_nonneg b1, sq_nonneg b0, sq_nonneg b3])
  have bb3 := bnd b3 (by nlinarith [sq_nonneg b1, sq_nonneg b2, sq_nonneg b0])
  -- Step 1: `l ^ 2 ≡ 1 (mod 2 ^ m)`.
  have hl1 : (2 : ℤ) ^ m ∣ l ^ 2 - 1 := by
    have hl2 : (2 : ℤ) ^ m ∣ n * (l ^ 2 - 1) := by
      obtain ⟨t0, ht0⟩ := h0
      obtain ⟨t1, ht1⟩ := h1
      obtain ⟨t2, ht2⟩ := h2
      obtain ⟨t3, ht3⟩ := h3
      refine ⟨-(t0 * (b0 + l * a0) + t1 * (b1 + l * a1) + t2 * (b2 + l * a2) +
        t3 * (b3 + l * a3)), ?_⟩
      linear_combination (-l ^ 2) * hNa + hNb - (b0 + l * a0) * ht0 - (b1 + l * a1) * ht1 -
        (b2 + l * a2) * ht2 - (b3 + l * a3) * ht3
    exact (IsCoprime.pow_left (coprime_two_of_odd n hnodd)).dvd_of_dvd_mul_left hl2
  -- Step 2: `l ≡ ±1 (mod K)`.
  have hl : K ∣ l - 1 ∨ K ∣ l + 1 := by
    have hlodd : Odd l := by
      have h2d : (2 : ℤ) ∣ l ^ 2 - 1 := (dvd_pow_self 2 (by omega : m ≠ 0)).trans hl1
      rcases Int.even_or_odd l with ⟨k, hk⟩ | h
      · exfalso
        obtain ⟨j, hj⟩ := h2d
        have e : l ^ 2 - 1 = 2 * (2 * k ^ 2) - 1 := by rw [hk]; ring
        omega
      · exact h
    obtain ⟨k, hk⟩ := hlodd
    have e : l ^ 2 - 1 = 4 * (k * (k + 1)) := by rw [hk]; ring
    have hm2 : (2 : ℤ) ^ m = 4 * 2 ^ (m - 2) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hK2 : K = 2 * 2 ^ (m - 2) := by
      rw [hKdef, ← pow_succ']; congr 1; omega
    have hdiv : (2 : ℤ) ^ (m - 2) ∣ k * (k + 1) := by
      rw [e, hm2] at hl1
      exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hl1
    rcases Int.even_or_odd k with hke | hko
    · left
      have : (2 : ℤ) ^ (m - 2) ∣ k :=
        (IsCoprime.pow_left (coprime_two_of_odd (k + 1) hke.add_one)).dvd_of_dvd_mul_right hdiv
      obtain ⟨j, hj⟩ := this
      exact ⟨j, by rw [hK2, hk, hj]; ring⟩
    · right
      have : (2 : ℤ) ^ (m - 2) ∣ k + 1 :=
        (IsCoprime.pow_left (coprime_two_of_odd k hko)).dvd_of_dvd_mul_left hdiv
      obtain ⟨j, hj⟩ := this
      exact ⟨j, by rw [hK2, hk]; linear_combination 2 * hj⟩
  obtain ⟨ε, hε, hεl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ K ∣ l - ε := by
    rcases hl with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  -- Step 3: the pure parts agree up to the sign `ε`.
  have step3 : ∀ x y : ℤ, Even x → (2 : ℤ) ^ m ∣ y - l * x → |x| < K → |y| < K →
      y = ε * x := by
    intro x y hx hxy hxK hyK
    have hd : 2 * K ∣ y - ε * x := by
      have e : y - ε * x = (y - l * x) + 2 * (l - ε) * (x / 2) := by
        obtain ⟨r, hr⟩ := hx
        rw [hr, show (r + r) / 2 = r by omega]; ring
      rw [e, ← h2K]
      refine dvd_add hxy ?_
      rw [h2K]
      exact (mul_dvd_mul_left 2 hεl).mul_right _
    have habs : |y - ε * x| < 2 * K := by
      rw [abs_lt] at hxK hyK ⊢
      rcases hε with rfl | rfl <;> constructor <;> linarith [hxK.1, hxK.2, hyK.1, hyK.2]
    have := Int.eq_zero_of_abs_lt_dvd hd habs
    linarith
  have e1 := step3 a1 b1 ha1 h1 ba1 bb1
  have e2 := step3 a2 b2 ha2 h2 ba2 bb2
  have e3 := step3 a3 b3 ha3 h3 ba3 bb3
  -- Step 4: the real parts agree.
  have hsq : b0 ^ 2 = a0 ^ 2 := by
    rw [e1, e2, e3] at hNb
    rcases hε with rfl | rfl <;> linear_combination hNb - hNa
  have e0 : a0 = b0 := by
    have : (a0 - b0) * (a0 + b0) = 0 := by linear_combination -hsq
    rcases mul_eq_zero.mp this with h | h <;> linarith
  -- Step 5: the sign is `+1`.
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · exfalso
      have hd : K ∣ b0 - ε * a0 := by
        have e : b0 - ε * a0 = (b0 - l * a0) + (l - ε) * a0 := by ring
        rw [e]
        refine dvd_add ?_ (hεl.mul_right _)
        exact (Dvd.intro_left 2 h2K.symm).trans h0
      rw [h, ← e0, hK4] at hd
      have h4 : (4 : ℤ) ∣ a0 - -1 * a0 := (Dvd.intro _ rfl).trans hd
      obtain ⟨r, hr⟩ := ha0
      obtain ⟨j, hj⟩ := h4
      omega
  subst hε1
  refine ⟨e0, ?_, ?_, ?_⟩ <;> linarith

lemma coord_bound {n m : ℕ} (hm : 1 ≤ m) (hsep : 2 * Real.sqrt n < 2 ^ m) :
    (n : ℤ) < (2 ^ (m - 1)) ^ 2 := by
  have h2 : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hs : Real.sqrt n < 2 ^ (m - 1) := by linarith
  have := (Real.sqrt_lt' (by positivity)).mp hs
  exact_mod_cast this

lemma cast_even_min (m : ℕ) (z : ℤ) (hz : Even z) : (z : ZMod (2 ^ min m 1)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact (pow_dvd_pow 2 (min_le_right m 1)).trans (by simpa [even_iff_two_dvd] using hz)

lemma cast_odd_min (m : ℕ) (z : ℤ) (hz : Odd z) : (z : ZMod (2 ^ min m 1)) = 1 := by
  obtain ⟨k, hk⟩ := hz
  have h2 : ((2 * k : ℤ) : ZMod (2 ^ min m 1)) = 0 := cast_even_min m _ ⟨k, by ring⟩
  rw [hk]
  push_cast at h2 ⊢
  rw [h2, zero_add]

lemma exists_unit {n m : ℕ} (hn4 : n % 4 = 1) {a : ℍ[ℤ]} (ha : a ∈ APos n) :
    ∃ u : ↥(Um m), (((u : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) = redZ m a := by
  obtain ⟨he1, he2, he3⟩ := im_even hn4 ha
  obtain ⟨hN, hodd, _⟩ := ha
  have hcop : Nat.Coprime n (2 ^ m) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr (by omega)
  set r : (ZMod (2 ^ m))ˣ := ZMod.unitOfCoprime n hcop with hr
  have hrn : ((r : ZMod (2 ^ m))) = (n : ZMod (2 ^ m)) := rfl
  set x := redZ m a with hx
  have hnx : Quaternion.normSq x = (n : ZMod (2 ^ m)) := by
    rw [hx, normSq_redZ, hN]; simp
  set s : ZMod (2 ^ m) := ((r⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) with hs
  have hsn : s * (n : ZMod (2 ^ m)) = 1 := by
    rw [hs, ← hrn, Units.inv_mul]
  have hxy : x * (s • star x) = 1 := by
    rw [mul_smul_comm, Quaternion.self_mul_star, hnx, ← Quaternion.coe_smul, smul_eq_mul, hsn]
    rfl
  have hyx : (s • star x) * x = 1 := by
    rw [smul_mul_assoc, Quaternion.star_mul_self, hnx, ← Quaternion.coe_smul, smul_eq_mul, hsn]
    rfl
  let U : (ℍ[ZMod (2 ^ m)])ˣ := ⟨x, s • star x, hxy, hyx⟩
  have hU : U ∈ Um m := by
    rw [Um, MonoidHom.mem_ker]
    apply Units.ext
    rw [Units.coe_map, Units.val_one]
    change qmap _ x = 1
    ext
    · change (ZMod.castHom _ (ZMod (2 ^ min m 1))) ((a.re : ℤ) : ZMod (2 ^ m)) = 1
      rw [map_intCast]
      exact cast_odd_min m _ hodd
    · change (ZMod.castHom _ (ZMod (2 ^ min m 1))) ((a.imI : ℤ) : ZMod (2 ^ m)) = 0
      rw [map_intCast]
      exact cast_even_min m _ he1
    · change (ZMod.castHom _ (ZMod (2 ^ min m 1))) ((a.imJ : ℤ) : ZMod (2 ^ m)) = 0
      rw [map_intCast]
      exact cast_even_min m _ he2
    · change (ZMod.castHom _ (ZMod (2 ^ min m 1))) ((a.imK : ℤ) : ZMod (2 ^ m)) = 0
      rw [map_intCast]
      exact cast_even_min m _ he3
  exact ⟨⟨U, hU⟩, rfl⟩

lemma pim_eq {m : ℕ} {a : ℍ[ℤ]} (u : ↥(Um m))
    (hu : (((u : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) = redZ m a) :
    pim m a = (QuotientGroup.mk u : GHat m) := by
  have h : ∃ u : ↥(Um m), (((u : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) = redZ m a :=
    ⟨u, hu⟩
  unfold pim
  rw [dif_pos h]
  congr 1
  apply Subtype.ext
  apply Units.ext
  rw [h.choose_spec, hu]

lemma mk_eq_mk {m : ℕ} {u v : ↥(Um m)}
    (h : (QuotientGroup.mk u : GHat m) = QuotientGroup.mk v) :
    ∃ c : ZMod (2 ^ m), (((v : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) =
      c • (((u : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨(c : ZMod (2 ^ m)), ?_⟩
  have hc' := congrArg Units.val hc
  rw [Units.coe_map] at hc'
  change algebraMap (ZMod (2 ^ m)) ℍ[ZMod (2 ^ m)] (c : ZMod (2 ^ m)) =
    (((u⁻¹ * v : ↥(Um m)) : (ℍ[ZMod (2 ^ m)])ˣ) : ℍ[ZMod (2 ^ m)]) at hc'
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] at hc'
  rw [Algebra.smul_def, Algebra.commutes, hc', ← mul_assoc, Units.mul_inv, one_mul]

lemma mk_eq_one {m : ℕ} {u : ↥(Um m)} (h : (QuotientGroup.mk u : GHat m) = 1) :
    ∃ c : ZMod (2 ^ m), (((u : (ℍ[ZMod (2 ^ m)])ˣ)) : ℍ[ZMod (2 ^ m)]) =
      algebraMap (ZMod (2 ^ m)) ℍ[ZMod (2 ^ m)] c := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (congrArg Units.val hc).symm⟩

lemma dvd_of_cast_eq {m : ℕ} (x y : ℤ) (c : ZMod (2 ^ m))
    (h : (y : ZMod (2 ^ m)) = c * (x : ZMod (2 ^ m))) :
    (2 : ℤ) ^ m ∣ y - (c.val : ℤ) * x := by
  have h' : (((c.val : ℤ) * x : ℤ) : ZMod (2 ^ m)) = (y : ZMod (2 ^ m)) := by
    rw [h]; push_cast; rw [ZMod.natCast_zmod_val]
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
  exact_mod_cast this

end P2M_75a90203

theorem solution (n : ℕ) (hn : 0 < n) (hn4 : n % 4 = 1) (hsq : ¬ IsSquare n) (m : ℕ)
    (hm : 3 ≤ m) (hsep : 2 * Real.sqrt n < 2 ^ m) :
    Set.InjOn (pim m) (APos n) ∧ (1 : GHat m) ∉ Ared m n := by
  have hK := P2M_75a90203.coord_bound (by omega : 1 ≤ m) hsep
  have hnodd : Odd (n : ℤ) := by
    rw [Int.odd_iff]; omega
  constructor
  · intro a ha b hb hab
    obtain ⟨ua, hua⟩ := P2M_75a90203.exists_unit (m := m) hn4 ha
    obtain ⟨ub, hub⟩ := P2M_75a90203.exists_unit (m := m) hn4 hb
    rw [P2M_75a90203.pim_eq ua hua, P2M_75a90203.pim_eq ub hub] at hab
    obtain ⟨c, hc⟩ := P2M_75a90203.mk_eq_mk hab
    rw [hua, hub] at hc
    have e0 : (b.re : ZMod (2 ^ m)) = c * a.re := by
      have := congrArg QuaternionAlgebra.re hc
      rwa [Quaternion.re_smul, smul_eq_mul] at this
    have e1 : (b.imI : ZMod (2 ^ m)) = c * a.imI := by
      have := congrArg QuaternionAlgebra.imI hc
      rwa [Quaternion.imI_smul, smul_eq_mul] at this
    have e2 : (b.imJ : ZMod (2 ^ m)) = c * a.imJ := by
      have := congrArg QuaternionAlgebra.imJ hc
      rwa [Quaternion.imJ_smul, smul_eq_mul] at this
    have e3 : (b.imK : ZMod (2 ^ m)) = c * a.imK := by
      have := congrArg QuaternionAlgebra.imK hc
      rwa [Quaternion.imK_smul, smul_eq_mul] at this
    obtain ⟨ha1, ha2, ha3⟩ := P2M_75a90203.im_even hn4 ha
    obtain ⟨hNa, ha0, ha0p⟩ := ha
    obtain ⟨hNb, _, hb0p⟩ := hb
    rw [P2M_75a90203.normSq_eq] at hNa hNb
    obtain ⟨r0, r1, r2, r3⟩ := P2M_75a90203.core_int m hm n hnodd hK a.re a.imI a.imJ a.imK
      b.re b.imI b.imJ b.imK (c.val : ℤ) hNa hNb ha0 ha0p hb0p ha1 ha2 ha3
      (P2M_75a90203.dvd_of_cast_eq _ _ c e0) (P2M_75a90203.dvd_of_cast_eq _ _ c e1)
      (P2M_75a90203.dvd_of_cast_eq _ _ c e2) (P2M_75a90203.dvd_of_cast_eq _ _ c e3)
    exact Quaternion.ext a b r0 r1 r2 r3
  · rintro ⟨a, ha, h1⟩
    obtain ⟨ua, hua⟩ := P2M_75a90203.exists_unit (m := m) hn4 ha
    rw [P2M_75a90203.pim_eq ua hua] at h1
    obtain ⟨c, hc⟩ := P2M_75a90203.mk_eq_one h1
    rw [hua] at hc
    have hz : ∀ x : ℤ, (x : ZMod (2 ^ m)) = 0 → x ^ 2 ≤ n → x = 0 := by
      intro x hx hxn
      have hd : (2 : ℤ) ^ m ∣ x := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd x (2 ^ m)).mp hx
        exact_mod_cast this
      have hb : |x| < 2 ^ (m - 1) := abs_lt_of_sq_lt_sq (lt_of_le_of_lt hxn hK) (by positivity)
      have h2 : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      apply Int.eq_zero_of_abs_lt_dvd hd
      rw [h2]
      have : (0 : ℤ) < 2 ^ (m - 1) := by positivity
      linarith
    obtain ⟨hNa, _, _⟩ := ha
    rw [P2M_75a90203.normSq_eq] at hNa
    have z1 : a.imI = 0 := by
      apply hz
      · have := congrArg QuaternionAlgebra.imI hc
        rw [Quaternion.algebraMap_def] at this
        exact this
      · nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK]
    have z2 : a.imJ = 0 := by
      apply hz
      · have := congrArg QuaternionAlgebra.imJ hc
        rw [Quaternion.algebraMap_def] at this
        exact this
      · nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK]
    have z3 : a.imK = 0 := by
      apply hz
      · have := congrArg QuaternionAlgebra.imK hc
        rw [Quaternion.algebraMap_def] at this
        exact this
      · nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imI]
    rw [z1, z2, z3] at hNa
    apply hsq
    refine ⟨a.re.natAbs, ?_⟩
    have : ((a.re.natAbs * a.re.natAbs : ℕ) : ℤ) = (n : ℤ) := by
      rw [Int.natAbs_mul_self, ← hNa]; ring
    exact_mod_cast this.symm
