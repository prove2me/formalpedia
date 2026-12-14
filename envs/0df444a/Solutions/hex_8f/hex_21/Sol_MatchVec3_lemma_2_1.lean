-- Prove2me | solution 1 for MatchVec3.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:32:35.768637+00:00
-- url     : https://prove2.me/submissions/8661e112-45ce-46c1-bf71-d1368f51356d

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily
import Definitions.hex_4f.hex_f2.Def_MatchVec3_MV

open MatchVec3

namespace P2M_8f2166f6

open Polynomial

section Deg

variable (R : Type*) [Field R] (m n : ℕ)

/-- forward difference along coordinate `k` -/
def D (k : Fin n) : ((Fin n → ZMod m) → R) →ₗ[R] ((Fin n → ZMod m) → R) where
  toFun F x := F (x + Pi.single k 1) - F x
  map_add' F G := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c F := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- functions of (difference) degree `≤ d` -/
def W : ℕ → Submodule R ((Fin n → ZMod m) → R)
  | 0 => ⨅ k, LinearMap.ker (D R m n k)
  | d + 1 => ⨅ k, (W d).comap (D R m n k)

variable {R m n}

lemma D_apply (k : Fin n) (F : (Fin n → ZMod m) → R) (x : Fin n → ZMod m) :
    D R m n k F x = F (x + Pi.single k 1) - F x := rfl

lemma mem_W_zero {F : (Fin n → ZMod m) → R} : F ∈ W R m n 0 ↔ ∀ k, D R m n k F = 0 := by
  simp [W, Submodule.mem_iInf, LinearMap.mem_ker]

lemma mem_W_succ {d : ℕ} {F : (Fin n → ZMod m) → R} :
    F ∈ W R m n (d + 1) ↔ ∀ k, D R m n k F ∈ W R m n d := by
  simp [W, Submodule.mem_iInf, Submodule.mem_comap]

lemma shift_nat (F : (Fin n → ZMod m) → R) (k : Fin n)
    (hF : D R m n k F = 0) (y : Fin n → ZMod m) (j : ℕ) :
    F (y + j • Pi.single k 1) = F y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := congrFun hF (y + j • Pi.single k 1)
    rw [D_apply, Pi.zero_apply, sub_eq_zero] at h
    rw [succ_nsmul, ← add_assoc, h, ih]

lemma shift_single [NeZero m] (F : (Fin n → ZMod m) → R) (k : Fin n)
    (hF : D R m n k F = 0) (y : Fin n → ZMod m) (c : ZMod m) :
    F (y + Pi.single k c) = F y := by
  have : (Pi.single k c : Fin n → ZMod m) = c.val • (Pi.single k (1 : ZMod m) : Fin n → ZMod m) := by
    ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  rw [this, shift_nat F k hF]

lemma const_of [NeZero m] (F : (Fin n → ZMod m) → R)
    (hF : ∀ k, D R m n k F = 0) (x : Fin n → ZMod m) : F x = F 0 := by
  classical
  have key : ∀ s : Finset (Fin n), F (∑ k ∈ s, Pi.single k (x k)) = F 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_comm, shift_single F a (hF a), ih]
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this

lemma finrank_W_le [NeZero m] : ∀ d, Module.finrank R (W R m n d) ≤ (n + 1) ^ d
  | 0 => by
    let φ : W R m n 0 →ₗ[R] R := (LinearMap.proj 0).comp (W R m n 0).subtype
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro F hF
      rw [LinearMap.mem_ker] at hF
      have hF' := mem_W_zero.1 F.2
      ext x
      simp only [Submodule.coe_zero, Pi.zero_apply]
      rw [const_of (F : (Fin n → ZMod m) → R) hF' x]
      exact hF
    calc Module.finrank R (W R m n 0) ≤ Module.finrank R R :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = (n + 1) ^ 0 := by simp
  | d + 1 => by
    have hmem : ∀ (F : W R m n (d + 1)) (k : Fin n), D R m n k F ∈ W R m n d :=
      fun F k => mem_W_succ.1 F.2 k
    let φ : W R m n (d + 1) →ₗ[R] (Fin n → W R m n d) × R :=
      LinearMap.prod
        (LinearMap.pi fun k =>
          ((D R m n k).comp (W R m n (d + 1)).subtype).codRestrict (W R m n d)
            (fun F => hmem F k))
        ((LinearMap.proj 0).comp (W R m n (d + 1)).subtype)
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro F hF
      rw [LinearMap.mem_ker] at hF
      have h1 : ∀ k, D R m n k F = 0 := by
        intro k
        have := congrArg (fun z => ((z.1 k : W R m n d) : (Fin n → ZMod m) → R)) hF
        simp only [φ, LinearMap.prod_apply, LinearMap.pi_apply, LinearMap.codRestrict_apply,
          LinearMap.comp_apply, Submodule.subtype_apply, Prod.fst_zero, Pi.zero_apply,
          Submodule.coe_zero, Pi.prod] at this
        exact this
      have h2 : (F : (Fin n → ZMod m) → R) 0 = 0 := by
        have := congrArg Prod.snd hF
        simpa [φ] using this
      ext x
      simp only [Submodule.coe_zero, Pi.zero_apply]
      rw [const_of (F : (Fin n → ZMod m) → R) h1 x]
      exact h2
    have ih := finrank_W_le d
    calc Module.finrank R (W R m n (d + 1))
        ≤ Module.finrank R ((Fin n → W R m n d) × R) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = n * Module.finrank R (W R m n d) + 1 := by
          rw [Module.finrank_prod, Module.finrank_pi_fintype]
          simp
      _ ≤ n * (n + 1) ^ d + 1 := by gcongr
      _ ≤ (n + 1) ^ (d + 1) := by
          have : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos n)
          rw [pow_succ]
          nlinarith

end Deg

section OneVar

variable (R : Type*) [Field R] (m : ℕ)

/-- shift by one on functions `ZMod m → R` -/
def T : Module.End R (ZMod m → R) := LinearMap.funLeft R R (fun a : ZMod m => a + 1)

variable {R m}

lemma T_pow_apply (j : ℕ) (g : ZMod m → R) (a : ZMod m) : (T R m ^ j) g a = g (a + j) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    show ((T R m ^ j) g) (a + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

lemma aeval_T_eq_zero {p α : ℕ} [Fact p.Prime] [CharP R p] (hm : m = p ^ α) :
    aeval (T R m) ((X - 1 : R[X]) ^ m) = 0 := by
  subst hm
  rw [sub_pow_char_pow, one_pow, map_sub, map_pow, aeval_X, map_one]
  ext g a
  simp [T_pow_apply]

end OneVar

section Comp

variable {R : Type*} [Field R] {m n : ℕ}

lemma D_funLeft [NeZero m] (u : Fin n → ZMod m) (k : Fin n) (G : ZMod m → R) :
    D R m n k (LinearMap.funLeft R R (fun x => u ⬝ᵥ x) G) =
      LinearMap.funLeft R R (fun x => u ⬝ᵥ x) (aeval (T R m) ((X : R[X]) ^ (u k).val - 1) G) := by
  ext x
  simp [D_apply, LinearMap.funLeft, T_pow_apply, dotProduct_add, dotProduct_single,
    map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, ZMod.natCast_zmod_val]

lemma comp_mem_W [NeZero m] (u : Fin n → ZMod m) (g : ZMod m → R)
    (hT : aeval (T R m) ((X - 1 : R[X]) ^ m) = 0) (hm : 1 ≤ m) :
    ∀ d (P : R[X]), (X - 1 : R[X]) ^ (m - (d + 1)) ∣ P →
      LinearMap.funLeft R R (fun x : Fin n → ZMod m => u ⬝ᵥ x) (aeval (T R m) P g) ∈ W R m n d := by
  have hdvd : ∀ j : ℕ, (X - 1 : R[X]) ∣ X ^ j - 1 := by
    intro j
    simpa [one_pow] using sub_dvd_pow_sub_pow (X : R[X]) 1 j
  intro d
  induction d with
  | zero =>
    intro P hP
    rw [mem_W_zero]
    intro k
    rw [D_funLeft, ← Module.End.mul_apply, ← map_mul]
    have : aeval (T R m) (((X : R[X]) ^ (u k).val - 1) * P) = 0 := by
      obtain ⟨Q, hQ⟩ := hP
      obtain ⟨Q', hQ'⟩ := hdvd (u k).val
      rw [hQ, hQ']
      have : (X - 1 : R[X]) * Q' * ((X - 1) ^ (m - (0 + 1)) * Q) =
          (X - 1) ^ m * (Q' * Q) := by
        have hm' : m = (m - (0 + 1)) + 1 := by omega
        conv_rhs => rw [hm']
        ring
      rw [this, map_mul, hT, zero_mul]
    rw [this]
    rfl
  | succ d ih =>
    intro P hP
    rw [mem_W_succ]
    intro k
    rw [D_funLeft, ← Module.End.mul_apply, ← map_mul]
    apply ih
    obtain ⟨Q', hQ'⟩ := hdvd (u k).val
    have h1 : (X - 1 : R[X]) ^ (m - (d + 1)) ∣ (X - 1) * (X - 1) ^ (m - (d + 1 + 1)) := by
      rw [← pow_succ']
      exact pow_dvd_pow _ (by omega)
    rw [hQ']
    calc (X - 1 : R[X]) ^ (m - (d + 1)) ∣ (X - 1) * (X - 1) ^ (m - (d + 1 + 1)) := h1
      _ ∣ (X - 1) * Q' * P := by
          rw [mul_assoc, mul_comm Q', ← mul_assoc]
          exact Dvd.dvd.mul_right (mul_dvd_mul_left _ hP) _

end Comp

/-- the main counting bound -/
theorem card_le {m n : ℕ} (p α : ℕ) [hp : Fact p.Prime] (hm : m = p ^ α) (K : ℕ)
    (U V : Fin K → Fin n → ZMod m) (h : IsMVFamily U V) : K ≤ (n + 1) ^ (m - 1) := by
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow _ _ hp.out.pos
  haveI : NeZero m := ⟨by omega⟩
  let R := ZMod p
  let g : ZMod m → R := fun a => if a = 0 then 1 else 0
  let f : Fin K → ((Fin n → ZMod m) → R) := fun i =>
    LinearMap.funLeft R R (fun x : Fin n → ZMod m => U i ⬝ᵥ x) (aeval (T R m) (1 : R[X]) g)
  have hT : aeval (T R m) ((X - 1 : R[X]) ^ m) = 0 := aeval_T_eq_zero hm
  have hmem : ∀ i, f i ∈ W R m n (m - 1) := by
    intro i
    apply comp_mem_W (U i) g hT hm1 (m - 1) 1
    have : m - (m - 1 + 1) = 0 := by omega
    rw [this, pow_zero]
  have hf : ∀ i x, f i x = if U i ⬝ᵥ x = 0 then 1 else 0 := by
    intro i x
    simp [f, g, LinearMap.funLeft]
  let f' : Fin K → W R m n (m - 1) := fun i => ⟨f i, hmem i⟩
  have hli : LinearIndependent R f' := by
    apply LinearIndependent.of_comp (W R m n (m - 1)).subtype
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrFun hc (V j)
    simp only [Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, f'] at this
    rw [Finset.sum_eq_single j] at this
    · rw [hf, if_pos (h.1 j), mul_one] at this
      exact this
    · intro i _ hij
      rw [hf, if_neg (h.2 i j hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this.trans (finrank_W_le (m - 1))

lemma dvd_of_gcd_dvd (N : ℕ) [NeZero N] (x y : ZMod N) (h : Nat.gcd x.val N ∣ y.val) :
    x ∣ y := by
  obtain ⟨c, hc⟩ := h
  have hb := Nat.gcd_eq_gcd_ab x.val N
  refine ⟨(Nat.gcdA x.val N : ZMod N) * c, ?_⟩
  have h1 : ((Nat.gcd x.val N : ℕ) : ZMod N) = x * (Nat.gcdA x.val N : ZMod N) := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hb
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at this
    exact this
  calc y = ((y.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val y).symm
    _ = ((Nat.gcd x.val N : ℕ) : ZMod N) * c := by rw [hc]; push_cast; ring
    _ = _ := by rw [h1]; ring

lemma dvd_or_dvd (p α : ℕ) (hp : p.Prime) (x y : ZMod (p ^ α)) : x ∣ y ∨ y ∣ x := by
  haveI : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right x.val (p ^ α))
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right y.val (p ^ α))
  rcases le_total a b with hab | hab
  · left
    apply dvd_of_gcd_dvd
    rw [ha]
    exact (pow_dvd_pow p hab).trans (hb ▸ Nat.gcd_dvd_left y.val (p ^ α))
  · right
    apply dvd_of_gcd_dvd
    rw [hb]
    exact (pow_dvd_pow p hab).trans (ha ▸ Nat.gcd_dvd_left x.val (p ^ α))

lemma card_le_one (p α : ℕ) (hp : p.Prime) (K : ℕ)
    (U V : Fin K → Fin 1 → ZMod (p ^ α)) (h : IsMVFamily U V) : K ≤ 1 := by
  by_contra hK
  push_neg at hK
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hdot : ∀ i j, U i ⬝ᵥ V j = U i 0 * V j 0 := by
    intro i j; simp [dotProduct]
  have e00 := h.1 i0
  have e11 := h.1 i1
  have e01 := h.2 i0 i1 hne
  have e10 := h.2 i1 i0 hne.symm
  rw [hdot] at e00 e11 e01 e10
  rcases dvd_or_dvd p α hp (U i0 0) (U i1 0) with ⟨c, hc⟩ | ⟨c, hc⟩
  · apply e10
    rw [hc, mul_comm (U i0 0) c, mul_assoc, e00, mul_zero]
  · apply e01
    rw [hc, mul_comm (U i1 0) c, mul_assoc, e11, mul_zero]

end P2M_8f2166f6

open P2M_8f2166f6 in
theorem solution {m : ℕ} (hm : IsPrimePow m) :
    (∀ (n K : ℕ) (U V : Fin K → Fin n → ZMod m), 1 ≤ n → IsMVFamily U V →
      (K : ℝ) ≤ (2 * Real.exp 1 * m * n) ^ (m - 1)) ∧
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → MV m n 3 ≤ n ^ c := by
  obtain ⟨p, α, hp, hα, hpm⟩ := (isPrimePow_nat_iff m).1 hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := by rw [← hpm]; exact Nat.one_le_pow _ _ hp.pos
  constructor
  · intro n K U V hn hUV
    have hK := card_le p α hpm.symm K U V hUV
    have hK' : (K : ℝ) ≤ ((n : ℝ) + 1) ^ (m - 1) := by exact_mod_cast hK
    refine hK'.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h1 : (1 : ℝ) ≤ Real.exp 1 * m := by nlinarith
    nlinarith
  · refine ⟨2 * (m - 1), ?_⟩
    intro n hn
    apply csSup_le'
    rintro K ⟨U, V, hUV, -⟩
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : n = 1 := by omega
      subst this
      subst hpm
      simpa using card_le_one p α hp K U V hUV
    · have hK := card_le p α hpm.symm K U V hUV
      refine hK.trans ?_
      rw [pow_mul]
      apply Nat.pow_le_pow_left
      nlinarith
