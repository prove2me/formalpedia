-- Prove2me | solution 1 for OracleDistill.corollary_2b_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:15:10.744584+00:00
-- url     : https://prove2.me/submissions/7ae4fa67-13d4-44a3-94d4-df9a591709e7

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Theorems.hex_db.hex_56.Thm_OracleDistill_theorem_2b

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable


namespace C2B2

variable {n : ℕ}

lemma xor_self' (x : Bits n) : xorB x x = zeroB n := by
  funext i; unfold xorB zeroB; cases x i <;> rfl

lemma xor_zero' (x : Bits n) : xorB x (zeroB n) = x := by
  funext i; unfold xorB zeroB; cases x i <;> rfl

lemma xor_comm' (x y : Bits n) : xorB x y = xorB y x := by
  funext i; unfold xorB; cases x i <;> cases y i <;> rfl

lemma xor_assoc' (x y z : Bits n) : xorB (xorB x y) z = xorB x (xorB y z) := by
  funext i; unfold xorB; cases x i <;> cases y i <;> cases z i <;> rfl

lemma xor_cancel (x s : Bits n) : xorB (xorB x s) s = x := by
  rw [xor_assoc', xor_self', xor_zero']

lemma xor_eq_zero_iff (x y : Bits n) : xorB x y = zeroB n ↔ x = y := by
  constructor
  · intro h
    have h2 : xorB (xorB x y) y = xorB (zeroB n) y := by rw [h]
    rw [xor_assoc', xor_self', xor_zero', xor_comm', xor_zero'] at h2
    exact h2
  · rintro rfl; exact xor_self' x

lemma xor_eq_s_iff (x y s : Bits n) : xorB x y = s ↔ y = xorB x s := by
  constructor
  · rintro rfl; rw [← xor_assoc', xor_self', xor_comm', xor_zero']
  · rintro rfl; rw [← xor_assoc', xor_self', xor_comm', xor_zero']

/-- The canonical representative of `{x, x ⊕ s}` with bit `i₀` cleared. -/
def f0 (s : Bits n) (i₀ : Fin n) (x : Bits n) : Bits n := if x i₀ = true then xorB x s else x

lemma f0_bit (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) (x : Bits n) : f0 s i₀ x i₀ = false := by
  unfold f0
  split_ifs with h
  · simp [xorB, h, hs]
  · simpa using h

lemma f0_cases (s : Bits n) (i₀ : Fin n) (x : Bits n) : f0 s i₀ x = x ∨ f0 s i₀ x = xorB x s := by
  unfold f0; split_ifs <;> simp

lemma f0_xor (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) (x : Bits n) :
    f0 s i₀ (xorB x s) = f0 s i₀ x := by
  unfold f0
  have hb : xorB x s i₀ = !(x i₀) := by simp [xorB, hs]
  by_cases h : x i₀ = true
  · rw [if_pos h, if_neg (by rw [hb, h]; simp)]
  · rw [if_neg h, if_pos (by rw [hb]; simpa using h), xor_cancel]

lemma f0_simon (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) : f0 s i₀ ∈ simonSet n s := by
  intro x y
  constructor
  · intro h
    rcases f0_cases s i₀ x with hx | hx <;> rcases f0_cases s i₀ y with hy | hy
    · left; rw [xor_eq_zero_iff]; rw [← hx, ← hy]; exact h
    · right; rw [xor_eq_s_iff]
      have hxy : x = xorB y s := by rw [← hx, h, hy]
      rw [hxy, xor_cancel]
    · right; rw [xor_eq_s_iff]
      have : y = xorB x s := by rw [← hy, ← h, hx]
      exact this
    · left; rw [xor_eq_zero_iff]
      have : xorB x s = xorB y s := by rw [← hx, ← hy, h]
      have := congrArg (fun v => xorB v s) this
      simp only [xor_cancel] at this
      exact this
  · rintro (h | h)
    · rw [xor_eq_zero_iff] at h; rw [h]
    · rw [xor_eq_s_iff] at h; rw [h, f0_xor s i₀ hs]

/-- Flip bit `i₀`. -/
def flip0 (i₀ : Fin n) (v : Bits n) : Bits n := fun i => if i = i₀ then !(v i) else v i

lemma flip0_ne (i₀ : Fin n) (v : Bits n) : flip0 i₀ v ≠ v := by
  intro h; have := congrFun h i₀; simp [flip0] at this

/-- The perturbation: change the value on the class of `x` to a value outside the image. -/
def gx (s : Bits n) (i₀ : Fin n) (x : Bits n) : Bits n → Bits n :=
  fun z => Equiv.swap (f0 s i₀ x) (flip0 i₀ (f0 s i₀ x)) (f0 s i₀ z)

lemma gx_simon (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) (x : Bits n) :
    gx s i₀ x ∈ simonSet n s := by
  intro a b
  rw [← f0_simon s i₀ hs a b]
  simp only [gx]
  exact (Equiv.swap (f0 s i₀ x) (flip0 i₀ (f0 s i₀ x))).injective.eq_iff

lemma diff_iff (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) (x z : Bits n) :
    f0 s i₀ z ≠ gx s i₀ x z ↔ (x = z ∨ x = xorB z s) := by
  have hsim := f0_simon s i₀ hs z x
  have hkey : f0 s i₀ z ≠ gx s i₀ x z ↔ f0 s i₀ z = f0 s i₀ x := by
    simp only [gx]
    constructor
    · intro h
      by_contra hc
      apply h
      have hc2 : f0 s i₀ z ≠ flip0 i₀ (f0 s i₀ x) := by
        intro h2
        have := congrFun h2 i₀
        rw [f0_bit s i₀ hs z] at this
        simp only [flip0, if_true] at this
        rw [f0_bit s i₀ hs x] at this
        simp at this
      rw [Equiv.swap_apply_of_ne_of_ne hc hc2]
    · intro h
      rw [h, Equiv.swap_apply_left]
      exact (flip0_ne i₀ _).symm
  rw [hkey, hsim, xor_eq_zero_iff, xor_eq_s_iff]
  constructor
  · rintro (h | h)
    · left; exact h.symm
    · right; exact h
  · rintro (h | h)
    · left; exact h.symm
    · right; exact h

noncomputable def mu (s : Bits n) (i₀ : Fin n) (fg : (Bits n → Bits n) × (Bits n → Bits n)) : ℝ :=
  1 / (2 : ℝ) ^ n * ∑ x : Bits n, if (f0 s i₀, gx s i₀ x) = fg then 1 else 0

lemma card_bits : (Fintype.card (Bits n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma mu_weights (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) :
    IsPairWeights (simonSet n s) (mu s i₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fg
    unfold mu
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  · intro fg hfg
    unfold mu at hfg
    obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, (if (f0 s i₀, gx s i₀ x) = fg then (1 : ℝ) else 0) ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hfg
      rw [Finset.sum_eq_zero (fun x hx => hc x hx), mul_zero]
    have hx' : (f0 s i₀, gx s i₀ x) = fg := by
      by_contra h; exact hx (if_neg h)
    subst hx'
    refine ⟨f0_simon s i₀ hs, gx_simon s i₀ hs x, ?_⟩
    intro h
    simp only at h
    exact (diff_iff s i₀ hs x x).mpr (Or.inl rfl) (congrFun h x)
  · unfold mu
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [card_bits]
    field_simp

lemma xor_s_ne (s : Bits n) (hs0 : s ≠ zeroB n) (z : Bits n) : z ≠ xorB z s := by
  intro h
  apply hs0
  have h2 : xorB z z = xorB z (xorB z s) := by rw [← h]
  rw [← xor_assoc', xor_self', xor_comm', xor_zero'] at h2
  rw [← h2]

lemma lz_eq (s : Bits n) (i₀ : Fin n) (hs : s i₀ = true) (hs0 : s ≠ zeroB n) (z : Bits n) :
    lz (mu s i₀) z = 2 / (2 : ℝ) ^ n := by
  unfold lz mu
  have h1 : ∀ fg : (Bits n → Bits n) × (Bits n → Bits n),
      1 / (2 : ℝ) ^ n * (∑ x : Bits n, if (f0 s i₀, gx s i₀ x) = fg then (1 : ℝ) else 0) *
        (if fg.1 z ≠ fg.2 z then 1 else 0) =
      1 / (2 : ℝ) ^ n * ∑ x : Bits n, (if (f0 s i₀, gx s i₀ x) = fg then
        (if f0 s i₀ z ≠ gx s i₀ x z then (1 : ℝ) else 0) else 0) := by
    intro fg
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    split_ifs with h1 h2 h3 h3 <;> first | rfl | (subst h1; simp_all) | simp
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∀ x : Bits n, (if f0 s i₀ z ≠ gx s i₀ x z then (1 : ℝ) else 0) =
      if x = z ∨ x = xorB z s then 1 else 0 := by
    intro x
    have hiff := diff_iff s i₀ hs x z
    by_cases hc : x = z ∨ x = xorB z s
    · rw [if_pos hc, if_pos (hiff.mpr hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]
  simp_rw [h2]
  have h3 : ∑ x : Bits n, (if x = z ∨ x = xorB z s then (1 : ℝ) else 0) = 2 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun x : Bits n => x = z ∨ x = xorB z s) = {z, xorB z s} := by
      ext x; simp
    rw [this, Finset.card_pair (xor_s_ne s hs0 z)]
    norm_num
  rw [h3]
  ring

end C2B2

/-- **Corollary 2b.2** (Lower bound for distilling fixed-period Simon oracles with label-independent
KL matrices; arXiv:2609.31596v1, Corollary 2b.2, p. 89). For any nonzero `s ∈ {0,1}^n`, let
`F^Sim_s` be the set of functions `f : {0,1}^n → {0,1}^n` with `f(x) = f(y)` iff `x ⊕ y ∈ {0^n, s}`.
Any OD protocol as in Theorem 2b that distills `O_{F^Sim_s}` into itself, with oracles carrying
`m = n` response qubits, has query complexity `T_OD = Ω(M_r)`.
(One universal constant; purified ancilla.) -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ) (s : Bits n), s ≠ zeroB n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits n) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (simonSet n s) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ simonSet n s, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by
  obtain ⟨c₀, hc₀, h2b⟩ := theorem_2b
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro n r s hs0 ϵ hϵ A _ _ T Q hD hC
  obtain ⟨i₀, hi₀⟩ : ∃ i, s i = true := by
    by_contra h
    push_neg at h
    apply hs0
    funext i
    simpa [zeroB] using h i
  have hne : ∃ f ∈ simonSet n s, ∃ g ∈ simonSet n s, f ≠ g := by
    refine ⟨C2B2.f0 s i₀, C2B2.f0_simon s i₀ hi₀, C2B2.gx s i₀ (zeroB n),
      C2B2.gx_simon s i₀ hi₀ _, ?_⟩
    intro h
    exact (C2B2.diff_iff s i₀ hi₀ (zeroB n) (zeroB n)).mpr (Or.inl rfl) (congrFun h _)
  have h := h2b n n r (simonSet n s) hne (C2B2.mu s i₀) (C2B2.mu_weights s i₀ hi₀) ϵ hϵ T Q hD hC
  have hsup : (⨆ z : Bits n, lz (C2B2.mu s i₀) z) = 2 / (2 : ℝ) ^ n := by
    simp_rw [C2B2.lz_eq s i₀ hi₀ hs0]
    exact ciSup_const
  rw [hsup] at h
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have e : (Mr n r : ℝ) / ((2 : ℝ) ^ n * (2 / (2 : ℝ) ^ n)) = (Mr n r : ℝ) / 2 := by
    field_simp
  rw [e] at h
  linarith
