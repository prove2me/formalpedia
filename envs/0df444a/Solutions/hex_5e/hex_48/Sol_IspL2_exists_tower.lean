-- Prove2me | solution 1 for IspL2.exists_tower
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T13:24:24.642828+00:00
-- url     : https://prove2.me/submissions/c9df281f-60b8-4ef2-b07c-687e1daa6110

/-
Ported from github.com/anthropics/formal-math, isp-hilbert-spaces/Minimal (commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b).
Copyright (c) 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0 (see that repository's LICENSE and NOTICE).
Modified for prove2.me (Lean 4.33.1, Mathlib 0df444a3): namespace IspMinimal renamed IspL2; imports re-pointed to the
published bundles Def_IspL2_* and statements Thm_IspL2_*; ite_eq_left / ite_eq_right / dite_eq_left written as
if_pos / if_neg / dif_pos; the development's theorems renamed *_dev; modules merged into one file and unused
declarations pruned.
-/
import Definitions.hex_cc.hex_9a.Def_IspL2_Tower
import Theorems.hex_77.hex_96.Thm_IspL2_lemma2
import Mathlib

section
section
/-!
# The tower (what the Construction delivers), and the steps "Fibers" and "Splitting"
(paper, §4 "The construction" and §5 "Proof of the theorem")

This file is written against an abstract record `Tower` of what the paper's Construction (§4) produces:
spaces `K_n` with operators `T_n`, the embeddings `K_n ⊂ K_{n+1}`, the maps `V⁻_{n+1}, V⁺_{n+1}`,
the constants `τ_n, µ_n, L_n = L(T_n), γ_{n+1} = 24 L_n τ_{n+1}`, and, as further fields of the record
(hypotheses for this file, all proved for the actual construction in `Minimal.Construction`): the paper's
Lemma 3.2 (a) in the form of the two consequences the proof uses (`‖T_{n+1} b − T_n b‖ ≤ τ_{n+1}‖b‖`
for `b ∈ K_n` and `‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|c_i|) τ_{n+1}`), (b) Reach, (c) Split in bilinear form,
the identity `V±_m b = b` and inequality (3), the paper's bookkeeping `τ_0 = µ_0 = 1`, `τ_{n+1} ≤ τ_n/2`,
`γ_{n+1} ≤ 2^{−n−3} µ_k` for every `k ≤ n` (i.e. `≤ 2^{−n−3} min(µ_0, …, µ_n)`), `‖T_n‖ + τ_{n+1} ≤ 1`,
and `dim K_n < dim K_{n+1}` (used to make the closed union of the `K_n` infinite-dimensional).  `Minimal.Construction`
builds such a record from Lemma 3.2; `Minimal.Limit` embeds the `K_n` in `ℓ²`, builds `T` and finishes the proof.  Here:

Paper, §5, Fibers (condensed): "For s ∈ {±}^{N−n} let V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n, and let E_s be
the mean over s. By (3), E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64, so ‖V^s v − a‖ ≥ ¼ for at most a
quarter of the s; likewise for w, b. For the remaining s (at least half), ‖V^s v‖ ≤ 5/4 and
‖V⁻_n V^s v‖ ≥ 7/8 − √2/4 > ½, likewise for w with V⁺_n, so Reach gives A_s ∈ I₁(T_n) with
Re⟨A_s V^s v, V^s w⟩ ≥ µ. Put A_s = 0 otherwise. Then C = E_s (V^s)* A_s V^s has Re⟨Cv, w⟩ ≥ µ/2."

Paper, §5, Splitting (condensed): "For any family A_s ∈ I₁(T_n) there is A ∈ I₁(T_N) with
‖A − C‖ ≤ ρ_N := Σ_{n<m≤N} γ_m. For N = n take A = C. For N > n, sort by s_N:
C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1. Replacing C± by the A± ∈ I₁(T_{N−1}) given by induction
costs max± ‖A± − C±‖ ≤ ρ_{N−1}, and Split gives A = G at a further cost γ_N."

Lean (namespace `IspL2.Tower`, for a tower `𝔗`, a base level `b` and a height `k`, so that
the paper's `n` is `b` and `N` is `b + k`; sign strings are `s : Fin k → Bool`, `true = +`, index `0` the
top level):
* `up b k : K b → K (b + k)` the composite embedding; `Vs b k s : K (b + k) →L K b` the map `V^s`;
  `Vs_up`: `V^s a = a` for `a ∈ K_b`; `sum_norm_sq_Vs_le`: `E_s ‖V^s u‖² ≤ ‖u‖²` (from (3)).
* `sep n B₊ B₋ = ½((V⁺)* B₊ V⁺ + (V⁻)* B₋ V⁻)`, the operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` on `K_{n+1}` written
  without coordinates; `Cop b k A` the operator `C = E_s (V^s)* A_s V^s`, *defined* by the recursion
  "sort by s_N" (the top sign) and shown to have the averaging formula in `inner_Cop`.
* `splitting`: the paper's Splitting, with `rho b k = Σ_{j<k} γ_{b+1+j}`.
* `fibers`: the paper's Fibers: given `a, b ∈ K_b`… (here the base data are called `a0 b0 : K b`, and
  `v w` live in `K (b + 1 + k)`), the family `A_s` with `Re⟪w, C v⟫ ≥ µ_{b+1}/2`.  The counting
  ("at most a quarter … at least half") is done through the pointwise inequality
  `Re⟨A_s V^s v, V^s w⟩ ≥ µ(1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)`, which holds for good and bad `s`
  alike and averages to `≥ µ(1 − ¼ − ¼)`; this is the same estimate as the paper's count.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2
namespace Tower

variable (𝔗 : Tower)

instance (n : ℕ) : CompleteSpace (𝔗.K n) := FiniteDimensional.complete ℂ _

/-! ### The composite embeddings and the maps `V^s` -/

/-! ### The operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` in coordinate-free form, and `C = E_s (V^s)* A_s V^s` -/

/-! ### Fibers -/

end Tower

end IspL2
end

end
end

section
section
/-!
# Construction  (paper, §4 "The construction")

Paper, §4 (condensed): "Let K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1. Given the block (K_n, T_n) and µ_0, …, µ_n, choose
L_n = L(T_n), then 0 < τ_{n+1} ≤ τ_n/2 with γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n), then, by
Lemma 3.2, K_{n+1} = K_n^D, T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction:
‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1. For m > n, γ_m ≤ 2^{−m−2} µ_n, so Σ_{m>n} γ_m ≤ µ_n/4. (2)
Embed K_{m−1} ⊂ K_m isometrically by b ↦ ([b]_0 + [b]_{D−1})/√2; then
V±_m b = b (b ∈ K_{m−1}), ½ Σ± ‖V±_m v‖² = ‖v_0‖² + ‖v_{D−1}‖² ≤ ‖v‖² (v ∈ K_m). (3)"

Lean: `baseLevel` is `(ℂ, 0)` with `τ_0 = µ_0 = 1`; `Level.exists_next` performs one step of the recursion
(choosing `τ_{n+1} = min(τ_n/2, 2^{−n−3} min(µ_0..µ_n) / (24 L_n))` and applying `lemma2`); `levelSeq`
iterates it with `Classical.choice`; `tower` packages the result as an `IspL2.Tower`, verifying each of
that record's fields from Lemma 3.2 and the identities of `Minimal.Slots` (`Vminus_Vmap`, `pyth_V`,
`inner_sepOp_V`, …).  The invariant carried through the recursion is `‖T_n‖ + τ_n ≤ 1` together with the
running minimum `µmin_n = min(µ_0, …, µ_n)`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

/-- One level `(K_n, T_n)` of the recursion with its constants `τ_n, µ_n` and the running minimum
`µmin_n = min(µ_0, …, µ_n)`; invariant `‖T_n‖ + τ_n ≤ 1`. -/
structure Level where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  T : K →L[ℂ] K
  q : ℕ
  one_le_q : 1 ≤ q
  block : IsBlock T q
  τ : ℝ
  μ : ℝ
  μmin : ℝ
  τ_pos : 0 < τ
  μ_pos : 0 < μ
  μmin_pos : 0 < μmin
  μmin_le : μmin ≤ μ
  norm_T : ‖T‖ + τ ≤ 1

attribute [instance] Level.nacg Level.ips Level.fd

/-- Paper: "K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1". -/
def baseLevel : Level where
  K := ℂ
  T := 0
  q := 1
  one_le_q := le_rfl
  block := by
    refine isBlock_of_cyclic (x0 := (1 : ℂ)) (Module.finrank_self ℂ) (by simp) fun ξ => ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp
  τ := 1
  μ := 1
  μmin := 1
  τ_pos := one_pos
  μ_pos := one_pos
  μmin_pos := one_pos
  μmin_le := le_rfl
  norm_T := by simp

/-- The data joining level `n` to level `n + 1`: the embedding, `V∓`, and the conclusions of Lemma 3.2
with `τ = τ_{n+1}`, plus the paper's choice of `τ_{n+1}`. -/
structure Link (n : ℕ) (a b : Level) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  τ_half : b.τ ≤ a.τ / 2
  γ_le : 24 * Lconst a.T * b.τ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_eq : b.μmin = min a.μmin b.μ
  inter : ∀ v : a.K, ‖b.T (V v) - V (a.T v)‖ ≤ b.τ * ‖v‖
  aeval_le : ∀ p : ℂ[X], ‖aeval b.T p‖ ≤ ‖aeval a.T p‖ + ell p * b.τ
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  pyth : ∀ v : b.K, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Vp w‖ →
    ∃ A ∈ I1 b.T, b.μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1 a.T → Am ∈ I1 a.T →
    ∃ G ∈ I1 b.T, ∀ v w : b.K,
      ‖⟪w, G v⟫_ℂ - (⟪Vp w, Ap (Vp v)⟫_ℂ + ⟪Vm w, Am (Vm v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst a.T * b.τ * ‖v‖ * ‖w‖
  rank_lt : finrank ℂ a.K < finrank ℂ b.K

/-- Paper, §4: "Given the block (K_n, T_n) … choose … τ_{n+1} … then, by Lemma 3.2, K_{n+1} = K_n^D,
T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction." -/
theorem Level.exists_next (a : Level) (n : ℕ) : Nonempty (Σ b : Level, Link n a b) := by
  have hL := one_le_Lconst a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  -- "choose … 0 < τ_{n+1} ≤ τ_n/2 with 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0..µ_n)"
  set τ' : ℝ := min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T)) with hτ'
  have hτ'0 : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτ'1 : τ' ≤ a.τ / 2 := min_le_left _ _
  have hτ'2 : 24 * Lconst a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have := min_le_right (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  -- Lemma 3.2
  obtain ⟨d, hd2, S, μ', hμ', hblock, ha, hS1, hreach, hsplit⟩ :=
    lemma2 a.T a.q a.block a.one_le_q τ' hτ'0 hn
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let b : Level :=
    { K := Pw d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', τ_pos := hτ'0, μ_pos := hμ'
      μmin_pos := lt_min hμ hμ', μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift d a.T)
        have := norm_lift_le (d := d) a.T
        linarith [a.norm_T] }
  refine ⟨⟨b, ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K, hτ'1, hτ'2, rfl,
    ?_, ?_, ?_, ?_, ?_, hreach, ?_, ?_⟩⟩⟩
  · -- inter: ‖S(Vb) − V(Tb)‖ = ‖(S − T⊗1)(Vb)‖ ≤ τ‖b‖
    intro v
    change ‖S (Vmap d a.K v) - Vmap d a.K (a.T v)‖ ≤ τ' * ‖v‖
    rw [← lift_Vmap, ← sub_apply]
    refine ((S - lift d a.T).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · -- aeval_le: ‖p(S)‖ ≤ ‖p(T ⊗ 1)‖ + ell p ‖S − T ⊗ 1‖
    intro p
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (aeval (lift d a.T) p)
    have h2 := norm_aeval_sub_le S (lift d a.T) hS1 hx1 p
    have h3 : ‖aeval (lift d a.T) p‖ ≤ ‖aeval a.T p‖ := by
      rw [aeval_lift]; exact norm_lift_le _
    have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg p)
    change ‖aeval S p‖ ≤ ‖aeval a.T p‖ + ell p * τ'
    linarith
  · exact fun v => Vminus_Vmap hd1 v
  · exact fun v => Vplus_Vmap hd1 v
  · exact fun v => pyth_V hd1 v
  · -- split, in bilinear form
    intro Ap Am hAp hAm
    obtain ⟨G, hG, hGn⟩ := hsplit Ap Am hAp hAm
    refine ⟨G, hG, fun v w => ?_⟩
    change ‖⟪w, G v⟫_ℂ - (⟪Vplus d a.K w, Ap (Vplus d a.K v)⟫_ℂ +
      ⟪Vminus d a.K w, Am (Vminus d a.K v)⟫_ℂ) / 2‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ * ‖w‖
    rw [← inner_sepOp_V hd1, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    have := (G - sepOp d Ap Am).le_opNorm v
    have h2 : ‖G - sepOp d Ap Am‖ * ‖v‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ :=
      mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v]
  · -- rank
    change finrank ℂ a.K < finrank ℂ (Pw d a.K)
    rw [finrank_Pw, a.block.finrank_eq]
    nlinarith [a.one_le_q]

/-- The levels, by recursion with choice. -/
def levelSeq : ℕ → Level
  | 0 => baseLevel
  | n + 1 => (Classical.choice ((levelSeq n).exists_next n)).1

/-- The links between consecutive levels. -/
def linkSeq (n : ℕ) : Link n (levelSeq n) (levelSeq (n + 1)) :=
  (Classical.choice ((levelSeq n).exists_next n)).2

theorem μmin_le_μ (k n : ℕ) (h : k ≤ n) : (levelSeq n).μmin ≤ (levelSeq k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (levelSeq 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (levelSeq (n + 1)).μmin = min (levelSeq n).μmin (levelSeq (n + 1)).μ :=
        (linkSeq n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (levelSeq (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def tower : Tower where
  K := fun n => (levelSeq n).K
  T := fun n => (levelSeq n).T
  V := fun n => (linkSeq n).V
  Vm := fun n => (linkSeq n).Vm
  Vp := fun n => (linkSeq n).Vp
  τ := fun n => (levelSeq n).τ
  μ := fun n => (levelSeq n).μ
  τ_pos := fun n => (levelSeq n).τ_pos
  μ_pos := fun n => (levelSeq n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (linkSeq n).τ_half
  γ_le := fun n k hk => (linkSeq n).γ_le.trans
    (mul_le_mul_of_nonneg_left (μmin_le_μ k n hk) (by positivity))
  norm_T := fun n => by
    have := (levelSeq n).norm_T
    have := (linkSeq n).τ_half
    have := (levelSeq (n + 1)).τ_pos
    linarith
  inter := fun n => (linkSeq n).inter
  aeval_le := fun n => (linkSeq n).aeval_le
  Vm_V := fun n => (linkSeq n).Vm_V
  Vp_V := fun n => (linkSeq n).Vp_V
  pyth := fun n => (linkSeq n).pyth
  reach := fun n => (linkSeq n).reach
  split := fun n => (linkSeq n).split
  rank_lt := fun n => (linkSeq n).rank_lt

theorem exists_tower_dev : Nonempty Tower := ⟨tower⟩

end IspL2
end

end
end

section
open IspL2

theorem solution : Nonempty Tower := by
  apply IspL2.exists_tower_dev <;> assumption

end
