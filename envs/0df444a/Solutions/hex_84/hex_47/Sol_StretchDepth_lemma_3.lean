-- Prove2me | solution 1 for StretchDepth.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:07:15.963154+00:00
-- url     : https://prove2.me/submissions/f3f6a92d-ca25-4c37-b844-af39fcc74c1d

import Definitions.hex_5d.hex_f9.Def_StretchDepth_IsPRGReduction

namespace L3
open StretchDepth QAlgorithms

def tbind {ι κ α β : Type*} : DecisionTree ι κ α → (α → DecisionTree ι κ β) → DecisionTree ι κ β
  | .leaf a, k => k a
  | .node i next, k => .node i (fun c => tbind (next c) k)

theorem eval_tbind {ι κ α β : Type*} (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β)
    (x : ι → κ) : (tbind t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih => exact ih (x i)

theorem queries_tbind {ι κ α β : Type*} (t : DecisionTree ι κ α) (k : α → DecisionTree ι κ β)
    (x : ι → κ) : (tbind t k).queries x = t.queries x + (k (t.eval x)).queries x := by
  induction t with
  | leaf a => simp [tbind, DecisionTree.queries, DecisionTree.eval]
  | node i next ih =>
    simp only [tbind, DecisionTree.queries, DecisionTree.eval, ih]; omega

theorem oracle_inl {n N M : ℕ} (G : Bits n → Bits N) (T : Bits M → Bool) (w : Bits n) :
    oracle G T (Sum.inl w) = Sum.inl (G w) := rfl

/-- Query `G` at `w` and continue with the answer. -/
def gQuery {n N M : ℕ} (w : Bits n) (k : Bits N → QProc n N M) : QProc n N M :=
  .node (Sum.inl w) (fun a => match a with
    | Sum.inl g => k g
    | Sum.inr _ => .leaf false)

/-- The procedure `R̃`: with the coin `b`, either `[R(z) = R(G(w))]` or `[R(z) ≠ R(u)]`. -/
def comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N) (f1 f2 : Bits N → QProc n N M) :
    Bits N → QProc n N M :=
  fun z => tbind (f1 z) (fun c1 =>
    if b then gQuery w (fun g => tbind (f2 g) (fun c2 => .leaf (c1 == c2)))
    else tbind (f2 u) (fun c3 => .leaf (c1 != c3)))

theorem eval_comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N) (f1 f2 : Bits N → QProc n N M)
    (G : Bits n → Bits N) (T : Bits M → Bool) (z : Bits N) :
    (comb b w u f1 f2 z).eval (oracle G T) =
      if b then ((f1 z).eval (oracle G T) == (f2 (G w)).eval (oracle G T))
      else ((f1 z).eval (oracle G T) != (f2 u).eval (oracle G T)) := by
  unfold comb
  rw [eval_tbind]
  cases b
  · simp [eval_tbind, DecisionTree.eval]
  · simp [gQuery, eval_tbind, DecisionTree.eval, oracle_inl]

theorem queries_comb {n N M : ℕ} (b : Bool) (w : Bits n) (u : Bits N)
    (f1 f2 : Bits N → QProc n N M) (G : Bits n → Bits N) (T : Bits M → Bool) (z : Bits N)
    (q : ℕ) (h1 : ∀ z, (f1 z).queries (oracle G T) ≤ q)
    (h2 : ∀ z, (f2 z).queries (oracle G T) ≤ q) :
    (comb b w u f1 f2 z).queries (oracle G T) ≤ 3 * q + 1 := by
  unfold comb
  rw [queries_tbind]
  have a1 := h1 z
  cases b
  · simp only [Bool.false_eq_true, if_false, queries_tbind, DecisionTree.queries]
    have := h2 u; omega
  · simp only [if_true, gQuery, DecisionTree.queries, oracle_inl, queries_tbind]
    have := h2 (G w); omega

noncomputable def Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) : PMF (Bits N → QProc n N M) :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (PMF.uniformOfFintype (Bits n)).bind fun w =>
      (PMF.uniformOfFintype (Bits N)).bind fun u =>
        R.bind fun f1 => R.bind fun f2 => PMF.pure (comb b w u f1 f2)

theorem within_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (q : ℕ) (hq : WithinQueries R q) :
    WithinQueries (Rt R) (3 * q + 1) := by
  intro f hf z G T
  simp only [Rt, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hf
  obtain ⟨b, -, w, -, u, -, f1, hf1, f2, hf2, rfl⟩ := hf
  exact queries_comb b w u f1 f2 G T z q (fun z => hq f1 hf1 z G T) (fun z => hq f2 hf2 z G T)

theorem bool_false (P : PMF Bool) : (P false).toReal = 1 - (P true).toReal := by
  have h := P.tsum_coe
  rw [tsum_fintype (L := .unconditional _), Fintype.sum_bool] at h
  have ht := P.apply_ne_top true
  have hf := P.apply_ne_top false
  have : (P true).toReal + (P false).toReal = 1 := by
    rw [← ENNReal.toReal_add ht hf, h, ENNReal.toReal_one]
  linarith

theorem bind_unif {α : Type*} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((PMF.uniformOfFintype α).bind f) true).toReal =
      (∑ a, (f a true).toReal) / Fintype.card α := by
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · intro a _
    exact ENNReal.mul_ne_top (by simp [PMF.uniformOfFintype_apply]) (PMF.apply_ne_top _ _)

theorem pair_toReal (P Q : PMF Bool) (op : Bool → Bool → Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (op c1 c2)) true).toReal =
      ∑ c1 : Bool, ∑ c2 : Bool,
        (P c1).toReal * ((Q c2).toReal * (if op c1 c2 = true then (1 : ℝ) else 0)) := by
  rw [PMF.bind_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype (L := .unconditional _),
      ENNReal.toReal_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      rw [ENNReal.toReal_mul, PMF.pure_apply]
      by_cases h : op c1 c2 = true
      · rw [if_pos h.symm, if_pos h]; simp
      · rw [if_neg (Ne.symm h), if_neg h]; simp
    · intro c2 _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro c1 _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem eq_toReal (P Q : PMF Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (c1 == c2)) true).toReal =
      (P true).toReal * (Q true).toReal + (1 - (P true).toReal) * (1 - (Q true).toReal) := by
  rw [pair_toReal, ← bool_false P, ← bool_false Q]
  simp

theorem ne_toReal (P Q : PMF Bool) :
    ((P.bind fun c1 => Q.bind fun c2 => PMF.pure (c1 != c2)) true).toReal =
      (P true).toReal * (1 - (Q true).toReal) + (1 - (P true).toReal) * (Q true).toReal := by
  rw [pair_toReal, ← bool_false P, ← bool_false Q]
  simp

theorem bind_bind_map {α : Type*} (R : PMF α) (e1 e2 : α → Bool) (op : Bool → Bool → Bool) :
    (R.bind fun f1 => R.bind fun f2 => PMF.pure (op (e1 f1) (e2 f2))) =
      (R.map e1).bind fun c1 => (R.map e2).bind fun c2 => PMF.pure (op c1 c2) := by
  rw [PMF.bind_map]
  congr 1
  funext f1
  rw [Function.comp_apply, PMF.bind_map]
  rfl

theorem inner_eq {α : Type*} (R : PMF α) (e1 e2 : α → Bool) :
    ((R.bind fun f1 => R.bind fun f2 => PMF.pure (e1 f1 == e2 f2)) true).toReal =
      ((R.map e1) true).toReal * ((R.map e2) true).toReal +
        (1 - ((R.map e1) true).toReal) * (1 - ((R.map e2) true).toReal) := by
  rw [bind_bind_map R e1 e2 (fun a b => a == b), eq_toReal]

theorem inner_ne {α : Type*} (R : PMF α) (e1 e2 : α → Bool) :
    ((R.bind fun f1 => R.bind fun f2 => PMF.pure (e1 f1 != e2 f2)) true).toReal =
      ((R.map e1) true).toReal * (1 - ((R.map e2) true).toReal) +
        (1 - ((R.map e1) true).toReal) * ((R.map e2) true).toReal := by
  rw [bind_bind_map R e1 e2 (fun a b => a != b), ne_toReal]

theorem accept_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) (z : Bits N) :
    acceptProb (Rt R) G T z =
      ((∑ w : Bits n, (acceptProb R G T z * acceptProb R G T (G w) +
          (1 - acceptProb R G T z) * (1 - acceptProb R G T (G w)))) / 2 ^ n +
        (∑ u : Bits N, (acceptProb R G T z * (1 - acceptProb R G T u) +
          (1 - acceptProb R G T z) * acceptProb R G T u)) / 2 ^ N) / 2 := by
  unfold acceptProb
  simp only [Rt, PMF.map_bind, PMF.pure_map, eval_comb]
  simp only [bind_unif, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  simp only [inner_eq, inner_ne]
  have hn : ((Fintype.card (Bits n) : ℕ) : ℝ) = 2 ^ n := by simp [Bits]
  have hN : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, hN, Fintype.card_bool]
  have e1 : ∀ x : ℝ, (2 : ℝ) ^ N * x / 2 ^ N = x := fun x => by field_simp
  have e2 : ∀ x : ℝ, (2 : ℝ) ^ n * x / 2 ^ n = x := fun x => by field_simp
  simp only [e1, e2, Nat.cast_ofNat]

theorem sum_affine {ι : Type*} [Fintype ι] (c d : ℝ) (x : ι → ℝ) :
    ∑ i, (c + d * x i) = (Fintype.card ι : ℝ) * c + d * ∑ i, x i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem sum_affine' {ι : Type*} [Fintype ι] (c d : ℝ) (x : ι → ℝ) :
    ∑ i, (c + x i * d) = (Fintype.card ι : ℝ) * c + d * ∑ i, x i := by
  rw [← sum_affine]; exact Finset.sum_congr rfl fun i _ => by ring

theorem card_bits_real (k : ℕ) : ((Fintype.card (Bits k) : ℕ) : ℝ) = 2 ^ k := by simp [Bits]

theorem acc_affine {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) (z : Bits N) :
    acceptProb (Rt R) G T z =
      (1 - (∑ w : Bits n, acceptProb R G T (G w)) / 2 ^ n +
          (∑ u : Bits N, acceptProb R G T u) / 2 ^ N) / 2 +
        acceptProb R G T z * ((∑ w : Bits n, acceptProb R G T (G w)) / 2 ^ n -
          (∑ u : Bits N, acceptProb R G T u) / 2 ^ N) := by
  rw [accept_Rt]
  have h1 : ∑ w : Bits n, (acceptProb R G T z * acceptProb R G T (G w) +
      (1 - acceptProb R G T z) * (1 - acceptProb R G T (G w))) =
      ∑ w : Bits n, ((1 - acceptProb R G T z) +
        (2 * acceptProb R G T z - 1) * acceptProb R G T (G w)) :=
    Finset.sum_congr rfl fun w _ => by ring
  have h2 : ∑ u : Bits N, (acceptProb R G T z * (1 - acceptProb R G T u) +
      (1 - acceptProb R G T z) * acceptProb R G T u) =
      ∑ u : Bits N, (acceptProb R G T z +
        (1 - 2 * acceptProb R G T z) * acceptProb R G T u) :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2, sum_affine, sum_affine, card_bits_real, card_bits_real]
  field_simp
  ring

theorem SAdv_Rt {n N M : ℕ} (R : PMF (Bits N → QProc n N M)) (G : Bits n → Bits N)
    (T : Bits M → Bool) : SAdv (Rt R) G T = SAdv R G T ^ 2 := by
  unfold SAdv
  simp only [acc_affine]
  rw [sum_affine', sum_affine', card_bits_real, card_bits_real]
  field_simp
  ring

end L3

open StretchDepth L3 in
theorem solution {n N m M : ℕ} (hN : n < N) (hM : m < M) (γ ε : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (H : Bits m → RoundTree n N M)
    (R : PMF (Bits N → QProc n N M))
    (hR : ∀ (G : Bits n → Bits N) (T : Bits M → Bool), γ ≤ advH H G T → ε ≤ |SAdv R G T|) :
    ∃ Rt : PMF (Bits N → QProc n N M),
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), 0 ≤ SAdv Rt G T) ∧
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), γ ≤ advH H G T → ε ^ 2 ≤ SAdv Rt G T) ∧
      ∀ q : ℕ, WithinQueries R q → WithinQueries Rt (3 * q + 1) := by
  refine ⟨Rt R, fun G T => ?_, fun G T h => ?_, fun q hq => within_Rt R q hq⟩
  · rw [SAdv_Rt]; positivity
  · rw [SAdv_Rt, ← sq_abs (SAdv R G T)]
    exact pow_le_pow_left₀ hε0.le (hR G T h) 2
