-- Prove2me | solution 1 for BPQMLDPC.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:20:28.41905+00:00
-- url     : https://prove2.me/submissions/9f7bd51d-b972-496c-9513-5a8a7357e569

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7
import Theorems.hex_a6.hex_7e.Thm_QaryBPQM_lemma_9
import Theorems.hex_0c.hex_2e.Thm_QaryBPQM_lemma_19
import Theorems.hex_89.hex_f2.Thm_QaryBPQM_heralded_fidelity
import Theorems.hex_3f.hex_2c.Thm_BPQMLDPC_lemma_10
import Theorems.hex_f8.hex_88.Thm_BPQMLDPC_eq_10

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology MatrixOrder ComplexConjugate InnerProductSpace

namespace L18

lemma rou_zero (q : ℕ) [NeZero q] : rou q 0 = 1 := by simp [rou]

lemma char_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) (i : ZMod q) (hi : i ≠ 0) :
    ∑ j : ZMod q, rou q (-(i * j)) = 0 := by
  let G : Matrix (ZMod q) (ZMod q) ℂ := fun _ b => if b = 0 then 1 else 0
  have hE : ∀ j, eigenList G j = 1 := by
    intro j
    unfold eigenList
    rw [Finset.sum_eq_single 0]
    · simp [G, rou_zero]
    · intro b _ hb; simp [G, hb]
    · simp
  have h := lemma_19 hq G i
  simp only [hE, one_mul] at h
  have h0 : G 0 i = 0 := by simp [G, hi]
  rw [h0] at h
  have hq0 : (1 / (q : ℂ)) ≠ 0 := by
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    simpa using this
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact absurd h1 hq0
  · exact h1

lemma rou_add (q : ℕ) [NeZero q] (x y : ZMod q) : rou q x * rou q y = rou q (x + y) := by
  unfold rou
  rw [← Complex.exp_add]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hv : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
  have hd := Nat.mod_add_div (x.val + y.val) q
  set k := (x.val + y.val) / q
  have h' : ((x.val : ℕ) : ℂ) + ((y.val : ℕ) : ℂ) =
      (((x.val + y.val) % q : ℕ) : ℂ) + (q : ℂ) * (k : ℂ) := by exact_mod_cast hd.symm
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℕ) : ℂ) / (q : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((y.val : ℕ) : ℂ) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((x + y).val : ℕ) : ℂ) / (q : ℂ) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℕ) : ℂ) / (q : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((y.val : ℕ) : ℂ) / (q : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) * (((x.val : ℕ) : ℂ) + ((y.val : ℕ) : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) *
          ((((x.val + y.val) % q : ℕ) : ℂ) + (q : ℂ) * (k : ℂ)) := by rw [h']
      _ = _ := by rw [hv]; field_simp
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma gamma_apply {q : ℕ} [NeZero q] (hq : 2 ≤ q) (j a : ZMod q) :
    gammaVec q j a = if a = j then 1 else 0 := by
  simp only [gammaVec, fourierVec]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fourierFn]
  have hsq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; push_cast; rfl
  have hq0 : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < q))
    exact_mod_cast this.ne'
  have e : ∀ m : ZMod q, rou q (-(j * m)) / ((Real.sqrt q : ℝ) : ℂ) *
      (rou q (a * m) / ((Real.sqrt q : ℝ) : ℂ)) = (1 / (q : ℂ)) * rou q (-((j - a) * m)) := by
    intro m
    rw [div_mul_div_comm, rou_add, hsq]
    have : -(j * m) + a * m = -((j - a) * m) := by ring
    rw [this]; ring
  simp only [e]
  rw [← Finset.mul_sum]
  by_cases h : a = j
  · subst h
    simp only [sub_self, zero_mul, neg_zero, rou_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, if_true]
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp
  · rw [char_sum hq (j - a) (sub_ne_zero.2 (Ne.symm h)), mul_zero, if_neg h]

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {κ₁ : Type} [Fintype κ₁] [DecidableEq κ₁]

lemma pureDM_nonneg (v : EuclideanSpace ℂ ι) : 0 ≤ pureDM v := by
  apply Matrix.nonneg_iff_posSemidef.2
  have : pureDM v = Matrix.vecMulVec (fun a => v a) (star (fun a => v a)) := by
    ext a b; simp [pureDM, Matrix.vecMulVec_apply]
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma single_nonneg {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    0 ≤ (Matrix.single x x (1 : ℂ)) := by
  apply Matrix.nonneg_iff_posSemidef.2
  have : Matrix.single x x (1 : ℂ) = Matrix.vecMulVec (Pi.single x 1) (star (Pi.single x 1)) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases ha : a = x
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · have hb' : ¬ a = b := fun h => hb h.symm
        simp [hb, hb']
    · have ha' : ¬ x = a := fun h => ha h.symm
      simp [ha, ha']
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma herald_nonneg {q : ℕ} {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ψ : X → ZMod q → EuclideanSpace ℂ κ₁) (j : ZMod q) :
    0 ≤ heraldOut p ψ j := by
  simp only [heraldOut]
  apply Matrix.nonneg_iff_posSemidef.2
  apply Matrix.posSemidef_sum
  intro x _
  have h1 := (Matrix.nonneg_iff_posSemidef.1 (pureDM_nonneg (ψ x j))).kronecker
    (Matrix.nonneg_iff_posSemidef.1 (single_nonneg x))
  have hpx : (0 : ℂ) ≤ ((p x : ℝ) : ℂ) := by exact_mod_cast hp x
  exact h1.smul hpx


lemma herm_of_nonneg {A : Matrix ι ι ℂ} (h : 0 ≤ A) : Aᴴ = A :=
  (Matrix.nonneg_iff_posSemidef.1 h).1

lemma pgmProj_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q) (j : ZMod q) :
    pgmProj q j = Matrix.single j j (1 : ℂ) := by
  ext a b
  simp only [pgmProj, pureDM, gamma_apply hq, Matrix.single_apply]
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · have hb' : ¬ a = b := fun h => hb h.symm
      simp [hb, hb']
  · have ha' : ¬ j = a := fun h => ha h.symm
    simp [ha, ha']

lemma pgmHerald_povm {q : ℕ} [NeZero q] (hq : 2 ≤ q) (X : Type) [Fintype X] [DecidableEq X] :
    IsPOVMq (pgmHerald q X) := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [pgmHerald, pgmProj_eq hq]
    exact (Matrix.nonneg_iff_posSemidef.1 (single_nonneg j)).kronecker Matrix.PosSemidef.one
  · ext ⟨a, x⟩ ⟨b, y⟩
    simp only [pgmHerald, pgmProj_eq hq, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc, Ne.symm hc]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hab]
      · intro c _
        by_cases hc : c = a
        · subst hc; simp [hab]
        · simp [hc]

lemma trace_psd_nonneg (A B : Matrix ι ι ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have e : (A * (star C * C)).trace = (C * A * Cᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  have h := ((Matrix.nonneg_iff_posSemidef.1 hA).mul_mul_conjTranspose_same C).trace_nonneg
  exact (Complex.nonneg_iff.1 h).1

lemma povm_sub_nonneg {q : ℕ} [NeZero q] (N : ZMod q → Matrix ι ι ℂ) (hN : IsPOVMq N) (j : ZMod q) :
    0 ≤ 1 - N j := by
  have : 1 - N j = ∑ k ∈ Finset.univ.erase j, N k := by
    rw [← hN.2, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  rw [this]
  exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_sum _ (fun k _ => hN.1 k))

lemma succProb_le {q : ℕ} [NeZero q] (N W : ZMod q → Matrix ι ι ℂ) (hN : IsPOVMq N)
    (hW : ∀ j, 0 ≤ W j) : succProb N W ≤ (1 / (q : ℝ)) * ∑ j, (W j).trace.re := by
  unfold succProb
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  have h := trace_psd_nonneg (1 - N j) (W j) (povm_sub_nonneg N hN j) (hW j)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

lemma povm_triv {q : ℕ} [NeZero q] : IsPOVMq (fun j : ZMod q => if j = 0 then (1 : Matrix ι ι ℂ) else 0) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · simp only [hj, if_true]; exact Matrix.PosSemidef.one
    · simp only [hj, if_false]; exact Matrix.PosSemidef.zero
  · rw [Finset.sum_ite_eq']; simp

lemma bdd_succ {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (hW : ∀ j, 0 ≤ W j) :
    BddAbove (Set.range fun N : {N : ZMod q → Matrix ι ι ℂ // IsPOVMq N} => succProb N.1 W) := by
  refine ⟨(1 / (q : ℝ)) * ∑ j, (W j).trace.re, ?_⟩
  rintro _ ⟨⟨N, hN⟩, rfl⟩
  exact succProb_le N W hN hW

lemma le_optSucc {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (hW : ∀ j, 0 ≤ W j)
    (N : ZMod q → Matrix ι ι ℂ) (hN : IsPOVMq N) : succProb N W ≤ optSucc W :=
  le_csSup (bdd_succ W hW) ⟨⟨N, hN⟩, rfl⟩

lemma optSucc_le {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (c : ℝ)
    (h : ∀ N : ZMod q → Matrix ι ι ℂ, IsPOVMq N → succProb N W ≤ c) : optSucc W ≤ c := by
  apply csSup_le
  · exact ⟨_, ⟨⟨_, povm_triv⟩, rfl⟩⟩
  · rintro _ ⟨⟨N, hN⟩, rfl⟩
    exact h N hN

section transport

variable {α : Type} [Fintype α] [DecidableEq α]

lemma proj_compl_nonneg (P : Matrix ι ι ℂ) (hPh : Pᴴ = P) (hPP : P * P = P) : 0 ≤ 1 - P := by
  have e : 1 - P = (1 - P)ᴴ * (1 - P) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  rw [e]
  exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self _)

lemma transported_povm {q : ℕ} [NeZero q] (V : Matrix ι' α ℂ) (hV : V * Vᴴ * V = V)
    (N : ZMod q → Matrix α α ℂ) (hN : IsPOVMq N) :
    IsPOVMq (fun j => V * N j * Vᴴ + if j = 0 then 1 - V * Vᴴ else 0) := by
  have hPh : (V * Vᴴ)ᴴ = V * Vᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    rw [← Matrix.mul_assoc, hV]
  refine ⟨fun j => ?_, ?_⟩
  · apply Matrix.PosSemidef.add ((hN.1 j).mul_mul_conjTranspose_same V)
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact Matrix.nonneg_iff_posSemidef.1 (proj_compl_nonneg _ hPh hPP)
    · simp only [hj, if_false]; exact Matrix.PosSemidef.zero
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN.2, Matrix.mul_one]
    abel

lemma pullback_povm {q : ℕ} [NeZero q] (V : Matrix ι' α ℂ) (hV : V * Vᴴ * V = V)
    (N : ZMod q → Matrix ι' ι' ℂ) (hN : IsPOVMq N) :
    IsPOVMq (fun j => Vᴴ * N j * V + if j = 0 then 1 - Vᴴ * V else 0) := by
  have hPh : (Vᴴ * V)ᴴ = Vᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    calc (Vᴴ * V) * (Vᴴ * V) = Vᴴ * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hV]
  refine ⟨fun j => ?_, ?_⟩
  · apply Matrix.PosSemidef.add ((hN.1 j).conjTranspose_mul_mul_same V)
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact Matrix.nonneg_iff_posSemidef.1 (proj_compl_nonneg _ hPh hPP)
    · simp only [hj, if_false]; exact Matrix.PosSemidef.zero
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN.2, Matrix.mul_one]
    abel

lemma succ_transport {q : ℕ} [NeZero q] (V : Matrix ι' α ℂ) (hV : V * Vᴴ * V = V)
    (W : ZMod q → Matrix α α ℂ) (hsupp : ∀ j, Vᴴ * V * W j = W j) (hWh : ∀ j, (W j)ᴴ = W j)
    (N : ZMod q → Matrix α α ℂ) :
    succProb (fun j => V * N j * Vᴴ + if j = 0 then 1 - V * Vᴴ else 0) (fun j => V * W j * Vᴴ) =
      succProb N W := by
  unfold succProb
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hWP : W j * (Vᴴ * V) = W j := by
    have := congrArg Matrix.conjTranspose (hsupp j)
    rwa [Matrix.conjTranspose_mul, hWh, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at this
  have h1 : (V * N j * Vᴴ * (V * W j * Vᴴ)).trace = (N j * W j).trace := by
    have e1 : V * N j * Vᴴ * (V * W j * Vᴴ) = V * (N j * W j * Vᴴ) := by
      calc V * N j * Vᴴ * (V * W j * Vᴴ) = V * (N j * ((Vᴴ * V) * W j) * Vᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = V * (N j * W j * Vᴴ) := by rw [hsupp]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hWP]
  have h2 : ((if j = 0 then 1 - V * Vᴴ else 0) * (V * W j * Vᴴ)).trace = 0 := by
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      have : (1 - V * Vᴴ) * (V * W 0 * Vᴴ) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        calc V * W 0 * Vᴴ - V * Vᴴ * (V * W 0 * Vᴴ) = V * W 0 * Vᴴ - (V * Vᴴ * V) * W 0 * Vᴴ := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hV, sub_self]
      rw [this, Matrix.trace_zero]
    · rw [if_neg hj, Matrix.zero_mul, Matrix.trace_zero]
  rw [Matrix.add_mul, Matrix.trace_add, h1, h2, add_zero]

lemma succ_pullback {q : ℕ} [NeZero q] (V : Matrix ι' α ℂ) (hV : V * Vᴴ * V = V)
    (W : ZMod q → Matrix α α ℂ) (hsupp : ∀ j, Vᴴ * V * W j = W j)
    (N : ZMod q → Matrix ι' ι' ℂ) :
    succProb (fun j => Vᴴ * N j * V + if j = 0 then 1 - Vᴴ * V else 0) W =
      succProb N (fun j => V * W j * Vᴴ) := by
  unfold succProb
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (Vᴴ * N j * V * W j).trace = (N j * (V * W j * Vᴴ)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : ((if j = 0 then 1 - Vᴴ * V else 0) * W j).trace = 0 := by
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, Matrix.sub_mul, Matrix.one_mul, hsupp, sub_self, Matrix.trace_zero]
    · rw [if_neg hj, Matrix.zero_mul, Matrix.trace_zero]
  simp only
  rw [Matrix.add_mul, Matrix.trace_add, h1, h2, add_zero]

end transport

end L18

/-- arXiv:2609.05857v2, Lemma 18, p. 12: for a heralded mixture in the canonical form of
Definition 17, `W_H(j) = Σ_x p_x |ψ^{λ_x}_j⟩⟨ψ^{λ_x}_j| ⊗ |x⟩⟨x|` (canonical states of Eq. (2),
finite herald alphabet `X`), with uniform input:
(a) the measurement `{Π_j ⊗ I}` is optimal (it is a POVM and no POVM has larger success probability);
(b) `Perr(W_H) = Σ_x p_x Perr(W_x)` (Eq. (9));
(c) `F(W_H)²/4 ≤ Perr(W_H) ≤ (q − 1)F(W_H)`;
(d) for an isometric realization `W'_H(j) = V W_H(j) V†`, the measurement `{V(Π_j ⊗ I)V†}` (completed
off the support of `W'_H`) is optimal for `W'_H`. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (lam : X → ZMod q → ℝ) (hp : IsProbVec p) (hlam : ∀ x, IsEigenListVec (lam x)) :
    (IsPOVMq (pgmHerald q X) ∧
      ∀ N : ZMod q → Matrix (ZMod q × X) (ZMod q × X) ℂ, IsPOVMq N →
        succProb N (canonHerald p lam) ≤ succProb (pgmHerald q X) (canonHerald p lam)) ∧
    optErr (canonHerald p lam) = ∑ x, p x * pgmErr (pureChan (canonState (lam x))) ∧
    (chanFid (canonHerald p lam) ^ 2 / 4 ≤ optErr (canonHerald p lam) ∧
      optErr (canonHerald p lam) ≤ ((q : ℝ) - 1) * chanFid (canonHerald p lam)) ∧
    ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'] (V : Matrix ι' (ZMod q × X) ℂ),
      V * Vᴴ * V = V → (∀ j, Vᴴ * V * canonHerald p lam j = canonHerald p lam j) →
        IsPOVMq (pgmTransported V) ∧
          succProb (pgmTransported V) (fun j => V * canonHerald p lam j * Vᴴ) =
            optSucc (fun j => V * canonHerald p lam j * Vᴴ) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h7 : ∀ x, IsSymPSC (canonState (lam x)) ∧ HasEigenList (canonState (lam x)) (lam x) :=
    fun x => (lemma_7 hq2).1 (lam x) (hlam x)
  have hHS : IsHeraldedSymMix p (fun x => canonState (lam x)) := ⟨hp, fun x => (h7 x).1⟩
  have hpos : ∀ j, 0 ≤ canonHerald p lam j := L18.herald_nonneg p hp.1 _
  have hherm : ∀ j, (canonHerald p lam j)ᴴ = canonHerald p lam j :=
    fun j => L18.herm_of_nonneg (hpos j)
  have e10 := fun j => eq_10 hq p lam hp hlam j
  have hsucc : succProb (pgmHerald q X) (canonHerald p lam) = optSucc (canonHerald p lam) := by
    unfold succProb
    have : ∀ j, (pgmHerald q X j * canonHerald p lam j).trace.re = 1 - optErr (canonHerald p lam) :=
      fun j => by linarith [(e10 j).2]
    simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold optErr
    field_simp
    ring
  have hpovm := L18.pgmHerald_povm hq2 X
  -- part (b)
  have hpgm : ∀ x, pgmErr (pureChan (canonState (lam x))) =
      1 - ((1 / (q : ℝ)) * ∑ m : ZMod q, Real.sqrt (lam x m)) ^ 2 :=
    fun x => lemma_9 hq2 (canonState (lam x)) (lam x) (h7 x).1 (h7 x).2
  have hb : optErr (canonHerald p lam) = ∑ x, p x * pgmErr (pureChan (canonState (lam x))) := by
    rw [← (e10 0).2, (e10 0).1]
    apply Finset.sum_congr rfl
    intro x _
    rw [hpgm x]
  -- part (c)
  have hF : chanFid (canonHerald p lam) = ∑ x, p x * chanFid (pureChan (canonState (lam x))) :=
    heralded_fidelity hq2 p _ hHS
  have h10 := fun x => BPQMLDPC.lemma_10 hq (canonState (lam x)) (h7 x).1
  have hc1 : optErr (canonHerald p lam) ≤ ((q : ℝ) - 1) * chanFid (canonHerald p lam) := by
    rw [hb, hF, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have := ((h10 x).2).trans (min_le_left _ _)
    nlinarith [hp.1 x]
  have hc2 : chanFid (canonHerald p lam) ^ 2 / 4 ≤ optErr (canonHerald p lam) := by
    rw [hb, hF]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (p x))
      (fun x => Real.sqrt (p x) * chanFid (pureChan (canonState (lam x))))
    have e1 : ∀ x, Real.sqrt (p x) * (Real.sqrt (p x) * chanFid (pureChan (canonState (lam x)))) =
        p x * chanFid (pureChan (canonState (lam x))) := by
      intro x; rw [← mul_assoc, Real.mul_self_sqrt (hp.1 x)]
    have e2 : ∀ x, Real.sqrt (p x) ^ 2 = p x := fun x => Real.sq_sqrt (hp.1 x)
    have e3 : ∀ x, (Real.sqrt (p x) * chanFid (pureChan (canonState (lam x)))) ^ 2 =
        p x * chanFid (pureChan (canonState (lam x))) ^ 2 := by
      intro x; rw [mul_pow, e2]
    simp only [e1, e2, e3, hp.2, one_mul] at hCS
    have h4 : ∑ x, p x * chanFid (pureChan (canonState (lam x))) ^ 2 ≤
        ∑ x, p x * (4 * pgmErr (pureChan (canonState (lam x)))) := by
      apply Finset.sum_le_sum
      intro x _
      have := (h10 x).1
      nlinarith [hp.1 x]
    have e4 : ∑ x, p x * (4 * pgmErr (pureChan (canonState (lam x)))) =
        4 * ∑ x, p x * pgmErr (pureChan (canonState (lam x))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [e4] at h4
    nlinarith
  refine ⟨⟨hpovm, fun N hN => (L18.le_optSucc _ hpos N hN).trans hsucc.symm.le⟩, hb, ⟨hc2, hc1⟩, ?_⟩
  intro ι' _ _ V hV hsupp
  have hT := L18.transported_povm V hV (pgmHerald q X) hpovm
  refine ⟨hT, ?_⟩
  have hst : succProb (pgmTransported V) (fun j => V * canonHerald p lam j * Vᴴ) =
      succProb (pgmHerald q X) (canonHerald p lam) :=
    L18.succ_transport V hV _ hsupp hherm _
  have hposV : ∀ j, 0 ≤ V * canonHerald p lam j * Vᴴ := fun j =>
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 (hpos j)).mul_mul_conjTranspose_same V)
  apply le_antisymm
  · exact L18.le_optSucc _ hposV _ hT
  · apply L18.optSucc_le
    intro N' hN'
    rw [← L18.succ_pullback V hV _ hsupp N', hst, hsucc]
    exact L18.le_optSucc _ hpos _ (L18.pullback_povm V hV N' hN')
