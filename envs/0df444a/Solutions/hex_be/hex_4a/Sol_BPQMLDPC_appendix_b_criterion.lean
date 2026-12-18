-- Prove2me | solution 1 for BPQMLDPC.appendix_b_criterion
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:55:43.633471+00:00
-- url     : https://prove2.me/submissions/8596e2b7-28a7-407e-b230-c3df81d566ca

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Theorems.hex_a8.hex_82.Thm_QaryBPQM_lemma_25
import Theorems.hex_c3.hex_07.Thm_BPQMLDPC_lemma_16
import Theorems.hex_41.hex_16.Thm_BPQMLDPC_lemma_24
import Theorems.hex_f8.hex_88.Thm_BPQMLDPC_eq_10
import Theorems.hex_9f.hex_6c.Thm_BPQMLDPC_lemma_18
import Theorems.hex_4f.hex_93.Thm_BPQMLDPC_lemma_25
import Theorems.hex_3f.hex_2c.Thm_BPQMLDPC_lemma_10
import Theorems.hex_89.hex_f2.Thm_QaryBPQM_heralded_fidelity
import Theorems.hex_a6.hex_7e.Thm_QaryBPQM_lemma_9
import Theorems.hex_c4.hex_1f.Thm_QaryBPQM_lemma_7
import Theorems.hex_10.hex_e3.Thm_QaryBPQM_lemma_8
import Theorems.hex_c9.hex_8f.Thm_QaryBPQM_lemma_12
import Theorems.hex_bf.hex_18.Thm_QaryBPQM_lemma_13
import Theorems.hex_0c.hex_2e.Thm_QaryBPQM_lemma_19

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.deprecated false

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology MatrixOrder ComplexConjugate InnerProductSpace

namespace L10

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

lemma norm_rou (q : ℕ) [NeZero q] (k : ZMod q) : ‖rou q k‖ = 1 := by
  unfold rou
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma rou_neg (q : ℕ) [NeZero q] (k : ZMod q) : rou q (-k) = conj (rou q k) := by
  have h1 : rou q (-k) * rou q k = 1 := by
    unfold rou
    rw [← Complex.exp_add]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ZMod.neg_val, if_neg hk]
      have hlt : k.val < q := ZMod.val_lt k
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      have : 2 * (Real.pi : ℂ) * Complex.I * (((q - k.val : ℕ) : ℕ) : ℂ) / (q : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((k.val : ℕ) : ℂ) / (q : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
        rw [Nat.cast_sub hlt.le]
        field_simp
        ring
      rw [this, Complex.exp_two_pi_mul_I]
  have h2 : conj (rou q k) * rou q k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rou]
    simp
  have hne : rou q k ≠ 0 := by
    intro h; have := norm_rou q k; rw [h, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma eigen_real {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (m : ZMod q) :
    conj (eigenList (gram ψ) m) = eigenList (gram ψ) m := by
  unfold eigenList
  rw [map_sum]
  have hg : ∀ j, conj (gram ψ 0 j) = gram ψ 0 (-j) := by
    intro j
    have h1 : conj (gram ψ 0 j) = gram ψ j 0 := by
      simp only [gram]
      exact inner_conj_symm (ψ j) (ψ 0)
    rw [h1, hψ.2 j 0, zero_sub]
  have : ∀ j, conj (gram ψ 0 j * rou q (j * m)) = gram ψ 0 (-j) * rou q (-j * m) := by
    intro j
    rw [map_mul, hg, ← rou_neg, neg_mul]
  simp_rw [this]
  exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun j => by simp)

end L10

namespace L24

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma herm_of_nonneg {A : Matrix ι ι ℂ} (h : 0 ≤ A) : Aᴴ = A :=
  (Matrix.nonneg_iff_posSemidef.1 h).1

lemma proj_sqrt (P ρ : Matrix ι ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (hρ : 0 ≤ ρ)
    (hPρ : P * ρ = ρ) : P * CFC.sqrt ρ = CFC.sqrt ρ := by
  have hρH : ρᴴ = ρ := herm_of_nonneg hρ
  have hρP : ρ * P = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hP, hρH] at this
  have hcomm : Commute ρ P := by
    show ρ * P = P * ρ
    rw [hPρ, hρP]
  have hsc : Commute (CFC.sqrt ρ) P := hcomm.cfcₙ_nnreal NNReal.sqrt
  set s := CFC.sqrt ρ with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg ρ
  have hsH : sᴴ = s := herm_of_nonneg hs0
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]; abel
  have hX : ((1 - P) * s)ᴴ * ((1 - P) * s) = 0 := by
    rw [Matrix.conjTranspose_mul, hsH, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
    have hsc' : s * (1 - P) = (1 - P) * s := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hsc.eq]
    calc s * (1 - P) * ((1 - P) * s) = (1 - P) * s * ((1 - P) * s) := by rw [hsc']
      _ = (1 - P) * (s * (1 - P)) * s := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * ((1 - P) * s) * s := by rw [hsc']
      _ = ((1 - P) * (1 - P)) * (s * s) := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * ρ := by rw [hQQ, hss]
      _ = 0 := by rw [sub_mul, one_mul, hPρ, sub_self]
  have hX0 := Matrix.conjTranspose_mul_self_eq_zero.1 hX
  have : s - P * s = 0 := by rw [← hX0, sub_mul, one_mul]
  exact (sub_eq_zero.1 this).symm

lemma sqrt_conj (V : Matrix ι' ι ℂ) (hV : V * Vᴴ * V = V) (ρ : Matrix ι ι ℂ) (hρ : 0 ≤ ρ)
    (hPρ : Vᴴ * V * ρ = ρ) : CFC.sqrt (V * ρ * Vᴴ) = V * CFC.sqrt ρ * Vᴴ := by
  have hP : (Vᴴ * V)ᴴ = Vᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    calc (Vᴴ * V) * (Vᴴ * V) = Vᴴ * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hV]
  have hPs := proj_sqrt (Vᴴ * V) ρ hP hPP hρ hPρ
  have hs0 : 0 ≤ CFC.sqrt ρ := CFC.sqrt_nonneg ρ
  have hpos : 0 ≤ V * CFC.sqrt ρ * Vᴴ :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hs0).mul_mul_conjTranspose_same V)
  apply CFC.sqrt_unique _ hpos
  calc V * CFC.sqrt ρ * Vᴴ * (V * CFC.sqrt ρ * Vᴴ)
      = V * (CFC.sqrt ρ * (Vᴴ * V * CFC.sqrt ρ)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (CFC.sqrt ρ * CFC.sqrt ρ) * Vᴴ := by rw [hPs]
    _ = V * ρ * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ]

lemma rootFid_conj (V : Matrix ι' ι ℂ) (hV : V * Vᴴ * V = V) (ρ σ : Matrix ι ι ℂ) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hPρ : Vᴴ * V * ρ = ρ) (hPσ : Vᴴ * V * σ = σ) :
    rootFid (V * ρ * Vᴴ) (V * σ * Vᴴ) = rootFid ρ σ := by
  have hP : (Vᴴ * V)ᴴ = Vᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    calc (Vᴴ * V) * (Vᴴ * V) = Vᴴ * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hV]
  unfold rootFid
  rw [sqrt_conj V hV ρ hρ hPρ]
  set s := CFC.sqrt ρ with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg ρ
  have hsH : sᴴ = s := herm_of_nonneg hs0
  have hPs : Vᴴ * V * s = s := proj_sqrt (Vᴴ * V) ρ hP hPP hρ hPρ
  have hsP : s * (Vᴴ * V) = s := by
    have := congrArg Matrix.conjTranspose hPs
    rwa [Matrix.conjTranspose_mul, hP, hsH] at this
  have e : V * s * Vᴴ * (V * σ * Vᴴ) * (V * s * Vᴴ) = V * (s * σ * s) * Vᴴ := by
    calc V * s * Vᴴ * (V * σ * Vᴴ) * (V * s * Vᴴ)
        = V * ((s * (Vᴴ * V)) * σ * ((Vᴴ * V) * s)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (s * σ * s) * Vᴴ := by rw [hsP, hPs]
  rw [e]
  have hX0 : 0 ≤ s * σ * s := by
    have := (Matrix.nonneg_iff_posSemidef.1 hσ).conjTranspose_mul_mul_same s
    rw [hsH] at this
    exact Matrix.nonneg_iff_posSemidef.2 this
  have hPX : Vᴴ * V * (s * σ * s) = s * σ * s := by
    rw [← mul_assoc, ← mul_assoc, hPs]
  rw [sqrt_conj V hV _ hX0 hPX]
  have hPY := proj_sqrt (Vᴴ * V) (s * σ * s) hP hPP hX0 hPX
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPY]

/-- the channel fidelity is invariant under isometric equivalence -/
lemma chanFid_iso {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (W' : ZMod q → Matrix ι' ι' ℂ)
    (h : IsIsoEquiv W W') (hW0 : ∀ j, 0 ≤ W j) : chanFid W' = chanFid W := by
  obtain ⟨V, hV, hPW, hW'⟩ := h
  unfold chanFid
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro u' _
  rw [hW' u, hW' u']
  exact rootFid_conj V hV _ _ (hW0 u) (hW0 u') (hPW u) (hPW u')

/-- the channel fidelity is invariant under relabelling the inputs by a bijection -/
lemma chanFid_equiv {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (e : ZMod q ≃ ZMod q) :
    chanFid (fun l => W (e l)) = chanFid W := by
  unfold chanFid
  congr 1
  have h1 : ∀ (F : ZMod q → ZMod q → ℝ), ∑ u : ZMod q, ∑ u' ∈ Finset.univ.erase u, F u u' =
      ∑ u : ZMod q, ∑ u' : ZMod q, F u u' - ∑ u : ZMod q, F u u := by
    intro F
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ u)]
  rw [h1 (fun u u' => rootFid (W (e u)) (W (e u'))), h1 (fun u u' => rootFid (W u) (W u'))]
  congr 1
  · rw [← e.sum_comp (fun v => ∑ u' : ZMod q, rootFid (W v) (W u'))]
    apply Finset.sum_congr rfl
    intro u _
    exact e.sum_comp (fun v' => rootFid (W (e u)) (W v'))
  · exact e.sum_comp (fun v => rootFid (W v) (W v))

lemma chanFid_mul {q : ℕ} [NeZero q] (hq : q.Prime) (W : ZMod q → Matrix ι ι ℂ) (a : ZMod q)
    (ha : a ≠ 0) : chanFid (mulChan W a) = chanFid W := by
  haveI := Fact.mk hq
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  exact chanFid_equiv W (Equiv.mulLeft₀ a⁻¹ ha')

lemma iso_mul {q : ℕ} (H : ZMod q → Matrix ι ι ℂ) (W : ZMod q → Matrix ι' ι' ℂ)
    (h : IsIsoEquiv H W) (a : ZMod q) : IsIsoEquiv (mulChan H a) (mulChan W a) := by
  obtain ⟨V, hV, hP, hW⟩ := h
  exact ⟨V, hV, fun j => hP _, fun j => hW _⟩

variable {κ₁ κ₂ ι₁ ι₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

lemma kron_partial_iso (V₁ : Matrix ι₁ κ₁ ℂ) (V₂ : Matrix ι₂ κ₂ ℂ) (h₁ : V₁ * V₁ᴴ * V₁ = V₁)
    (h₂ : V₂ * V₂ᴴ * V₂ = V₂) : (V₁ ⊗ₖ V₂) * (V₁ ⊗ₖ V₂)ᴴ * (V₁ ⊗ₖ V₂) = V₁ ⊗ₖ V₂ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁, h₂]

lemma iso_bit {q : ℕ} (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ)
    (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : IsIsoEquiv H₁ W₁) (h₂ : IsIsoEquiv H₂ W₂) :
    IsIsoEquiv (bitComb H₁ H₂) (bitComb W₁ W₂) := by
  obtain ⟨V₁, hV₁, hP₁, hW₁⟩ := h₁
  obtain ⟨V₂, hV₂, hP₂, hW₂⟩ := h₂
  refine ⟨V₁ ⊗ₖ V₂, kron_partial_iso V₁ V₂ hV₁ hV₂, fun j => ?_, fun j => ?_⟩
  · simp only [bitComb]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hP₁, hP₂]
  · simp only [bitComb]
    rw [hW₁, hW₂, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]

lemma iso_check {q : ℕ} [NeZero q] (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ)
    (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : IsIsoEquiv H₁ W₁) (h₂ : IsIsoEquiv H₂ W₂) :
    IsIsoEquiv (checkComb H₁ H₂) (checkComb W₁ W₂) := by
  obtain ⟨V₁, hV₁, hP₁, hW₁⟩ := h₁
  obtain ⟨V₂, hV₂, hP₂, hW₂⟩ := h₂
  refine ⟨V₁ ⊗ₖ V₂, kron_partial_iso V₁ V₂ hV₁ hV₂, fun j => ?_, fun j => ?_⟩
  · simp only [checkComb]
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hP₁, hP₂]
  · simp only [checkComb]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [hW₁, hW₂, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]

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

lemma bit_nonneg {q : ℕ} (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ)
    (h₁ : ∀ j, 0 ≤ H₁ j) (h₂ : ∀ j, 0 ≤ H₂ j) (j : ZMod q) : 0 ≤ bitComb H₁ H₂ j := by
  simp only [bitComb]
  exact Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 (h₁ j)).kronecker
    (Matrix.nonneg_iff_posSemidef.1 (h₂ j)))

lemma check_nonneg {q : ℕ} [NeZero q] (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ)
    (h₁ : ∀ j, 0 ≤ H₁ j) (h₂ : ∀ j, 0 ≤ H₂ j) (j : ZMod q) : 0 ≤ checkComb H₁ H₂ j := by
  simp only [checkComb]
  apply Matrix.nonneg_iff_posSemidef.2
  have hq : (0 : ℂ) ≤ 1 / (q : ℂ) := by
    have e : (1 / (q : ℂ)) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Complex.zero_le_real.2 (by positivity)
  apply Matrix.PosSemidef.smul _ hq
  apply Matrix.posSemidef_sum
  intro u _
  exact (Matrix.nonneg_iff_posSemidef.1 (h₁ u)).kronecker (Matrix.nonneg_iff_posSemidef.1 (h₂ (u - j)))

end L24

namespace L25

open L24

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- the reindexing matrix of an equivalence -/
def RM (e : α ≃ β) : Matrix β α ℂ := fun b a => if a = e.symm b then 1 else 0

lemma RM_conj (e : α ≃ β) (M : Matrix α α ℂ) : RM e * M * (RM e)ᴴ = M.submatrix e.symm e.symm := by
  ext b b'
  simp only [Matrix.mul_apply, RM, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  simp [Finset.sum_ite_eq', ite_mul, mul_ite]

lemma RM_coiso (e : α ≃ β) : RM e * (RM e)ᴴ = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, RM, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases h : b = b'
  · subst h; simp
  · simp [h, Ne.symm h, e.symm.injective.ne h]

lemma RM_iso (e : α ≃ β) : (RM e)ᴴ * RM e = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, RM, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases h : a = a'
  · subst h
    rw [Finset.sum_eq_single (e a)]
    · simp
    · intro b _ hb
      have : a ≠ e.symm b := by intro h'; apply hb; rw [h', Equiv.apply_symm_apply]
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro b _
      by_cases h1 : a = e.symm b
      · have : a' ≠ e.symm b := by rw [← h1]; exact Ne.symm h
        simp [h1, this]
      · simp [h1]

lemma iso_of_coiso {q : ℕ} (A : ZMod q → Matrix α α ℂ) (B : ZMod q → Matrix β β ℂ)
    (V : Matrix β α ℂ) (hV : V * Vᴴ = 1) (hA : ∀ j, Vᴴ * V * A j = A j)
    (hB : ∀ j, B j = V * A j * Vᴴ) : IsIsoEquiv A B :=
  ⟨V, by rw [hV, Matrix.one_mul], hA, hB⟩

lemma iso_trans_coiso {q : ℕ} (A : ZMod q → Matrix α α ℂ) (B : ZMod q → Matrix β β ℂ)
    (C : ZMod q → Matrix γ γ ℂ) (V₁ : Matrix β α ℂ) (hV₁ : V₁ * V₁ᴴ = 1)
    (hA : ∀ j, V₁ᴴ * V₁ * A j = A j) (hB : ∀ j, B j = V₁ * A j * V₁ᴴ)
    (hAh : ∀ j, (A j)ᴴ = A j) (hBC : IsIsoEquiv B C) : IsIsoEquiv A C := by
  obtain ⟨V₂, hV₂, hPB, hC⟩ := hBC
  refine ⟨V₂ * V₁, ?_, fun j => ?_, fun j => ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc V₂ * V₁ * (V₁ᴴ * V₂ᴴ) * (V₂ * V₁) = V₂ * (V₁ * V₁ᴴ) * V₂ᴴ * V₂ * V₁ := by
          simp only [Matrix.mul_assoc]
      _ = V₂ * V₂ᴴ * V₂ * V₁ := by rw [hV₁, Matrix.mul_one]
      _ = V₂ * V₁ := by rw [hV₂]
  · -- (V₂V₁)ᴴ(V₂V₁) A = A
    have hAP : A j * (V₁ᴴ * V₁) = A j := by
      have := congrArg Matrix.conjTranspose (hA j)
      rwa [Matrix.conjTranspose_mul, hAh, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at this
    have h1 : V₂ᴴ * V₂ * (V₁ * A j) = V₁ * A j := by
      have h2 := hPB j
      rw [hB j] at h2
      have e1 : V₁ * A j * V₁ᴴ * V₁ = V₁ * A j := by
        rw [Matrix.mul_assoc (V₁ * A j), Matrix.mul_assoc V₁, hAP]
      calc V₂ᴴ * V₂ * (V₁ * A j) = V₂ᴴ * V₂ * (V₁ * A j * V₁ᴴ * V₁) := by rw [e1]
        _ = (V₂ᴴ * V₂ * (V₁ * A j * V₁ᴴ)) * V₁ := by simp only [Matrix.mul_assoc]
        _ = (V₁ * A j * V₁ᴴ) * V₁ := by rw [h2]
        _ = V₁ * A j := e1
    rw [Matrix.conjTranspose_mul]
    calc V₁ᴴ * V₂ᴴ * (V₂ * V₁) * A j = V₁ᴴ * (V₂ᴴ * V₂ * (V₁ * A j)) := by simp only [Matrix.mul_assoc]
      _ = V₁ᴴ * (V₁ * A j) := by rw [h1]
      _ = A j := by rw [← Matrix.mul_assoc, hA j]
  · rw [hC j, hB j, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

lemma iso_trans_isom {q : ℕ} (A : ZMod q → Matrix α α ℂ) (B : ZMod q → Matrix β β ℂ)
    (C : ZMod q → Matrix γ γ ℂ) (hAB : IsIsoEquiv A B) (V₂ : Matrix γ β ℂ) (hV₂ : V₂ᴴ * V₂ = 1)
    (hC : ∀ j, C j = V₂ * B j * V₂ᴴ) : IsIsoEquiv A C := by
  obtain ⟨V₁, hV₁, hPA, hB⟩ := hAB
  refine ⟨V₂ * V₁, ?_, fun j => ?_, fun j => ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc V₂ * V₁ * (V₁ᴴ * V₂ᴴ) * (V₂ * V₁) = V₂ * (V₁ * V₁ᴴ * (V₂ᴴ * V₂) * V₁) := by
          simp only [Matrix.mul_assoc]
      _ = V₂ * V₁ := by rw [hV₂, Matrix.mul_one, hV₁]
  · rw [Matrix.conjTranspose_mul]
    calc V₁ᴴ * V₂ᴴ * (V₂ * V₁) * A j = V₁ᴴ * (V₂ᴴ * V₂) * V₁ * A j := by simp only [Matrix.mul_assoc]
      _ = A j := by rw [hV₂, Matrix.mul_one, hPA]
  · rw [hC j, hB j, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

lemma inMq_reindex {q : ℕ} (W : ZMod q → Matrix α α ℂ) (e : α ≃ β) (h : InMq W) :
    InMq (fun l => (W l).submatrix e.symm e.symm) := by
  obtain ⟨κ, X, i1, i2, i3, i4, p, ψ, hH, hiso⟩ := h
  refine ⟨κ, X, i1, i2, i3, i4, p, ψ, hH, ?_⟩
  exact iso_trans_isom _ _ _ hiso (RM e) (RM_iso e) (fun j => (RM_conj e (W j)).symm)

lemma chanFid_reindex {q : ℕ} [NeZero q] (W : ZMod q → Matrix α α ℂ) (e : α ≃ β)
    (hW : ∀ j, 0 ≤ W j) : chanFid (fun l => (W l).submatrix e.symm e.symm) = chanFid W := by
  apply chanFid_iso W _ _ hW
  refine ⟨RM e, by rw [RM_coiso, Matrix.one_mul], fun j => by rw [RM_iso, Matrix.one_mul],
    fun j => (RM_conj e (W j)).symm⟩

lemma heraldOut_apply {q : ℕ} {κ X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ψ : X → ZMod q → EuclideanSpace ℂ κ) (j : ZMod q) (k k' : κ) (x x' : X) :
    heraldOut p ψ j (k, x) (k', x') =
      if x = x' then ((p x : ℝ) : ℂ) * (ψ x j k * conj (ψ x j k')) else 0 := by
  simp only [heraldOut, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, pureDM,
    Matrix.single_apply, smul_eq_mul]
  by_cases hx : x = x'
  · subst hx
    rw [if_pos rfl, Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h1 : y = x
    · subst h1; simp [hx]
    · simp [h1]

/-- real eigen list of a symmetric PSC -/
lemma exists_eigen {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] (ψ : ZMod q → EuclideanSpace ℂ κ)
    (hψ : IsSymPSC ψ) : HasEigenList ψ (fun m => (eigenList (gram ψ) m).re) := by
  intro m
  exact Complex.conj_eq_iff_re.1 (L10.eigen_real ψ hψ m)

lemma closure_mul {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (h : InMq W) (a : ZMod q) (ha : a ≠ 0) : InMq (mulChan W a) := by
  obtain ⟨κ, X, i1, i2, i3, i4, p, ψ, hH, hiso⟩ := h
  refine ⟨κ, X, i1, i2, i3, i4, p, fun x => mulState (ψ x) a,
    ⟨hH.1, fun x => (lemma_16 hq (ψ x) (hH.2 x) a ha).1⟩, ?_⟩
  exact iso_mul _ _ hiso a

lemma closure_bit {q : ℕ} [NeZero q] (hq : q.Prime) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : InMq W₁) (h₂ : InMq W₂) : InMq (bitComb W₁ W₂) := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨κ₁, X₁, _, _, _, _, p₁, ψ₁, hH₁, hiso₁⟩ := h₁
  obtain ⟨κ₂, X₂, _, _, _, _, p₂, ψ₂, hH₂, hiso₂⟩ := h₂
  let p' : X₁ × X₂ → ℝ := fun x => p₁ x.1 * p₂ x.2
  let ψ' : X₁ × X₂ → ZMod q → EuclideanSpace ℂ (κ₁ × κ₂) :=
    fun x u => tensorVec (ψ₁ x.1 u) (ψ₂ x.2 u)
  have hp' : IsProbVec p' := by
    refine ⟨fun x => mul_nonneg (hH₁.1.1 _) (hH₂.1.1 _), ?_⟩
    simp only [p']
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hH₁.1.2, hH₂.1.2, mul_one]
  have hψ' : ∀ x, IsSymPSC (ψ' x) := by
    intro x
    exact (lemma_13 hq2 (ψ₁ x.1) (ψ₂ x.2) _ _ (hH₁.2 x.1) (hH₂.2 x.2)
      (exists_eigen _ (hH₁.2 x.1)) (exists_eigen _ (hH₂.2 x.2))).2.1
  let e : (κ₁ × κ₂) × (X₁ × X₂) ≃ (κ₁ × X₁) × (κ₂ × X₂) := Equiv.prodProdProdComm κ₁ κ₂ X₁ X₂
  have hid : ∀ l, bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l =
      (heraldOut p' ψ' l).submatrix e.symm e.symm := by
    intro l
    ext ⟨⟨k₁, x₁⟩, ⟨k₂, x₂⟩⟩ ⟨⟨k₁', x₁'⟩, ⟨k₂', x₂'⟩⟩
    simp only [bitComb, Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
    have he : ∀ k₁ x₁ k₂ x₂, e.symm ((k₁, x₁), (k₂, x₂)) = ((k₁, k₂), (x₁, x₂)) := fun _ _ _ _ => rfl
    rw [he, he, heraldOut_apply, heraldOut_apply, heraldOut_apply]
    simp only [ψ', p', tensorVec, PiLp.toLp_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = x₁' <;> by_cases h2 : x₂ = x₂' <;> simp [h1, h2, map_mul] <;> ring
  have hpos : ∀ j, 0 ≤ heraldOut p' ψ' j := herald_nonneg p' hp'.1 ψ'
  have hA : IsIsoEquiv (heraldOut p' ψ') (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) :=
    iso_of_coiso _ _ (RM e) (RM_coiso e) (fun j => by rw [RM_iso, Matrix.one_mul])
      (fun j => by rw [hid j, RM_conj])
  refine ⟨κ₁ × κ₂, X₁ × X₂, inferInstance, inferInstance, inferInstance, inferInstance, p', ψ',
    ⟨hp', hψ'⟩, ?_⟩
  exact iso_trans_coiso _ _ _ (RM e) (RM_coiso e) (fun j => by rw [RM_iso, Matrix.one_mul])
    (fun j => by rw [hid j, RM_conj]) (fun j => herm_of_nonneg (hpos j))
    (iso_bit _ _ _ _ hiso₁ hiso₂)

section check

variable {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]

lemma check_herald_apply {q : ℕ} [NeZero q] (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
    (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂) (l : ZMod q)
    (k₁ k₁' : κ₁) (y₁ y₁' : X₁) (k₂ k₂' : κ₂) (y₂ y₂' : X₂) :
    checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l ((k₁, y₁), (k₂, y₂)) ((k₁', y₁'), (k₂', y₂')) =
      if y₁ = y₁' ∧ y₂ = y₂' then ((p₁ y₁ : ℝ) : ℂ) * ((p₂ y₂ : ℝ) : ℂ) *
        checkComb (pureChan (ψ₁ y₁)) (pureChan (ψ₂ y₂)) l (k₁, k₂) (k₁', k₂') else 0 := by
  simp only [checkComb, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    heraldOut_apply, pureChan, pureDM, smul_eq_mul]
  by_cases h1 : y₁ = y₁' <;> by_cases h2 : y₂ = y₂'
  · simp only [h1, h2, if_true, and_self]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

variable {X : Type} {κ : X → Type}

lemma ext_mk (x : X) (f : κ x → ℂ) (k : κ x) :
    Function.extend (Sigma.mk x) f 0 (⟨x, k⟩ : Σ x, κ x) = f k :=
  sigma_mk_injective.extend_apply f 0 k

lemma ext_ne (x z : X) (f : κ x → ℂ) (k : κ z) (h : z ≠ x) :
    Function.extend (Sigma.mk x) f 0 (⟨z, k⟩ : Σ x, κ x) = 0 := by
  rw [Function.extend_apply']
  · rfl
  · rintro ⟨k', hk'⟩
    exact h (congrArg Sigma.fst hk').symm

lemma sum_sigma_ext {x : X} [Fintype X] [DecidableEq X] [∀ x, Fintype (κ x)] (f g : κ x → ℂ) :
    ∑ s : (Σ x, κ x), Function.extend (Sigma.mk x) f 0 s * star (Function.extend (Sigma.mk x) g 0 s) =
      ∑ k : κ x, f k * star (g k) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro k _
    rw [ext_mk, ext_mk]
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro k _
    rw [ext_ne x z f k hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

end check

section vmat

variable {q : ℕ} {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
  {κ : X₁ × X₂ → Type} [∀ x, Fintype (κ x)] [∀ x, DecidableEq (κ x)]

lemma sum_reorg (F : (κ₁ × X₁) × (κ₂ × X₂) → ℂ) :
    ∑ a, F a = ∑ y : X₁ × X₂, ∑ kk : κ₁ × κ₂, F ((kk.1, y.1), (kk.2, y.2)) := by
  rw [← (Equiv.prodProdProdComm κ₁ κ₂ X₁ X₂).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- the assembled co-isometry -/
noncomputable def Vmat (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ) :
    Matrix ((κ₁ × X₁) × (κ₂ × X₂)) ((Σ x, κ x) × ((X₁ × X₂) × ZMod q)) ℂ :=
  fun a b => if b.2.1 = (a.1.2, a.2.2) then
    Function.extend (Sigma.mk b.2.1) (fun k => star (U b.2.1 (k, b.2.2) (a.1.1, a.2.1))) 0 b.1 else 0

lemma Vmat_key (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ) (a a' : (κ₁ × X₁) × (κ₂ × X₂))
    (x : X₁ × X₂) (m : ZMod q) :
    ∑ s : (Σ x, κ x), Vmat U a (s, (x, m)) * star (Vmat U a' (s, (x, m))) =
      if x = (a.1.2, a.2.2) ∧ x = (a'.1.2, a'.2.2) then
        ∑ k : κ x, star (U x (k, m) (a.1.1, a.2.1)) * U x (k, m) (a'.1.1, a'.2.1) else 0 := by
  by_cases h : x = (a.1.2, a.2.2) ∧ x = (a'.1.2, a'.2.2)
  · rw [if_pos h]
    simp only [Vmat, if_pos h.1, if_pos h.2]
    rw [sum_sigma_ext]
    simp only [star_star]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s _
    by_cases h1 : x = (a.1.2, a.2.2)
    · have h2 : ¬ x = (a'.1.2, a'.2.2) := fun h2 => h ⟨h1, h2⟩
      simp only [Vmat, if_neg h2, star_zero, mul_zero]
    · simp only [Vmat, if_neg h1, zero_mul]

lemma Vmat_coiso [NeZero q] (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ)
    (hU : ∀ x, (U x)ᴴ * U x = 1) : Vmat U * (Vmat U)ᴴ = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have e1 : ∑ b : (Σ x, κ x) × ((X₁ × X₂) × ZMod q), Vmat U a b * star (Vmat U a' b) =
      ∑ x : X₁ × X₂, ∑ m : ZMod q, ∑ s : (Σ x, κ x), Vmat U a (s, (x, m)) * star (Vmat U a' (s, (x, m))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  rw [e1, Finset.sum_eq_single (a.1.2, a.2.2)]
  · rw [Finset.sum_congr rfl (fun m _ => Vmat_key U a a' (a.1.2, a.2.2) m)]
    by_cases hy : (a.1.2, a.2.2) = (a'.1.2, a'.2.2)
    · rw [Finset.sum_congr rfl (fun m _ => if_pos ⟨rfl, hy⟩)]
      have h2 : ∑ m : ZMod q, ∑ k : κ (a.1.2, a.2.2),
          star (U (a.1.2, a.2.2) (k, m) (a.1.1, a.2.1)) * U (a.1.2, a.2.2) (k, m) (a'.1.1, a'.2.1) =
          ((U (a.1.2, a.2.2))ᴴ * U (a.1.2, a.2.2)) (a.1.1, a.2.1) (a'.1.1, a'.2.1) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
      rw [h2, hU]
      obtain ⟨⟨k₁, y₁⟩, ⟨k₂, y₂⟩⟩ := a
      obtain ⟨⟨k₁', y₁'⟩, ⟨k₂', y₂'⟩⟩ := a'
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      by_cases hk : (k₁, k₂) = (k₁', k₂')
      · simp only [Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        simp
      · rw [Matrix.one_apply_ne hk, Matrix.one_apply_ne]
        intro h
        apply hk
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.1.1, h.2.1⟩
    · rw [Finset.sum_congr rfl (fun m _ => if_neg (fun h => hy h.2)), Finset.sum_const_zero]
      exact (Matrix.one_apply_ne (fun h => hy (congrArg (fun a : (κ₁ × X₁) × (κ₂ × X₂) =>
        (a.1.2, a.2.2)) h))).symm
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro m _
    rw [Vmat_key, if_neg (fun h => hx h.1)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Vmat_entry (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ) (kk : κ₁ × κ₂) (y : X₁ × X₂)
    (s : Σ x, κ x) (x : X₁ × X₂) (m : ZMod q) :
    Vmat U ((kk.1, y.1), (kk.2, y.2)) (s, (x, m)) =
      if x = y then Function.extend (Sigma.mk x) (fun k => star (U x (k, m) kk)) 0 s else 0 := by
  simp only [Vmat, Prod.mk.eta]

/-- the diagonal entries of `Vᴴ C V` for a block-diagonal `C` -/
lemma Vmat_conj_diag (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ)
    (C : Matrix ((κ₁ × X₁) × (κ₂ × X₂)) ((κ₁ × X₁) × (κ₂ × X₂)) ℂ) (c : X₁ × X₂ → ℂ)
    (D : X₁ × X₂ → Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ)
    (hC : ∀ kk y kk' y', C ((kk.1, y.1), (kk.2, y.2)) ((kk'.1, y'.1), (kk'.2, y'.2)) =
      if y = y' then c y * D y kk kk' else 0)
    (x : X₁ × X₂) (k k' : κ x) (m m' : ZMod q) :
    ((Vmat U)ᴴ * C * Vmat U) (⟨x, k⟩, (x, m)) (⟨x, k'⟩, (x, m')) =
      c x * (U x * D x * (U x)ᴴ) (k, m) (k', m') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_reorg]
  simp only [Vmat_entry]
  -- inner sums
  have hin : ∀ (y' : X₁ × X₂) (kk' : κ₁ × κ₂),
      ∑ a, star (Vmat U a (⟨x, k⟩, (x, m))) * C a ((kk'.1, y'.1), (kk'.2, y'.2)) =
        if x = y' then c x * ∑ kk : κ₁ × κ₂, U x (k, m) kk * D x kk kk' else 0 := by
    intro y' kk'
    rw [sum_reorg]
    simp only [Vmat_entry, hC]
    rw [Finset.sum_eq_single x]
    · simp only [if_true, ext_mk, star_star]
      by_cases hxy : x = y'
      · rw [if_pos hxy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro kk _
        rw [if_pos hxy]; ring
      · rw [if_neg hxy]
        apply Finset.sum_eq_zero
        intro kk _
        rw [if_neg hxy, mul_zero]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro kk _
      rw [if_neg (Ne.symm hy), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hin]
  rw [Finset.sum_eq_single x]
  · simp only [if_true, ext_mk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro kk' _
    ring
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro kk _
    rw [if_neg (Ne.symm hy), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the off-diagonal entries of `Vᴴ C V` vanish -/
lemma Vmat_conj_off (U : ∀ x, Matrix (κ x × ZMod q) (κ₁ × κ₂) ℂ)
    (C : Matrix ((κ₁ × X₁) × (κ₂ × X₂)) ((κ₁ × X₁) × (κ₂ × X₂)) ℂ) (c : X₁ × X₂ → ℂ)
    (D : X₁ × X₂ → Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℂ)
    (hC : ∀ kk y kk' y', C ((kk.1, y.1), (kk.2, y.2)) ((kk'.1, y'.1), (kk'.2, y'.2)) =
      if y = y' then c y * D y kk kk' else 0)
    (z z' x x' : X₁ × X₂) (k : κ z) (k' : κ z') (m m' : ZMod q)
    (h : ¬ (z = x ∧ z' = x' ∧ x = x')) :
    ((Vmat U)ᴴ * C * Vmat U) (⟨z, k⟩, (x, m)) (⟨z', k'⟩, (x', m')) = 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_eq_zero
  intro a' _
  obtain ⟨⟨k₁', y₁'⟩, ⟨k₂', y₂'⟩⟩ := a'
  have e' := Vmat_entry U (k₁', k₂') (y₁', y₂') ⟨z', k'⟩ x' m'
  simp only at e'
  rw [e']
  by_cases hx' : x' = (y₁', y₂')
  · rw [if_pos hx']
    by_cases hz' : z' = x'
    · -- then the first factor vanishes
      have hzero : ∑ a, star (Vmat U a (⟨z, k⟩, (x, m))) * C a ((k₁', y₁'), (k₂', y₂')) = 0 := by
        rw [sum_reorg]
        apply Finset.sum_eq_zero
        intro y _
        apply Finset.sum_eq_zero
        intro kk _
        have hC' := hC kk y (k₁', k₂') (y₁', y₂')
        simp only at hC'
        rw [Vmat_entry, hC']
        by_cases hxy : x = y
        · rw [if_pos hxy]
          by_cases hyy : y = (y₁', y₂')
          · rw [if_pos hyy]
            have hz : z ≠ x := by
              intro hz; apply h
              refine ⟨hz, hz', ?_⟩
              rw [hxy, hyy, ← hx']
            rw [ext_ne x z _ k hz, star_zero, zero_mul]
          · rw [if_neg hyy, mul_zero]
        · rw [if_neg hxy, star_zero, zero_mul]
      rw [hzero, zero_mul]
    · rw [ext_ne x' z' _ k' hz', mul_zero]
  · rw [if_neg hx', mul_zero]

end vmat

section embed

variable {X : Type} [Fintype X] [DecidableEq X] {κ : X → Type} [∀ x, Fintype (κ x)]
  [∀ x, DecidableEq (κ x)]

/-- embedding of a vector on one summand of a sigma type -/
noncomputable def emb (x : X) (v : EuclideanSpace ℂ (κ x)) : EuclideanSpace ℂ (Σ x, κ x) :=
  WithLp.toLp 2 (Function.extend (Sigma.mk x) (fun k => v k) 0)

lemma emb_apply_mk (x : X) (v : EuclideanSpace ℂ (κ x)) (k : κ x) : emb x v ⟨x, k⟩ = v k := by
  simp only [emb, PiLp.toLp_apply]
  exact ext_mk x _ k

lemma emb_apply_ne (x z : X) (v : EuclideanSpace ℂ (κ x)) (k : κ z) (h : z ≠ x) :
    emb x v ⟨z, k⟩ = 0 := by
  simp only [emb, PiLp.toLp_apply]
  exact ext_ne x z _ k h

lemma emb_inner (x : X) (v w : EuclideanSpace ℂ (κ x)) : ⟪emb x v, emb x w⟫_ℂ = ⟪v, w⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, emb, PiLp.toLp_apply]
  exact sum_sigma_ext (fun k => w.ofLp k) (fun k => v.ofLp k)

lemma emb_sym {q : ℕ} (x : X) (φ : ZMod q → EuclideanSpace ℂ (κ x)) (h : IsSymPSC φ) :
    IsSymPSC (fun u => emb x (φ u)) := by
  have hg : ∀ i j, gram (fun u => emb x (φ u)) i j = gram φ i j := by
    intro i j; simp only [gram]; exact emb_inner x _ _
  refine ⟨fun u => ?_, fun i j => ?_⟩
  · rw [@norm_eq_sqrt_re_inner ℂ, emb_inner, ← @norm_eq_sqrt_re_inner ℂ]
    exact h.1 u
  · rw [hg, hg]; exact h.2 i j

end embed

lemma closure_check {q : ℕ} [NeZero q] (hq : q.Prime) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : InMq W₁) (h₂ : InMq W₂) : InMq (checkComb W₁ W₂) := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨κ₁, X₁, _, _, _, _, p₁, ψ₁, hH₁, hiso₁⟩ := h₁
  obtain ⟨κ₂, X₂, _, _, _, _, p₂, ψ₂, hH₂, hiso₂⟩ := h₂
  have hL : ∀ x : X₁ × X₂, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (φ : ZMod q → ZMod q → EuclideanSpace ℂ κ) (U : Matrix (κ × ZMod q) (κ₁ × κ₂) ℂ),
      Uᴴ * U = 1 ∧
      IsProbVec (checkWeight (fun m => (eigenList (gram (ψ₁ x.1)) m).re)
        (fun m => (eigenList (gram (ψ₂ x.2)) m).re)) ∧
      (∀ m, IsSymPSC (φ m)) ∧
      ∀ l, U * checkComb (pureChan (ψ₁ x.1)) (pureChan (ψ₂ x.2)) l * Uᴴ =
        heraldOut (checkWeight (fun m => (eigenList (gram (ψ₁ x.1)) m).re)
          (fun m => (eigenList (gram (ψ₂ x.2)) m).re)) φ l := by
    intro x
    obtain ⟨κ, i1, i2, φ, U, hU, hp, hs, _, hc⟩ := lemma_12 hq2 (ψ₁ x.1) (ψ₂ x.2) _ _
      (hH₁.2 x.1) (hH₂.2 x.2) (exists_eigen _ (hH₁.2 x.1)) (exists_eigen _ (hH₂.2 x.2))
    exact ⟨κ, i1, i2, φ, U, hU, hp, hs, hc⟩
  choose κ hFκ hDκ φ U hU hprob hsym hconj using hL
  letI : ∀ x, Fintype (κ x) := hFκ
  letI : ∀ x, DecidableEq (κ x) := hDκ
  let cw : X₁ × X₂ → ZMod q → ℝ := fun x => checkWeight (fun m => (eigenList (gram (ψ₁ x.1)) m).re)
    (fun m => (eigenList (gram (ψ₂ x.2)) m).re)
  let P' : (X₁ × X₂) × ZMod q → ℝ := fun y => p₁ y.1.1 * p₂ y.1.2 * cw y.1 y.2
  let φ' : (X₁ × X₂) × ZMod q → ZMod q → EuclideanSpace ℂ (Σ x, κ x) :=
    fun y u => emb y.1 (φ y.1 y.2 u)
  have hP' : IsProbVec P' := by
    refine ⟨fun y => mul_nonneg (mul_nonneg (hH₁.1.1 _) (hH₂.1.1 _)) ((hprob y.1).1 y.2), ?_⟩
    simp only [P']
    rw [Fintype.sum_prod_type]
    have : ∀ x : X₁ × X₂, ∑ m : ZMod q, p₁ x.1 * p₂ x.2 * cw x m = p₁ x.1 * p₂ x.2 := by
      intro x
      rw [← Finset.mul_sum, (hprob x).2, mul_one]
    simp only [this]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hH₁.1.2, hH₂.1.2, mul_one]
  have hφ' : ∀ y, IsSymPSC (φ' y) := fun y => emb_sym y.1 (φ y.1 y.2) (hsym y.1 y.2)
  -- the conjugation identity
  have key : ∀ l, heraldOut P' φ' l =
      (Vmat U)ᴴ * checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l * Vmat U := by
    intro l
    have hC : ∀ (kk : κ₁ × κ₂) (y : X₁ × X₂) (kk' : κ₁ × κ₂) (y' : X₁ × X₂),
        checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l ((kk.1, y.1), (kk.2, y.2))
          ((kk'.1, y'.1), (kk'.2, y'.2)) =
        if y = y' then ((p₁ y.1 : ℝ) : ℂ) * ((p₂ y.2 : ℝ) : ℂ) *
          checkComb (pureChan (ψ₁ y.1)) (pureChan (ψ₂ y.2)) l kk kk' else 0 := by
      intro kk y kk' y'
      rw [check_herald_apply]
      by_cases h : y = y'
      · rw [if_pos h, if_pos ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩]
      · rw [if_neg h, if_neg (fun h' => h (Prod.ext h'.1 h'.2))]
    ext ⟨⟨z, k⟩, ⟨x, m⟩⟩ ⟨⟨z', k'⟩, ⟨x', m'⟩⟩
    rw [heraldOut_apply]
    by_cases hd : z = x ∧ z' = x' ∧ x = x'
    · obtain ⟨rfl, rfl, rfl⟩ := hd
      rw [Vmat_conj_diag U _ (fun y => ((p₁ y.1 : ℝ) : ℂ) * ((p₂ y.2 : ℝ) : ℂ))
        (fun y => checkComb (pureChan (ψ₁ y.1)) (pureChan (ψ₂ y.2)) l) hC, hconj z l,
        heraldOut_apply]
      simp only [φ', P', emb_apply_mk]
      by_cases hm : m = m'
      · subst hm
        simp only [if_true]
        push_cast
        ring
      · have : ¬ ((z, m) = (z, m')) := fun h => hm (congrArg Prod.snd h)
        rw [if_neg this, if_neg hm, mul_zero]
    · rw [Vmat_conj_off U _ (fun y => ((p₁ y.1 : ℝ) : ℂ) * ((p₂ y.2 : ℝ) : ℂ))
        (fun y => checkComb (pureChan (ψ₁ y.1)) (pureChan (ψ₂ y.2)) l) hC z z' x x' k k' m m' hd]
      by_cases hxm : (x, m) = (x', m')
      · rw [if_pos hxm]
        have hxx : x = x' := congrArg Prod.fst hxm
        simp only [φ']
        by_cases hz : z = x
        · have hz' : z' ≠ x := by
            intro hz'; apply hd; exact ⟨hz, hz'.trans hxx, hxx⟩
          rw [emb_apply_ne x z' _ k' hz', map_zero, mul_zero, mul_zero]
        · rw [emb_apply_ne x z _ k hz, zero_mul, mul_zero]
      · rw [if_neg hxm]
  have hVV := Vmat_coiso U hU
  have hsupp : ∀ j, (Vmat U)ᴴ * Vmat U * heraldOut P' φ' j = heraldOut P' φ' j := by
    intro j
    rw [key j]
    calc (Vmat U)ᴴ * Vmat U * ((Vmat U)ᴴ * checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) j * Vmat U)
        = (Vmat U)ᴴ * (Vmat U * (Vmat U)ᴴ) * checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) j *
            Vmat U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one]
  have hconjV : ∀ j, checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) j =
      Vmat U * heraldOut P' φ' j * (Vmat U)ᴴ := by
    intro j
    rw [key j]
    calc checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) j
        = (Vmat U * (Vmat U)ᴴ) * checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) j *
            (Vmat U * (Vmat U)ᴴ) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hpos : ∀ j, 0 ≤ heraldOut P' φ' j := herald_nonneg P' hP'.1 φ'
  refine ⟨Σ x, κ x, (X₁ × X₂) × ZMod q, inferInstance, inferInstance, inferInstance, inferInstance,
    P', φ', ⟨hP', hφ'⟩, ?_⟩
  exact iso_trans_coiso _ _ _ (Vmat U) hVV hsupp hconjV (fun j => herm_of_nonneg (hpos j))
    (iso_check _ _ _ _ hiso₁ hiso₂)

section folds

lemma inMq_nonneg {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (W : ZMod q → Matrix ι ι ℂ)
    (h : InMq W) (j : ZMod q) : 0 ≤ W j := by
  obtain ⟨κ, X, _, _, _, _, p, ψ, hH, V, hV, hP, hW⟩ := h
  rw [hW j]
  exact Matrix.nonneg_iff_posSemidef.2
    ((Matrix.nonneg_iff_posSemidef.1 (herald_nonneg p hH.1.1 ψ j)).mul_mul_conjTranspose_same V)

lemma rootFid_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) :
    0 ≤ rootFid ρ σ := by
  unfold rootFid
  have h := CFC.sqrt_nonneg (CFC.sqrt ρ * σ * CFC.sqrt ρ)
  have := (Matrix.nonneg_iff_posSemidef.1 h).trace_nonneg
  exact (Complex.nonneg_iff.1 this).1

lemma chanFid_nonneg {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) : 0 ≤ chanFid W := by
  unfold chanFid
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  apply mul_nonneg
  · have : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    positivity
  · apply Finset.sum_nonneg; intro u _
    apply Finset.sum_nonneg; intro u' _
    exact rootFid_nonneg _ _

lemma mulChan_one {q : ℕ} {ι : Type} (W : ZMod q → Matrix ι ι ℂ) : mulChan W 1 = W := by
  funext l; simp [mulChan]

lemma two_bounds {q : ℕ} [NeZero q] (hq : q.Prime) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : InMq W₁) (h₂ : InMq W₂) :
    chanFid (bitComb W₁ W₂) ≤ ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ ∧
      chanFid (checkComb W₁ W₂) ≤
        chanFid W₁ + chanFid W₂ + ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  have := BPQMLDPC.lemma_24 hq W₁ W₂ h₁ h₂ 1 1 one_ne_zero one_ne_zero
  rwa [mulChan_one, mulChan_one] at this

/-- `(∀ i : Fin 1, κ i) ≃ κ 0` -/
def finOneEquiv {κ : Fin 1 → Type} : ((i : Fin 1) → κ i) ≃ κ 0 where
  toFun x := x 0
  invFun a := Fin.cons a (fun j => Fin.elim0 j)
  left_inv x := by
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rfl
  right_inv a := rfl

lemma bitFold_zero {q : ℕ} {κ : Fin 1 → Type} [∀ i, Fintype (κ i)]
    (W : (i : Fin 1) → ZMod q → Matrix (κ i) (κ i) ℂ) :
    bitFold W = fun l => (W 0 l).submatrix finOneEquiv finOneEquiv := by
  funext l
  ext x y
  simp only [bitFold, piKron, Matrix.submatrix_apply]
  rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

lemma bitFold_succ {q : ℕ} {n : ℕ} {κ : Fin (n + 2) → Type} [∀ i, Fintype (κ i)]
    (W : (i : Fin (n + 2)) → ZMod q → Matrix (κ i) (κ i) ℂ) :
    bitFold W = fun l => (bitComb (W 0) (bitFold (fun i : Fin (n + 1) => W i.succ)) l).submatrix
      (Fin.consEquiv κ).symm (Fin.consEquiv κ).symm := by
  funext l
  ext x y
  simp only [bitFold, piKron, bitComb, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fin.prod_univ_succ]
  rfl

lemma checkFold_succ {q : ℕ} [NeZero q] {n : ℕ} {κ : Fin (n + 2) → Type} [∀ i, Fintype (κ i)]
    (W : (i : Fin (n + 2)) → ZMod q → Matrix (κ i) (κ i) ℂ) :
    checkFold (n + 1) W = fun l => (checkComb (W 0) (checkFold n (fun i : Fin (n + 1) => W i.succ)) l).submatrix
      (Fin.consEquiv κ).symm (Fin.consEquiv κ).symm := by
  funext l
  rfl

lemma checkFold_zero {q : ℕ} [NeZero q] {κ : Fin 1 → Type} [∀ i, Fintype (κ i)]
    (W : (i : Fin 1) → ZMod q → Matrix (κ i) (κ i) ℂ) :
    checkFold 0 W = fun l => (W 0 l).submatrix finOneEquiv finOneEquiv := by
  funext l
  rfl

lemma fold_inMq {q : ℕ} [NeZero q] (hq : q.Prime) : ∀ (n : ℕ) {κ : Fin (n + 1) → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ), (∀ i, InMq (W i)) →
      InMq (bitFold W) ∧ InMq (checkFold n W) := by
  intro n
  induction n with
  | zero =>
    intro κ _ _ W hW
    have h0 : InMq (fun l => (W 0 l).submatrix finOneEquiv finOneEquiv) := by
      have := inMq_reindex (W 0) finOneEquiv.symm (hW 0)
      simpa using this
    exact ⟨by rw [bitFold_zero]; exact h0, by rw [checkFold_zero]; exact h0⟩
  | succ n ih =>
    intro κ _ _ W hW
    obtain ⟨hb, hc⟩ := ih (fun i : Fin (n + 1) => W i.succ) (fun i => hW i.succ)
    constructor
    · rw [bitFold_succ]
      exact inMq_reindex _ (Fin.consEquiv κ) (closure_bit hq _ _ (hW 0) hb)
    · rw [checkFold_succ]
      exact inMq_reindex _ (Fin.consEquiv κ) (closure_check hq _ _ (hW 0) hc)

end folds

end L25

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

namespace L19

variable {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]

lemma char_full (hq : 2 ≤ q) (i : ZMod q) :
    ∑ j : ZMod q, rou q (-(i * j)) = if i = 0 then (q : ℂ) else 0 := by
  by_cases hi : i = 0
  · subst hi
    simp [L18.rou_zero, Finset.card_univ, ZMod.card]
  · rw [if_neg hi, L18.char_sum hq i hi]

lemma sqrtq_ne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q)))
  exact_mod_cast this.ne'

lemma sqrtq_sq : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; push_cast; rfl

lemma star_ff (j a : ZMod q) : star (fourierFn q j a) = rou q (-(a * j)) / ((Real.sqrt q : ℝ) : ℂ) := by
  simp only [fourierFn]
  rw [star_div₀, L10.rou_neg]
  congr 1
  exact Complex.conj_ofReal _

lemma ff_orth (hq : 2 ≤ q) (j m : ZMod q) :
    ∑ a : ZMod q, star (fourierFn q j a) * fourierFn q m a = if j = m then 1 else 0 := by
  have e : ∀ a : ZMod q, star (fourierFn q j a) * fourierFn q m a =
      (1 / (q : ℂ)) * rou q (-((j - m) * a)) := by
    intro a
    rw [star_ff]
    simp only [fourierFn]
    rw [div_mul_div_comm, L18.rou_add, sqrtq_sq]
    have : -(a * j) + a * m = -((j - m) * a) := by ring
    rw [this]; ring
  simp only [e]
  rw [← Finset.mul_sum, char_full hq]
  by_cases h : j = m
  · subst h
    simp only [sub_self, if_true]
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp
  · rw [if_neg (sub_ne_zero.2 h), if_neg h, mul_zero]

lemma canon_apply (lam : ZMod q → ℝ) (u a : ZMod q) :
    canonState lam u a = ∑ j : ZMod q, (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(u * j)) /
      ((Real.sqrt q : ℝ) : ℂ)) * fourierFn q j a := by
  simp only [canonState, fourierVec]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

lemma canon_coef (hq : 2 ≤ q) (lam : ZMod q → ℝ) (j v : ZMod q) :
    ∑ a : ZMod q, star (fourierFn q j a) * canonState lam v a =
      ((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(v * j)) / ((Real.sqrt q : ℝ) : ℂ) := by
  simp only [canon_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · have : ∑ a : ZMod q, star (fourierFn q j a) *
        (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(v * j)) / ((Real.sqrt q : ℝ) : ℂ) * fourierFn q j a) =
        (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(v * j)) / ((Real.sqrt q : ℝ) : ℂ)) *
          ∑ a : ZMod q, star (fourierFn q j a) * fourierFn q j a := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    rw [this, ff_orth hq, if_pos rfl, mul_one]
  · intro m _ hm
    have : ∑ a : ZMod q, star (fourierFn q j a) *
        (((Real.sqrt (lam m) : ℝ) : ℂ) * rou q (-(v * m)) / ((Real.sqrt q : ℝ) : ℂ) * fourierFn q m a) =
        (((Real.sqrt (lam m) : ℝ) : ℂ) * rou q (-(v * m)) / ((Real.sqrt q : ℝ) : ℂ)) *
          ∑ a : ZMod q, star (fourierFn q j a) * fourierFn q m a := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    rw [this, ff_orth hq, if_neg (Ne.symm hm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- unnormalized Fourier transform of a family -/
noncomputable def fv (ψ : ZMod q → EuclideanSpace ℂ κ) (j : ZMod q) (k : κ) : ℂ := ∑ u, rou q (u * j) * ψ u k

lemma inv_fourier (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (v : ZMod q) (k : κ) :
    ψ v k = (1 / (q : ℂ)) * ∑ j, rou q (-(v * j)) * fv ψ j k := by
  have e : ∑ j, rou q (-(v * j)) * fv ψ j k = ∑ u, (∑ j : ZMod q, rou q (-((v - u) * j))) * ψ u k := by
    simp only [fv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, L18.rou_add]
    congr 2; ring
  rw [e]
  simp only [char_full hq]
  rw [Finset.sum_eq_single v]
  · simp only [sub_self, if_true]
    have : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp
  · intro u _ hu
    rw [if_neg (sub_ne_zero.2 (Ne.symm hu)), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end L19

namespace L19

variable {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]

lemma fv_inner (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) (j m : ZMod q) :
    ∑ k, star (fv ψ j k) * fv ψ m k = if j = m then (q : ℂ) * (lam j : ℂ) else 0 := by
  have hg : ∀ u v : ZMod q, ∑ k, star (ψ u k) * ψ v k = gram ψ 0 (v - u) := by
    intro u v
    rw [← hψ.2 u v]
    simp only [gram, PiLp.inner_apply, RCLike.inner_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_comm]; rfl
  have hst : ∀ x : ZMod q, star (rou q x) = rou q (-x) := fun x => by rw [L10.rou_neg]; rfl
  have e1 : ∑ k, star (fv ψ j k) * fv ψ m k =
      ∑ u : ZMod q, ∑ v : ZMod q, rou q (-(u * j)) * rou q (v * m) * gram ψ 0 (v - u) := by
    calc ∑ k, star (fv ψ j k) * fv ψ m k
        = ∑ k, ∑ u : ZMod q, ∑ v : ZMod q,
            (star (rou q (u * j)) * star (ψ u k)) * (rou q (v * m) * ψ v k) := by
          apply Finset.sum_congr rfl; intro k _
          simp only [fv, star_sum, star_mul', Finset.sum_mul_sum]
      _ = ∑ u : ZMod q, ∑ v : ZMod q, ∑ k,
            (star (rou q (u * j)) * star (ψ u k)) * (rou q (v * m) * ψ v k) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro v _
          rw [← hg u v, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [hst]
          ring
  rw [e1]
  have e2 : ∀ u : ZMod q, ∑ v : ZMod q, rou q (-(u * j)) * rou q (v * m) * gram ψ 0 (v - u) =
      rou q (-((j - m) * u)) * ∑ d : ZMod q, gram ψ 0 d * rou q (d * m) := by
    intro u
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft u)
      (fun d => rou q (-(u * j)) * rou q ((u + d) * m) * gram ψ 0 ((u + d) - u)) _ (fun d => rfl)]
    apply Finset.sum_congr rfl
    intro d _
    simp only [add_sub_cancel_left]
    have h1 : rou q (-(u * j)) * rou q ((u + d) * m) = rou q (-((j - m) * u)) * rou q (d * m) := by
      rw [L18.rou_add, L18.rou_add]
      congr 1; ring
    calc rou q (-(u * j)) * rou q ((u + d) * m) * gram ψ 0 d
        = (rou q (-(u * j)) * rou q ((u + d) * m)) * gram ψ 0 d := rfl
      _ = rou q (-((j - m) * u)) * (gram ψ 0 d * rou q (d * m)) := by rw [h1]; ring
  simp only [e2]
  rw [← Finset.sum_mul, char_full hq]
  have hE : ∑ d : ZMod q, gram ψ 0 d * rou q (d * m) = (lam m : ℂ) := (hlam m).symm
  rw [hE]
  by_cases h : j = m
  · subst h; simp
  · rw [if_neg (sub_ne_zero.2 h), if_neg h, zero_mul]

lemma fv_zero (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) (j : ZMod q) (hj : lam j = 0) (k : κ) :
    fv ψ j k = 0 := by
  have h := fv_inner hq ψ lam hψ hlam j j
  rw [if_pos rfl, hj, Complex.ofReal_zero, mul_zero] at h
  have h2 : ∑ k, ‖fv ψ j k‖ ^ 2 = 0 := by
    have := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖fv ψ j k‖)).1 h2 k
    (Finset.mem_univ k)
  have : ‖fv ψ j k‖ = 0 := by
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h3
    exact this
  exact norm_eq_zero.1 this

/-- the coefficients `1/(√q √λ_j)` (or `0`) -/
noncomputable def cc (lam : ZMod q → ℝ) (j : ZMod q) : ℂ :=
  if lam j = 0 then 0 else ((1 / (Real.sqrt q * Real.sqrt (lam j)) : ℝ) : ℂ)

/-- the matrix sending the canonical states to `ψ` -/
noncomputable def Mm (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ) : Matrix κ (ZMod q) ℂ :=
  fun k a => ∑ j, cc lam j * fv ψ j k * star (fourierFn q j a)

/-- the projection onto the Fourier vectors with nonzero eigenvalue -/
noncomputable def Qm (lam : ZMod q → ℝ) : Matrix (ZMod q) (ZMod q) ℂ :=
  fun a b => ∑ j, (if lam j = 0 then 0 else 1) * fourierFn q j a * star (fourierFn q j b)

lemma cc_mul (lam : ZMod q → ℝ) (hl : ∀ j, 0 ≤ lam j) (j : ZMod q) (hj : lam j ≠ 0) :
    cc lam j * (((Real.sqrt (lam j) : ℝ) : ℂ) / ((Real.sqrt q : ℝ) : ℂ)) = 1 / (q : ℂ) := by
  simp only [cc, if_neg hj]
  have hs : (0 : ℝ) < Real.sqrt (lam j) := Real.sqrt_pos.2 (lt_of_le_of_ne (hl j) (Ne.symm hj))
  have hsq := (sqrtq_ne (q := q))
  have hs' : ((Real.sqrt (lam j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : (((1 / (Real.sqrt q * Real.sqrt (lam j))) : ℝ) : ℂ) =
      1 / (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) := by push_cast; ring
  rw [e]
  calc 1 / (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) *
        (((Real.sqrt (lam j) : ℝ) : ℂ) / ((Real.sqrt q : ℝ) : ℂ))
      = 1 / (((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)) := by field_simp
    _ = 1 / (q : ℂ) := by rw [sqrtq_sq]

lemma M_canon (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) (hl : ∀ j, 0 ≤ lam j) (v : ZMod q) (k : κ) :
    ∑ a, Mm ψ lam k a * canonState lam v a = ψ v k := by
  have e : ∑ a, Mm ψ lam k a * canonState lam v a =
      ∑ j, cc lam j * fv ψ j k * (∑ a, star (fourierFn q j a) * canonState lam v a) := by
    simp only [Mm, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [e, inv_fourier hq ψ v k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [canon_coef hq]
  by_cases hj : lam j = 0
  · rw [fv_zero hq ψ lam hψ hlam j hj k]; ring
  · have := cc_mul lam hl j hj
    calc cc lam j * fv ψ j k * (((Real.sqrt (lam j) : ℝ) : ℂ) * rou q (-(v * j)) / ((Real.sqrt q : ℝ) : ℂ))
        = (cc lam j * (((Real.sqrt (lam j) : ℝ) : ℂ) / ((Real.sqrt q : ℝ) : ℂ))) *
            (rou q (-(v * j)) * fv ψ j k) := by ring
      _ = 1 / (q : ℂ) * (rou q (-(v * j)) * fv ψ j k) := by rw [this]

end L19

namespace L19

variable {q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ]

lemma cc_star (lam : ZMod q → ℝ) (j : ZMod q) : star (cc lam j) = cc lam j := by
  unfold cc
  split_ifs
  · simp
  · exact Complex.conj_ofReal _

lemma cc_sq (lam : ZMod q → ℝ) (hl : ∀ j, 0 ≤ lam j) (j : ZMod q) :
    star (cc lam j) * cc lam j * ((q : ℂ) * (lam j : ℂ)) = if lam j = 0 then 0 else 1 := by
  rw [cc_star]
  unfold cc
  by_cases hj : lam j = 0
  · simp [hj]
  · simp only [hj, if_false]
    have hs : (0 : ℝ) < Real.sqrt (lam j) := Real.sqrt_pos.2 (lt_of_le_of_ne (hl j) (Ne.symm hj))
    have hq0 : (0 : ℝ) < Real.sqrt q :=
      Real.sqrt_pos.2 (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q)))
    have e1 : ((q : ℂ) * (lam j : ℂ)) = (((Real.sqrt q * Real.sqrt (lam j)) ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (hl j)]; push_cast; ring
    rw [e1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : (1 / (Real.sqrt q * Real.sqrt (lam j))) * (1 / (Real.sqrt q * Real.sqrt (lam j))) *
        (Real.sqrt q * Real.sqrt (lam j)) ^ 2 = 1 := by
      field_simp
    rw [this]; simp

lemma MhM (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) (hl : ∀ j, 0 ≤ lam j) :
    (Mm ψ lam)ᴴ * Mm ψ lam = Qm lam := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Mm, Qm]
  have e : ∀ k : κ, star (∑ j, cc lam j * fv ψ j k * star (fourierFn q j a)) *
      ∑ j', cc lam j' * fv ψ j' k * star (fourierFn q j' b) =
      ∑ j, ∑ j', (star (cc lam j) * cc lam j' * fourierFn q j a * star (fourierFn q j' b)) *
        (star (fv ψ j k) * fv ψ j' k) := by
    intro k
    rw [star_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro j' _
    rw [star_mul', star_mul', star_star]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [fv_inner hq ψ lam hψ hlam j j, if_pos rfl]
    have := cc_sq lam hl j
    by_cases hj : lam j = 0
    · rw [if_pos hj] at this ⊢
      calc star (cc lam j) * cc lam j * fourierFn q j a * star (fourierFn q j b) * ((q : ℂ) * (lam j : ℂ))
          = (star (cc lam j) * cc lam j * ((q : ℂ) * (lam j : ℂ))) * fourierFn q j a * star (fourierFn q j b) := by ring
        _ = 0 * fourierFn q j a * star (fourierFn q j b) := by rw [this]
    · rw [if_neg hj] at this ⊢
      calc star (cc lam j) * cc lam j * fourierFn q j a * star (fourierFn q j b) * ((q : ℂ) * (lam j : ℂ))
          = (star (cc lam j) * cc lam j * ((q : ℂ) * (lam j : ℂ))) * fourierFn q j a * star (fourierFn q j b) := by ring
        _ = 1 * fourierFn q j a * star (fourierFn q j b) := by rw [this]
  · intro j' _ hj'
    rw [fv_inner hq ψ lam hψ hlam j j', if_neg (Ne.symm hj'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma MQ (hq : 2 ≤ q) (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ) :
    Mm ψ lam * Qm lam = Mm ψ lam := by
  ext k b
  simp only [Matrix.mul_apply, Mm, Qm]
  have e : ∀ a : ZMod q, (∑ j, cc lam j * fv ψ j k * star (fourierFn q j a)) *
      ∑ j', (if lam j' = 0 then (0 : ℂ) else 1) * fourierFn q j' a * star (fourierFn q j' b) =
      ∑ j, ∑ j', (cc lam j * fv ψ j k * (if lam j' = 0 then (0 : ℂ) else 1) * star (fourierFn q j' b)) *
        (star (fourierFn q j a) * fourierFn q j' a) := by
    intro a
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro j' _
    ring
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ff_orth hq]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, mul_one]
    unfold cc
    by_cases hj : lam j = 0 <;> simp [hj]
  · intro j' _ hj'
    rw [if_neg (Ne.symm hj'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Q_canon (hq : 2 ≤ q) (lam : ZMod q → ℝ) (v a : ZMod q) :
    ∑ b, Qm lam a b * canonState lam v b = canonState lam v a := by
  simp only [Qm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ j : ZMod q, ∑ b, (if lam j = 0 then (0 : ℂ) else 1) * fourierFn q j a *
      star (fourierFn q j b) * canonState lam v b =
      (if lam j = 0 then (0 : ℂ) else 1) * fourierFn q j a *
        ∑ b, star (fourierFn q j b) * canonState lam v b := by
    intro j
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  simp only [e, canon_coef hq]
  rw [canon_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : lam j = 0
  · simp [hj]
  · simp only [hj, if_false]; ring

lemma Mm_rep (ψ : ZMod q → EuclideanSpace ℂ κ) (lam : ZMod q → ℝ) (k : κ) (a : ZMod q) :
    Mm ψ lam k a = ∑ u, ψ u k * ∑ j, cc lam j * rou q (u * j) * star (fourierFn q j a) := by
  simp only [Mm, fv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro j _
  ring

end L19

namespace L19

variable {q : ℕ} [NeZero q] {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- the block matrix from the canonical heralded mixture to `heraldOut p ψ` -/
noncomputable def Mt (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (lam : X → ZMod q → ℝ) :
    Matrix (κ × X) (ZMod q × X) ℂ :=
  fun r c => if r.2 = c.2 ∧ p r.2 ≠ 0 then Mm (ψ r.2) (lam r.2) r.1 c.1 else 0

lemma Mt_conj (hq : 2 ≤ q) (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (lam : X → ZMod q → ℝ) (hψ : ∀ x, IsSymPSC (ψ x)) (hlam : ∀ x, HasEigenList (ψ x) (lam x))
    (hl : ∀ x j, 0 ≤ lam x j) (j : ZMod q) :
    Mt p ψ lam * canonHerald p lam j * (Mt p ψ lam)ᴴ = heraldOut p ψ j := by
  ext ⟨k, x⟩ ⟨k', x'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, canonHerald]
  rw [L25.heraldOut_apply]
  -- reorganize the sums
  have hrow : ∀ (c : ZMod q × X), (∑ b : ZMod q × X, Mt p ψ lam (k, x) b *
      heraldOut p (fun y => canonState (lam y)) j b c) =
      if x = c.2 ∧ p x ≠ 0 then ((p x : ℝ) : ℂ) * (ψ x j k * star (canonState (lam x) j c.1)) else 0 := by
    rintro ⟨b', y'⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
    · by_cases h : x = y' ∧ p x ≠ 0
      · rw [if_pos h]
        obtain ⟨rfl, hp⟩ := h
        have : ∀ a : ZMod q, Mt p ψ lam (k, x) (a, x) * heraldOut p (fun y => canonState (lam y)) j (a, x) (b', x) =
            ((p x : ℝ) : ℂ) * (Mm (ψ x) (lam x) k a * canonState (lam x) j a) *
              star (canonState (lam x) j b') := by
          intro a
          simp only [Mt, L25.heraldOut_apply, true_and, if_true, hp, ne_eq, not_false_eq_true]
          rw [starRingEnd_apply]
          ring
        simp only [this]
        rw [← Finset.sum_mul, ← Finset.mul_sum, M_canon hq (ψ x) (lam x) (hψ x) (hlam x) (hl x)]
        ring
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro a _
        simp only [Mt, L25.heraldOut_apply]
        by_cases hx : x = y'
        · subst hx
          have hp : ¬ p x ≠ 0 := fun hp => h ⟨rfl, hp⟩
          rw [if_neg (fun h' => hp h'.2), zero_mul]
        · rw [if_neg hx, mul_zero]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro a _
      simp only [Mt]
      rw [if_neg (fun h => hy h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hrow]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x']
  · by_cases hxx : x = x'
    · subst hxx
      rw [if_pos rfl]
      by_cases hp : p x = 0
      · simp only [hp, ne_eq, not_true_eq_false, and_false, if_false, zero_mul, Finset.sum_const_zero]
        simp
      · simp only [ne_eq, hp, not_false_eq_true, and_self, if_true]
        have : ∀ b' : ZMod q, ((p x : ℝ) : ℂ) * (ψ x j k * star (canonState (lam x) j b')) *
            star (Mt p ψ lam (k', x) (b', x)) =
            ((p x : ℝ) : ℂ) * ψ x j k * star (Mm (ψ x) (lam x) k' b' * canonState (lam x) j b') := by
          intro b'
          simp only [Mt, true_and, if_true, hp, ne_eq, not_false_eq_true, star_mul']
          ring
        simp only [this]
        rw [← Finset.mul_sum, ← star_sum, M_canon hq (ψ x) (lam x) (hψ x) (hlam x) (hl x),
          starRingEnd_apply]
        ring
    · rw [if_neg hxx]
      apply Finset.sum_eq_zero
      intro b' _
      rw [if_neg (fun h => hxx h.1), zero_mul]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro b' _
    have h0 : Mt p ψ lam (k', x') (b', y) = 0 := by
      simp only [Mt]; rw [if_neg (fun h => hy h.1.symm)]
    rw [h0, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end L19

namespace L19

variable {q : ℕ} [NeZero q] {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

lemma MtHMt (hq : 2 ≤ q) (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (lam : X → ZMod q → ℝ) (hψ : ∀ x, IsSymPSC (ψ x)) (hlam : ∀ x, HasEigenList (ψ x) (lam x))
    (hl : ∀ x j, 0 ≤ lam x j) (a b : ZMod q) (y y' : X) :
    ((Mt p ψ lam)ᴴ * Mt p ψ lam) (a, y) (b, y') =
      if y = y' ∧ p y ≠ 0 then Qm (lam y) a b else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · by_cases h : y = y' ∧ p y ≠ 0
    · rw [if_pos h]
      obtain ⟨rfl, hp⟩ := h
      have := congrFun (congrFun (MhM hq (ψ y) (lam y) (hψ y) (hlam y) (hl y)) a) b
      rw [← this, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Mt, true_and, if_true, hp, ne_eq, not_false_eq_true, Matrix.conjTranspose_apply]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hyy : y = y'
      · subst hyy
        have hp : ¬ p y ≠ 0 := fun hp => h ⟨rfl, hp⟩
        have h0 : Mt p ψ lam (k, y) (a, y) = 0 := by
          simp only [Mt]; rw [if_neg (fun h' => hp h'.2)]
        rw [h0, star_zero, zero_mul]
      · have h0 : Mt p ψ lam (k, y) (b, y') = 0 := by
          simp only [Mt]; rw [if_neg (fun h' => hyy h'.1)]
        rw [h0, mul_zero]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro k _
    have h0 : Mt p ψ lam (k, x) (a, y) = 0 := by
      simp only [Mt]; rw [if_neg (fun h' => hx h'.1)]
    rw [h0, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Mt_supp (hq : 2 ≤ q) (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (lam : X → ZMod q → ℝ) (hψ : ∀ x, IsSymPSC (ψ x)) (hlam : ∀ x, HasEigenList (ψ x) (lam x))
    (hl : ∀ x j, 0 ≤ lam x j) (j : ZMod q) :
    (Mt p ψ lam)ᴴ * Mt p ψ lam * canonHerald p lam j = canonHerald p lam j := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  rw [Matrix.mul_apply]
  simp only [MtHMt hq p ψ lam hψ hlam hl, canonHerald]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y]
  · by_cases hp : p y = 0
    · rw [L25.heraldOut_apply]
      simp [hp]
    · simp only [ne_eq, hp, not_false_eq_true, and_true, if_true]
      rw [L25.heraldOut_apply]
      by_cases hyy : y = y'
      · subst hyy
        simp only [L25.heraldOut_apply, if_true]
        have : ∀ c : ZMod q, Qm (lam y) a c * (((p y : ℝ) : ℂ) * ((canonState (lam y) j) c *
            (starRingEnd ℂ) ((canonState (lam y) j) b))) =
            ((p y : ℝ) : ℂ) * (Qm (lam y) a c * (canonState (lam y) j) c) *
              (starRingEnd ℂ) ((canonState (lam y) j) b) := fun c => by ring
        simp only [this]
        rw [← Finset.sum_mul, ← Finset.mul_sum, Q_canon hq]
        ring
      · rw [if_neg hyy]
        apply Finset.sum_eq_zero
        intro c _
        rw [L25.heraldOut_apply, if_neg hyy, mul_zero]
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h => hz h.1.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Mt_pi (hq : 2 ≤ q) (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (lam : X → ZMod q → ℝ) (hψ : ∀ x, IsSymPSC (ψ x)) (hlam : ∀ x, HasEigenList (ψ x) (lam x))
    (hl : ∀ x j, 0 ≤ lam x j) :
    Mt p ψ lam * (Mt p ψ lam)ᴴ * Mt p ψ lam = Mt p ψ lam := by
  rw [Matrix.mul_assoc]
  ext ⟨k, x⟩ ⟨b, y'⟩
  rw [Matrix.mul_apply]
  simp only [MtHMt hq p ψ lam hψ hlam hl]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
  · by_cases h : x = y' ∧ p x ≠ 0
    · obtain ⟨rfl, hp⟩ := h
      have := congrFun (congrFun (MQ hq (ψ x) (lam x)) k) b
      rw [Matrix.mul_apply] at this
      simp only [Mt, true_and, if_true, hp, ne_eq, not_false_eq_true]
      exact this
    · have h0 : Mt p ψ lam (k, x) (b, y') = 0 := by simp only [Mt]; rw [if_neg h]
      rw [h0]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hxy : x = y'
      · subst hxy
        have hp : ¬ p x ≠ 0 := fun hp => h ⟨rfl, hp⟩
        rw [if_neg (fun h' => hp h'.2), mul_zero]
      · rw [if_neg (fun h' => hxy h'.1), mul_zero]
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro a _
    simp only [Mt]
    rw [if_neg (fun h' => hy h'.1.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end L19

namespace L19

variable {q : ℕ} [NeZero q] {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X]

/-- the component vectors `ψ_{x,u} ⊗ e_x` -/
noncomputable def evec (ψ : X → ZMod q → EuclideanSpace ℂ κ) (x : X) (u : ZMod q) : κ × X → ℂ :=
  fun r => if r.2 = x then ψ x u r.1 else 0

lemma herald_evec (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hψ : ∀ x u, ‖ψ x u‖ = 1)
    (x : X) (u : ZMod q) :
    heraldOut p ψ u *ᵥ evec ψ x u = ((p x : ℝ) : ℂ) • evec ψ x u := by
  ext ⟨k', z'⟩
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, evec]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
  · have hn : ∑ k, (starRingEnd ℂ) (ψ x u k) * ψ x u k = 1 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψ x u)
      rw [hψ x u] at h1
      simp only [PiLp.inner_apply, RCLike.inner_apply] at h1
      calc ∑ k, (starRingEnd ℂ) (ψ x u k) * ψ x u k = ∑ k, ψ x u k * (starRingEnd ℂ) (ψ x u k) :=
            Finset.sum_congr rfl (fun k _ => mul_comm _ _)
        _ = 1 := by rw [h1]; simp
    by_cases hz : z' = x
    · subst hz
      simp only [L25.heraldOut_apply, if_true]
      have : ∀ k, ((p z' : ℝ) : ℂ) * (ψ z' u k' * (starRingEnd ℂ) (ψ z' u k)) * ψ z' u k =
          ((p z' : ℝ) : ℂ) * ψ z' u k' * ((starRingEnd ℂ) (ψ z' u k) * ψ z' u k) := fun k => by ring
      simp only [this]
      rw [← Finset.mul_sum, hn, mul_one]
    · simp only [L25.heraldOut_apply, if_neg hz, zero_mul, Finset.sum_const_zero, mul_zero]
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro k _
    simp only [if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P_evec (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (hψ : ∀ x u, ‖ψ x u‖ = 1)
    (P : Matrix (κ × X) (κ × X) ℂ) (hP : ∀ u, P * heraldOut p ψ u = heraldOut p ψ u)
    (x : X) (hx : p x ≠ 0) (u : ZMod q) : P *ᵥ evec ψ x u = evec ψ x u := by
  have h1 := herald_evec p ψ hψ x u
  have h2 : P *ᵥ (heraldOut p ψ u *ᵥ evec ψ x u) = heraldOut p ψ u *ᵥ evec ψ x u := by
    rw [Matrix.mulVec_mulVec, hP u]
  rw [h1, Matrix.mulVec_smul] at h2
  have hc : ((p x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  exact smul_right_injective _ hc h2

lemma Mt_rep (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (lam : X → ZMod q → ℝ)
    (r : κ × X) (a : ZMod q) (y : X) :
    Mt p ψ lam r (a, y) = if p y ≠ 0 then
      ∑ u, evec ψ y u r * ∑ j, cc (lam y) j * rou q (u * j) * star (fourierFn q j a) else 0 := by
  simp only [Mt, evec]
  by_cases hry : r.2 = y
  · rw [hry]
    by_cases hp : p y ≠ 0
    · rw [if_pos ⟨rfl, hp⟩, if_pos hp, Mm_rep]
      apply Finset.sum_congr rfl; intro u _
      rw [if_pos rfl]
    · rw [if_neg (fun h => hp h.2), if_neg hp]
  · rw [if_neg (fun h => hry h.1)]
    split_ifs
    · symm; apply Finset.sum_eq_zero; intro u _; simp [hry]
    · rfl

lemma Mt_fix (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ) (lam : X → ZMod q → ℝ)
    (hψ : ∀ x u, ‖ψ x u‖ = 1)
    (P : Matrix (κ × X) (κ × X) ℂ) (hP : ∀ u, P * heraldOut p ψ u = heraldOut p ψ u) :
    P * Mt p ψ lam = Mt p ψ lam := by
  ext r ⟨a, y⟩
  rw [Matrix.mul_apply]
  simp only [Mt_rep]
  by_cases hp : p y ≠ 0
  · simp only [if_pos hp]
    have e : ∑ r', P r r' * ∑ u, evec ψ y u r' * ∑ j, cc (lam y) j * rou q (u * j) * star (fourierFn q j a) =
        ∑ u, (P *ᵥ evec ψ y u) r * ∑ j, cc (lam y) j * rou q (u * j) * star (fourierFn q j a) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r' _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [e]
    apply Finset.sum_congr rfl; intro u _
    rw [P_evec p ψ hψ P hP y hp u]
  · simp only [if_neg hp, mul_zero, Finset.sum_const_zero]

end L19

namespace L19

lemma canon_form {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (h : InMq W) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (p : X → ℝ) (lam : X → ZMod q → ℝ)
      (V : Matrix ι (ZMod q × X) ℂ),
      IsProbVec p ∧ (∀ x, IsEigenListVec (lam x)) ∧ V * Vᴴ * V = V ∧
        (∀ j, Vᴴ * V * canonHerald p lam j = canonHerald p lam j) ∧
        (∀ j, W j = V * canonHerald p lam j * Vᴴ) := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨κ, X, _, _, _, _, p, ψ, hH, V₂, hV₂, hP₂, hW⟩ := h
  let lam : X → ZMod q → ℝ := fun x m => (eigenList (gram (ψ x)) m).re
  have hlam : ∀ x, HasEigenList (ψ x) (lam x) := fun x => L25.exists_eigen _ (hH.2 x)
  have hEV : ∀ x, IsEigenListVec (lam x) :=
    fun x => ((lemma_7 hq2).2 (ψ x) (ψ x) (lam x) (hH.2 x) (hH.2 x) (hlam x) (hlam x)).1
  have hl : ∀ x j, 0 ≤ lam x j := fun x j => (hEV x).1 j
  have hψn : ∀ x u, ‖ψ x u‖ = 1 := fun x u => (hH.2 x).1 u
  have hfix := Mt_fix p ψ lam hψn (V₂ᴴ * V₂) hP₂
  have hpi := Mt_pi hq2 p ψ lam hH.2 hlam hl
  have hsupp := Mt_supp hq2 p ψ lam hH.2 hlam hl
  have hconj := Mt_conj hq2 p ψ lam hH.2 hlam hl
  refine ⟨X, inferInstance, inferInstance, p, lam, V₂ * Mt p ψ lam, hH.1, hEV, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc V₂ * Mt p ψ lam * ((Mt p ψ lam)ᴴ * V₂ᴴ) * (V₂ * Mt p ψ lam)
        = V₂ * (Mt p ψ lam * (Mt p ψ lam)ᴴ * ((V₂ᴴ * V₂) * Mt p ψ lam)) := by
          simp only [Matrix.mul_assoc]
      _ = V₂ * Mt p ψ lam := by rw [hfix, hpi]
  · intro j
    rw [Matrix.conjTranspose_mul]
    calc (Mt p ψ lam)ᴴ * V₂ᴴ * (V₂ * Mt p ψ lam) * canonHerald p lam j
        = (Mt p ψ lam)ᴴ * ((V₂ᴴ * V₂) * Mt p ψ lam) * canonHerald p lam j := by
          simp only [Matrix.mul_assoc]
      _ = canonHerald p lam j := by rw [hfix, hsupp]
  · intro j
    rw [hW j, ← hconj j, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

end L19

namespace L11

open L25

variable {q : ℕ} [NeZero q]

/-- the normalized check node over `Fin d` -/
noncomputable def NCg (d : ℕ) {κ : Fin d → Type} [∀ s, Fintype (κ s)] (a : Fin d → ZMod q)
    (V : (s : Fin d) → ZMod q → Matrix (κ s) (κ s) ℂ) :
    ZMod q → Matrix ((s : Fin d) → κ s) ((s : Fin d) → κ s) ℂ :=
  fun c => ((q : ℂ) ^ ((d : ℤ) - 1))⁻¹ •
    ∑ u ∈ (Finset.univ.filter fun u : Fin d → ZMod q => c + ∑ s, u s = 0),
      piKron (fun s => mulChan (V s) (a s) (u s))

lemma normCheck_eq (j : ℕ) (hj : 1 ≤ j) {κ : Fin (j - 1) → Type} [∀ s, Fintype (κ s)]
    (a : Fin (j - 1) → ZMod q) (V : (s : Fin (j - 1)) → ZMod q → Matrix (κ s) (κ s) ℂ) :
    normCheck j a V = NCg (j - 1) a V := by
  funext c
  simp only [normCheck, NCg]
  congr 3
  push_cast [Nat.cast_sub hj]
  ring

lemma mulChan_mulChan (hq : q.Prime) {ι : Type} (W : ZMod q → Matrix ι ι ℂ) (a b : ZMod q) :
    mulChan (mulChan W a) b = mulChan W (b * a) := by
  haveI := Fact.mk hq
  funext l
  simp only [mulChan, mul_inv_rev, mul_assoc]

lemma mulChan_neg_one (hq : q.Prime) {ι : Type} (W : ZMod q → Matrix ι ι ℂ) (c : ZMod q) :
    mulChan W (-1) c = W (-c) := by
  haveI := Fact.mk hq
  simp only [mulChan, inv_neg, inv_one, neg_mul, one_mul]

lemma NCg_one (hq : q.Prime) {κ : Fin 1 → Type} [∀ s, Fintype (κ s)] (a : Fin 1 → ZMod q)
    (V : (s : Fin 1) → ZMod q → Matrix (κ s) (κ s) ℂ) :
    NCg 1 a V = fun c => (mulChan (mulChan (V 0) (a 0)) (-1) c).submatrix finOneEquiv finOneEquiv := by
  funext c
  ext x y
  simp only [NCg, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.sum_apply, smul_eq_mul]
  rw [mulChan_neg_one hq]
  have hset : (Finset.univ.filter fun u : Fin 1 → ZMod q => c + ∑ s, u s = 0) =
      {fun _ => -c} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.sum_univ_one]
    constructor
    · intro h
      funext s
      have hs : s = 0 := Fin.fin_one_eq_zero s
      subst hs
      linear_combination h
    · intro h; rw [h]; ring
  rw [hset, Finset.sum_singleton]
  simp only [piKron]
  rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  norm_num
  rfl

end L11

namespace L11

open L25

variable {q : ℕ} [NeZero q]

lemma NCg_succ (hq : q.Prime) (d : ℕ) {κ : Fin (d + 2) → Type} [∀ s, Fintype (κ s)]
    (a : Fin (d + 2) → ZMod q) (V : (s : Fin (d + 2)) → ZMod q → Matrix (κ s) (κ s) ℂ) :
    NCg (d + 2) a V = fun c => (mulChan (checkComb (mulChan (V 0) (a 0))
      (NCg (d + 1) (fun s => a s.succ) (fun s => V s.succ))) (-1) c).submatrix
        (Fin.consEquiv κ).symm (Fin.consEquiv κ).symm := by
  funext c
  ext x y
  rw [mulChan_neg_one hq]
  simp only [NCg, checkComb, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  -- left side as a double sum
  have hL : ∑ u ∈ (Finset.univ.filter fun u : Fin (d + 2) → ZMod q => c + ∑ s, u s = 0),
      piKron (fun s => mulChan (V s) (a s) (u s)) x y =
      ∑ u₀ : ZMod q, ∑ u' : Fin (d + 1) → ZMod q,
        if (u₀ + c) + ∑ s, u' s = 0 then
          mulChan (V 0) (a 0) u₀ (x 0) (y 0) *
            ∏ s : Fin (d + 1), mulChan (V s.succ) (a s.succ) (u' s) (x s.succ) (y s.succ)
        else 0 := by
    rw [Finset.sum_filter]
    rw [← (Fin.consEquiv (fun _ : Fin (d + 2) => ZMod q)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u₀ _
    apply Finset.sum_congr rfl
    intro u' _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, piKron, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.prod_univ_succ]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; apply h2; linear_combination h1
    · exfalso; apply h1; linear_combination h3
    · rfl
  have hR : ∀ u₀ : ZMod q, ∑ u' ∈ (Finset.univ.filter fun u' : Fin (d + 1) → ZMod q =>
      u₀ - -c + ∑ s, u' s = 0),
      piKron (fun s => mulChan (V s.succ) (a s.succ) (u' s)) (Fin.tail x) (Fin.tail y) =
      ∑ u' : Fin (d + 1) → ZMod q, if (u₀ + c) + ∑ s, u' s = 0 then
        ∏ s : Fin (d + 1), mulChan (V s.succ) (a s.succ) (u' s) (x s.succ) (y s.succ) else 0 := by
    intro u₀
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u' _
    simp only [sub_neg_eq_add, piKron, Fin.tail]
  rw [hL]
  simp only [Fin.consEquiv, Equiv.coe_fn_symm_mk]
  simp only [hR]
  have hpow1 : ((q : ℂ) ^ (((d + 2 : ℕ) : ℤ) - 1))⁻¹ = (1 / (q : ℂ)) * ((q : ℂ) ^ (((d + 1 : ℕ) : ℤ) - 1))⁻¹ := by
    have e1 : (((d + 2 : ℕ) : ℤ) - 1) = (((d + 1 : ℕ) : ℤ) - 1) + 1 := by push_cast; ring
    rw [e1, zpow_add₀ hq0, zpow_one]
    field_simp
  rw [hpow1]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u₀ _
  apply Finset.sum_congr rfl
  intro u' _
  split_ifs <;> ring

end L11

namespace L11

open L25

variable {q : ℕ} [NeZero q]

lemma NCg_inMq (hq : q.Prime) : ∀ (n : ℕ) {κ : Fin (n + 1) → Type} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (a : Fin (n + 1) → ZMod q)
    (V : (s : Fin (n + 1)) → ZMod q → Matrix (κ s) (κ s) ℂ),
    (∀ s, a s ≠ 0) → (∀ s, InMq (V s)) → InMq (NCg (n + 1) a V) := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  have hm1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 one_ne_zero
  intro n
  induction n with
  | zero =>
    intro κ _ _ a V ha hV
    rw [NCg_one hq]
    have h1 := closure_mul hq _ (closure_mul hq _ (hV 0) (a 0) (ha 0)) (-1) hm1
    have := inMq_reindex _ L25.finOneEquiv.symm h1
    simpa using this
  | succ n ih =>
    intro κ _ _ a V ha hV
    rw [NCg_succ hq n a V]
    have hT := ih (fun s => a s.succ) (fun s => V s.succ) (fun s => ha s.succ) (fun s => hV s.succ)
    have h1 := closure_mul hq _ (closure_check hq _ _ (closure_mul hq _ (hV 0) (a 0) (ha 0)) hT) (-1) hm1
    exact inMq_reindex _ (Fin.consEquiv κ) h1

lemma NCg_inMq' (hq : q.Prime) (m : ℕ) (hm : 1 ≤ m) {κ : Fin m → Type} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (a : Fin m → ZMod q)
    (V : (s : Fin m) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (ha : ∀ s, a s ≠ 0) (hV : ∀ s, InMq (V s)) : InMq (NCg m a V) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact NCg_inMq hq n a V ha hV

lemma piKron_inMq (hq : q.Prime) (m : ℕ) (hm : 1 ≤ m) {κ : Fin m → Type} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (V : (s : Fin m) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (hV : ∀ s, InMq (V s)) : InMq (fun c => piKron (fun s => V s c)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact (fold_inMq hq n V hV).1

lemma normCheck_inMq (hq : q.Prime) (j : ℕ) (hj : 2 ≤ j) {κ : Fin (j - 1) → Type}
    [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)] (a : Fin (j - 1) → ZMod q)
    (V : (s : Fin (j - 1)) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (ha : ∀ s, a s ≠ 0) (hV : ∀ s, InMq (V s)) : InMq (normCheck j a V) := by
  rw [normCheck_eq j (by omega)]
  exact NCg_inMq' hq (j - 1) (by omega) a V ha hV

lemma pure_inMq {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) : InMq (pureChan ψ) := by
  refine ⟨ι, Unit, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => 1,
    fun _ => ψ, ⟨⟨fun _ => zero_le_one, by simp⟩, fun _ => hψ⟩, ?_⟩
  let e : ι × Unit ≃ ι := Equiv.prodPUnit ι
  have h : ∀ j, pureChan ψ j = (heraldOut (fun _ : Unit => (1 : ℝ)) (fun _ => ψ) j).submatrix e.symm e.symm := by
    intro j
    ext k k'
    simp only [Matrix.submatrix_apply]
    have : e.symm k = (k, ()) := rfl
    have h' : e.symm k' = (k', ()) := rfl
    rw [this, h', heraldOut_apply]
    simp [pureChan, pureDM]
  refine ⟨RM e, by rw [RM_coiso, Matrix.one_mul], fun j => by rw [RM_iso, Matrix.one_mul],
    fun j => by rw [h j, RM_conj]⟩

end L11

namespace L11

open L25

variable {q : ℕ} [NeZero q]

lemma tree_inMq (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (dv dc : ℕ) (hdv : 2 ≤ dv) (hdc : 2 ≤ dc) :
    ∀ (t : ℕ) (a : RegTraj q dv dc t), InMq (treeChan (pureChan ψ) t (constTree dv dc t) a) := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  intro t
  induction t with
  | zero => intro a; exact pure_inMq ψ hψ
  | succ t ih =>
    intro a
    show InMq (bitComb (pureChan ψ) (fun c => piKron (fun r : Fin (dv - 1) =>
      normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) c)))
    apply closure_bit hq _ _ (pure_inMq ψ hψ)
    apply piKron_inMq hq (dv - 1) (by omega)
    intro r
    apply normCheck_inMq hq dc hdc
    · intro s; exact Units.ne_zero _
    · intro s; exact ih _

lemma err_bounds (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι] (W : ZMod q → Matrix ι ι ℂ)
    (hM : InMq W) : chanFid W ^ 2 / 4 ≤ optErr W ∧ optErr W ≤ ((q : ℝ) - 1) * chanFid W := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨X, i1, i2, p, lam, V, hp, hlam, hV, hsupp, hWV⟩ := L19.canon_form hq W hM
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
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp
    ring
  have hWfun : W = fun j => V * canonHerald p lam j * Vᴴ := funext hWV
  have hT := L18.transported_povm V hV (pgmHerald q X) (L18.pgmHerald_povm hq2 X)
  have hst : succProb (pgmTransported V) (fun j => V * canonHerald p lam j * Vᴴ) =
      succProb (pgmHerald q X) (canonHerald p lam) :=
    L18.succ_transport V hV _ hsupp hherm _
  have hposV : ∀ j, 0 ≤ V * canonHerald p lam j * Vᴴ := fun j =>
    Matrix.nonneg_iff_posSemidef.2
      ((Matrix.nonneg_iff_posSemidef.1 (hpos j)).mul_mul_conjTranspose_same V)
  have hopt : optSucc W = optSucc (canonHerald p lam) := by
    rw [hWfun]
    apply le_antisymm
    · apply L18.optSucc_le
      intro N' hN'
      rw [← L18.succ_pullback V hV _ hsupp N']
      exact L18.le_optSucc _ hpos _ (L18.pullback_povm V hV N' hN')
    · rw [← hsucc, ← hst]
      exact L18.le_optSucc _ hposV _ hT
  have hF : chanFid W = chanFid (canonHerald p lam) :=
    L24.chanFid_iso _ _ ⟨V, hV, hsupp, hWV⟩ hpos
  have hE : optErr W = optErr (canonHerald p lam) := by
    unfold optErr; rw [hopt]
  obtain ⟨-, -, hc, -⟩ := BPQMLDPC.lemma_18 hq p lam hp hlam
  rw [hF, hE]
  exact hc

end L11

namespace T26

open L24 L25 L11

variable {q : ℕ} [NeZero q]

lemma NCg_bound (hq : q.Prime) : ∀ (n : ℕ) {κ : Fin (n + 1) → Type} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (a : Fin (n + 1) → ZMod q)
    (V : (s : Fin (n + 1)) → ZMod q → Matrix (κ s) (κ s) ℂ),
    (∀ s, a s ≠ 0) → (∀ s, InMq (V s)) →
      1 + ((q : ℝ) - 1) * chanFid (NCg (n + 1) a V) ≤ ∏ s, (1 + ((q : ℝ) - 1) * chanFid (V s)) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  have hm1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.2 one_ne_zero
  intro n
  induction n with
  | zero =>
    intro κ _ _ a V ha hV
    rw [NCg_one hq]
    have hM := closure_mul hq _ (closure_mul hq _ (hV 0) (a 0) (ha 0)) (-1) hm1
    have h0 : chanFid (fun c => (mulChan (mulChan (V 0) (a 0)) (-1) c).submatrix L25.finOneEquiv L25.finOneEquiv) =
        chanFid (V 0) := by
      have := chanFid_reindex _ L25.finOneEquiv.symm (inMq_nonneg _ hM)
      simp only [Equiv.symm_symm] at this
      rw [this, chanFid_mul hq _ _ hm1, chanFid_mul hq _ _ (ha 0)]
    rw [h0, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  | succ n ih =>
    intro κ _ _ a V ha hV
    rw [NCg_succ hq n a V]
    have hT := NCg_inMq hq n (fun s => a s.succ) (fun s => V s.succ) (fun s => ha s.succ) (fun s => hV s.succ)
    have hV0 := closure_mul hq _ (hV 0) (a 0) (ha 0)
    have hC := closure_check hq _ _ hV0 hT
    have hM := closure_mul hq _ hC (-1) hm1
    rw [chanFid_reindex _ (Fin.consEquiv κ) (inMq_nonneg _ hM), chanFid_mul hq _ _ hm1]
    obtain ⟨-, hc⟩ := two_bounds hq _ _ hV0 hT
    rw [chanFid_mul hq _ _ (ha 0)] at hc
    have ihb := ih (fun s => a s.succ) (fun s => V s.succ) (fun s => ha s.succ) (fun s => hV s.succ)
    rw [Fin.prod_univ_succ]
    have hF0 := chanFid_nonneg hq2 (V 0)
    have h1 : 0 ≤ 1 + ((q : ℝ) - 1) * chanFid (V 0) := by
      have := mul_nonneg hq1 hF0; linarith
    calc 1 + ((q : ℝ) - 1) * chanFid (checkComb (mulChan (V 0) (a 0))
          (NCg (n + 1) (fun s => a s.succ) fun s => V s.succ))
        ≤ 1 + ((q : ℝ) - 1) * (chanFid (V 0) + chanFid (NCg (n + 1) (fun s => a s.succ) fun s => V s.succ) +
            ((q : ℝ) - 1) * chanFid (V 0) * chanFid (NCg (n + 1) (fun s => a s.succ) fun s => V s.succ)) := by
          have := mul_le_mul_of_nonneg_left hc hq1
          linarith
      _ = (1 + ((q : ℝ) - 1) * chanFid (V 0)) *
            (1 + ((q : ℝ) - 1) * chanFid (NCg (n + 1) (fun s => a s.succ) fun s => V s.succ)) := by ring
      _ ≤ (1 + ((q : ℝ) - 1) * chanFid (V 0)) * ∏ s : Fin (n + 1), (1 + ((q : ℝ) - 1) * chanFid (V s.succ)) :=
          mul_le_mul_of_nonneg_left ihb h1

lemma normCheck_bound (hq : q.Prime) (j : ℕ) (hj : 2 ≤ j) {κ : Fin (j - 1) → Type}
    [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)] (a : Fin (j - 1) → ZMod q)
    (V : (s : Fin (j - 1)) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (ha : ∀ s, a s ≠ 0) (hV : ∀ s, InMq (V s)) :
    1 + ((q : ℝ) - 1) * chanFid (normCheck j a V) ≤ ∏ s, (1 + ((q : ℝ) - 1) * chanFid (V s)) := by
  rw [normCheck_eq j (by omega)]
  have key : ∀ (m : ℕ) (hm : 1 ≤ m) {κ : Fin m → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
      (a : Fin m → ZMod q) (V : (s : Fin m) → ZMod q → Matrix (κ s) (κ s) ℂ),
      (∀ s, a s ≠ 0) → (∀ s, InMq (V s)) →
        1 + ((q : ℝ) - 1) * chanFid (NCg m a V) ≤ ∏ s, (1 + ((q : ℝ) - 1) * chanFid (V s)) := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact NCg_bound hq n
  exact key (j - 1) (by omega) a V ha hV

lemma piKron_bound (hq : q.Prime) (m : ℕ) (hm : 1 ≤ m) {κ : Fin m → Type} [∀ s, Fintype (κ s)]
    [∀ s, DecidableEq (κ s)] (V : (s : Fin m) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (hV : ∀ s, InMq (V s)) :
    chanFid (fun c => piKron (fun s => V s c)) ≤ ((q : ℝ) - 1) ^ (m - 1) * ∏ s, chanFid (V s) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := (BPQMLDPC.lemma_25 hq n V hV).1
  simp only [Nat.add_sub_cancel]
  exact this

end T26

namespace T26

open L24 L25 L11

variable {q : ℕ} [NeZero q]

lemma tree_step (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (dv dc : ℕ) (hdv : 2 ≤ dv) (hdc : 2 ≤ dc)
    (t : ℕ) (a : RegTraj q dv dc (t + 1)) :
    chanFid (treeChan (pureChan ψ) (t + 1) (constTree dv dc (t + 1)) a) ≤
      chanFid (pureChan ψ) * ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1),
        (1 + ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2)) - 1) := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hsub : ∀ r s, InMq (treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) :=
    fun r s => tree_inMq hq ψ hψ dv dc hdv hdc t _
  have hNC : ∀ r : Fin (dv - 1), InMq (normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2)) :=
    fun r => normCheck_inMq hq dc hdc _ _ (fun s => Units.ne_zero _) (fun s => hsub r s)
  have hP := piKron_inMq hq (dv - 1) (by omega) _ hNC
  show chanFid (bitComb (pureChan ψ) (fun c => piKron (fun r : Fin (dv - 1) =>
      normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) c))) ≤ _
  have h1 := (two_bounds hq _ _ (pure_inMq ψ hψ) hP).1
  have h2 := piKron_bound hq (dv - 1) (by omega) _ hNC
  have h3 : ∀ r : Fin (dv - 1), ((q : ℝ) - 1) * chanFid (normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2)) ≤
      ∏ s : Fin (dc - 1), (1 + ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2)) - 1 := by
    intro r
    have := normCheck_bound hq dc hdc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) (fun s => Units.ne_zero _)
      (fun s => hsub r s)
    linarith
  have hF0 := chanFid_nonneg hq2 (pureChan ψ)
  have h4 : ∏ r : Fin (dv - 1), (((q : ℝ) - 1) * chanFid (normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2))) ≤
      ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1),
        (1 + ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2)) - 1) :=
    Finset.prod_le_prod (fun r _ => mul_nonneg hq1 (chanFid_nonneg hq2 _)) (fun r _ => h3 r)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  have e : ((q : ℝ) - 1) ^ (dv - 1) = ((q : ℝ) - 1) * ((q : ℝ) - 1) ^ (dv - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc chanFid (bitComb (pureChan ψ) (fun c => piKron (fun r : Fin (dv - 1) =>
        normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) c)))
      ≤ ((q : ℝ) - 1) * chanFid (pureChan ψ) * chanFid (fun c => piKron (fun r : Fin (dv - 1) =>
        normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2) c)) := h1
    _ ≤ ((q : ℝ) - 1) * chanFid (pureChan ψ) * (((q : ℝ) - 1) ^ (dv - 1 - 1) *
        ∏ r : Fin (dv - 1), chanFid (normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2))) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hq1 hF0)
    _ = chanFid (pureChan ψ) * (((q : ℝ) - 1) ^ (dv - 1) *
        ∏ r : Fin (dv - 1), chanFid (normCheck dc (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) t (constTree dv dc t) (a r s).2))) := by rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hF0

/-- averaging a product over a function space -/
lemma avg_pi {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ x : ι → α, ∏ i, f i (x i) =
      ∏ i, ((Fintype.card α : ℝ)⁻¹ * ∑ y, f i y) := by
  rw [Finset.prod_mul_distrib, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun]
  push_cast
  rw [inv_pow]

end T26

namespace T26

open L24 L25 L11

variable {q : ℕ} [NeZero q]

lemma trajD_nonempty : ∀ (t : ℕ) (D : DTree t), Nonempty (TrajD q t D)
  | 0, _ => ⟨()⟩
  | t + 1, D => ⟨fun r s => (1, Classical.choice (trajD_nonempty t _))⟩

lemma fid_rec (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (dv dc : ℕ) (hdv : 2 ≤ dv) (hdc : 2 ≤ dc)
    (t : ℕ) :
    regFid dv dc ψ (t + 1) ≤
      chanFid (pureChan ψ) * ((1 + ((q : ℝ) - 1) * regFid dv dc ψ t) ^ (dc - 1) - 1) ^ (dv - 1) := by
  have hq2 : 2 ≤ q := hq.two_le
  set B := (ZMod q)ˣ × TrajD q t (constTree dv dc t) with hB
  set g : TrajD q t (constTree dv dc t) → ℝ :=
    fun τ => 1 + ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) τ) with hg
  have hcardA : 0 < (Fintype.card (TrajD q t (constTree dv dc t)) : ℝ) := by
    have := trajD_nonempty (q := q) t (constTree dv dc t)
    exact_mod_cast Fintype.card_pos
  have hcardU : 0 < (Fintype.card (ZMod q)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardB : (Fintype.card B : ℝ) = Fintype.card (ZMod q)ˣ * Fintype.card (TrajD q t (constTree dv dc t)) := by
    show ((Fintype.card ((ZMod q)ˣ × TrajD q t (constTree dv dc t)) : ℕ) : ℝ) = _
    rw [Fintype.card_prod]; push_cast; ring
  -- average of g over B
  have hgB : (Fintype.card B : ℝ)⁻¹ * ∑ β : B, g β.2 = 1 + ((q : ℝ) - 1) * regFid dv dc ψ t := by
    rw [hcardB, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [regFid, trajAvg, hg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    field_simp
  have hcardF : (0 : ℝ) < Fintype.card (Fin (dc - 1) → B) := by
    rw [Fintype.card_fun]; push_cast
    have : (0 : ℝ) < Fintype.card B := by rw [hcardB]; positivity
    positivity
  -- the inner average
  have hin : (Fintype.card (Fin (dc - 1) → B) : ℝ)⁻¹ * ∑ b : Fin (dc - 1) → B, (∏ s, g (b s).2 - 1) =
      (1 + ((q : ℝ) - 1) * regFid dv dc ψ t) ^ (dc - 1) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub,
      inv_mul_cancel₀ hcardF.ne', avg_pi (fun _ : Fin (dc - 1) => fun β : B => g β.2), hgB,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the full average
  have hstep : ∀ a : RegTraj q dv dc (t + 1),
      chanFid (treeChan (pureChan ψ) (t + 1) (constTree dv dc (t + 1)) a) ≤
        chanFid (pureChan ψ) * ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (a r s).2 - 1) :=
    fun a => tree_step hq ψ hψ dv dc hdv hdc t a
  have hcard_eq : Fintype.card (RegTraj q dv dc (t + 1)) = Fintype.card (Fin (dv - 1) → Fin (dc - 1) → B) :=
    Fintype.card_congr (Equiv.refl _)
  have hsum_eq : ∑ a : RegTraj q dv dc (t + 1), ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (a r s).2 - 1) =
      ∑ x : Fin (dv - 1) → Fin (dc - 1) → B, ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (x r s).2 - 1) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  simp only [regFid, trajAvg]
  have hF0 := chanFid_nonneg hq2 (pureChan ψ)
  calc (Fintype.card (TrajD q (t + 1) (constTree dv dc (t + 1))) : ℝ)⁻¹ *
        ∑ a : TrajD q (t + 1) (constTree dv dc (t + 1)),
          chanFid (treeChan (pureChan ψ) (t + 1) (constTree dv dc (t + 1)) a)
      ≤ (Fintype.card (TrajD q (t + 1) (constTree dv dc (t + 1))) : ℝ)⁻¹ *
        ∑ a : TrajD q (t + 1) (constTree dv dc (t + 1)),
          chanFid (pureChan ψ) * ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (a r s).2 - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hstep a)) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = chanFid (pureChan ψ) * ((Fintype.card (Fin (dv - 1) → Fin (dc - 1) → B) : ℝ)⁻¹ *
        ∑ x : Fin (dv - 1) → Fin (dc - 1) → B, ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (x r s).2 - 1)) := by
        rw [← Finset.mul_sum]
        change (Fintype.card (RegTraj q dv dc (t + 1)) : ℝ)⁻¹ * (chanFid (pureChan ψ) *
          ∑ a : RegTraj q dv dc (t + 1), ∏ r : Fin (dv - 1), (∏ s : Fin (dc - 1), g (a r s).2 - 1)) = _
        rw [hcard_eq, hsum_eq]
        ring
    _ = chanFid (pureChan ψ) * ((1 + ((q : ℝ) - 1) * regFid dv dc ψ t) ^ (dc - 1) - 1) ^ (dv - 1) := by
        rw [avg_pi (fun _ : Fin (dv - 1) => fun b : Fin (dc - 1) → B => ∏ s, g (b s).2 - 1), hin,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end T26

namespace T26

open Filter Topology

lemma poly_bound (q : ℝ) (hq : 1 ≤ q) (n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + (q - 1) * x) ^ n - 1 ≤ (n : ℝ) * (q - 1) * q ^ (n - 1) * x := by
  set y := (q - 1) * x with hy
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) hx0
  have hy1 : 1 + y ≤ q := by
    have : (q - 1) * x ≤ (q - 1) * 1 := mul_le_mul_of_nonneg_left hx1 (by linarith)
    linarith
  have hg := geom_sum_mul (1 + y) n
  have hs : ∑ i ∈ Finset.range n, (1 + y) ^ i ≤ (n : ℝ) * q ^ (n - 1) := by
    have : ∀ i ∈ Finset.range n, (1 + y) ^ i ≤ q ^ (n - 1) := by
      intro i hi
      have hi' : i ≤ n - 1 := by
        have := Finset.mem_range.1 hi; omega
      calc (1 + y) ^ i ≤ q ^ i := pow_le_pow_left₀ (by linarith) hy1 i
        _ ≤ q ^ (n - 1) := pow_le_pow_right₀ hq hi'
    calc ∑ i ∈ Finset.range n, (1 + y) ^ i ≤ ∑ i ∈ Finset.range n, q ^ (n - 1) := Finset.sum_le_sum this
      _ = (n : ℝ) * q ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hg]
  have : (1 + y - 1) = y := by ring
  rw [this]
  calc (∑ i ∈ Finset.range n, (1 + y) ^ i) * y ≤ ((n : ℝ) * q ^ (n - 1)) * y :=
        mul_le_mul_of_nonneg_right hs hy0
    _ = (n : ℝ) * (q - 1) * q ^ (n - 1) * x := by rw [hy]; ring

lemma decay_seq (F P : ℕ → ℝ) (FW C Q : ℝ) (k : ℕ) (hk : 2 ≤ k) (hF0 : ∀ t, 0 ≤ F t)
    (hFW : 0 ≤ FW) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hrec : ∀ t, F t ≤ 1 → F (t + 1) ≤ FW * (C * F t) ^ k)
    (hFt : Tendsto F atTop (𝓝 0)) (hP : ∀ t, P t ≤ Q * F t) :
    ∃ A β : ℝ, 0 < A ∧ 0 < β ∧ ∃ ℓ : ℕ, ∀ s : ℕ, P (ℓ + s) ≤ A * Real.exp (-β * (k : ℝ) ^ s) := by
  set K := max 1 (FW * C ^ k) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hKC : FW * C ^ k ≤ K := le_max_right _ _
  -- y_{t+1} ≤ y_t ^ k whenever F t ≤ 1
  have hy : ∀ t, F t ≤ 1 → K * F (t + 1) ≤ (K * F t) ^ k := by
    intro t ht
    have h1 := hrec t ht
    have h2 : FW * (C * F t) ^ k = (FW * C ^ k) * F t ^ k := by rw [mul_pow]; ring
    have h3 : FW * (C * F t) ^ k ≤ K * F t ^ k := by
      rw [h2]; exact mul_le_mul_of_nonneg_right hKC (pow_nonneg (hF0 t) _)
    have h4 : K * K ≤ K ^ k := by
      calc K * K = K ^ 2 := by ring
        _ ≤ K ^ k := pow_le_pow_right₀ hK1 hk
    calc K * F (t + 1) ≤ K * (K * F t ^ k) := mul_le_mul_of_nonneg_left (h1.trans h3) hK0.le
      _ = (K * K) * F t ^ k := by ring
      _ ≤ K ^ k * F t ^ k := mul_le_mul_of_nonneg_right h4 (pow_nonneg (hF0 t) _)
      _ = (K * F t) ^ k := by rw [mul_pow]
  -- choose ℓ with K F_ℓ ≤ e^{-1}
  have hev : ∀ᶠ t in atTop, K * F t < Real.exp (-1) := by
    have : Tendsto (fun t => K * F t) atTop (𝓝 0) := by simpa using hFt.const_mul K
    exact this.eventually (gt_mem_nhds (Real.exp_pos _))
  obtain ⟨ℓ, hℓ⟩ := hev.exists_forall_of_atTop
  have hexp1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have main : ∀ s : ℕ, K * F (ℓ + s) ≤ Real.exp (-(k : ℝ) ^ s) := by
    intro s
    induction s with
    | zero => simpa using (hℓ ℓ le_rfl).le
    | succ s ih =>
      have hFle : F (ℓ + s) ≤ 1 := by
        have : F (ℓ + s) ≤ K * F (ℓ + s) := by
          have := hF0 (ℓ + s)
          nlinarith
        have h2 : Real.exp (-(k : ℝ) ^ s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ (k : ℝ) ^ s := by positivity
          linarith
        linarith
      have h1 := hy (ℓ + s) hFle
      have h0 : 0 ≤ K * F (ℓ + s) := mul_nonneg hK0.le (hF0 _)
      calc K * F (ℓ + (s + 1)) = K * F (ℓ + s + 1) := by rw [Nat.add_succ]
        _ ≤ (K * F (ℓ + s)) ^ k := h1
        _ ≤ (Real.exp (-(k : ℝ) ^ s)) ^ k := pow_le_pow_left₀ h0 ih k
        _ = Real.exp (-(k : ℝ) ^ (s + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [pow_succ]; ring
  refine ⟨Q, 1, hQ, one_pos, ℓ, fun s => ?_⟩
  have h1 := hP (ℓ + s)
  have h2 : F (ℓ + s) ≤ K * F (ℓ + s) := by
    have := hF0 (ℓ + s); nlinarith
  have h3 := main s
  calc P (ℓ + s) ≤ Q * F (ℓ + s) := h1
    _ ≤ Q * Real.exp (-(k : ℝ) ^ s) := mul_le_mul_of_nonneg_left (h2.trans h3) hQ.le
    _ = Q * Real.exp (-1 * (k : ℝ) ^ s) := by ring_nf

end T26

namespace AB

open Filter Topology

noncomputable def S (x : ℝ) : ℝ := ∑ i ∈ Finset.range 11, (1 + 2 * x) ^ i

lemma geom (x : ℝ) : (1 + 2 * x) ^ 11 - 1 = 2 * x * S x := by
  have := geom_sum_mul (1 + 2 * x) 11
  rw [← this, S]; ring

lemma S_pos (x : ℝ) (hx : 0 ≤ x) : 1 ≤ S x := by
  unfold S
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ Finset.range 10, (1 + 2 * x) ^ (i + 1) :=
    Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith) _)
  linarith

lemma S_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : S x ≤ S y := by
  unfold S
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (by linarith) (by linarith) i

lemma S_strict (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : S x < S y := by
  unfold S
  apply Finset.sum_lt_sum
  · intro i _
    exact pow_le_pow_left₀ (by linarith) (by linarith) i
  · refine ⟨1, by simp, ?_⟩
    simp only [pow_one]
    linarith

lemma T_eq (x : ℝ) : ((1 + 2 * x) ^ 11 - 1) ^ 2 = 4 * x ^ 2 * S x ^ 2 := by
  rw [geom]; ring

lemma unique_aux (x c : ℝ) (hx : 0 < x) (hxc : x < c) : 4 * x * S x ^ 2 < 4 * c * S c ^ 2 := by
  have hS := S_strict x c hx.le hxc
  have hS0 := S_pos x hx.le
  have h3 : S x ^ 2 < S c ^ 2 := pow_lt_pow_left₀ hS (by linarith) two_ne_zero
  have h4 : 0 < S c ^ 2 := by have := S_pos c (by linarith); positivity
  calc 4 * x * S x ^ 2 < 4 * x * S c ^ 2 := mul_lt_mul_of_pos_left h3 (by linarith)
    _ < 4 * c * S c ^ 2 := mul_lt_mul_of_pos_right (by linarith) h4

lemma key_fp (y : ℝ) (hy : 0 < y) (hT : ((1 + 2 * y) ^ 11 - 1) ^ 2 = y) : 4 * y * S y ^ 2 = 1 := by
  rw [T_eq] at hT
  have h : y * (4 * y * S y ^ 2 - 1) = 0 := by linear_combination hT
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

lemma fixed_point :
    ∃ δs : ℝ, 0 < δs ∧ ((1 + 2 * δs) ^ 11 - 1) ^ 2 = δs ∧
      (∀ x : ℝ, 0 < x → ((1 + 2 * x) ^ 11 - 1) ^ 2 = x → x = δs) ∧ (19 / 10000 : ℝ) < δs ∧
      (198552 : ℝ) / 10 ^ 8 < δs ∧ δs < (198553 : ℝ) / 10 ^ 8 := by
  have hab : (198552 : ℝ) / 10 ^ 8 ≤ (198553 : ℝ) / 10 ^ 8 := by norm_num
  have hcont : ContinuousOn (fun x : ℝ => ((1 + 2 * x) ^ 11 - 1) ^ 2 - x)
      (Set.Icc ((198552 : ℝ) / 10 ^ 8) ((198553 : ℝ) / 10 ^ 8)) := by
    apply Continuous.continuousOn; fun_prop
  have ha : ((1 + 2 * ((198552 : ℝ) / 10 ^ 8)) ^ 11 - 1) ^ 2 - (198552 : ℝ) / 10 ^ 8 < 0 := by norm_num
  have hb : 0 < ((1 + 2 * ((198553 : ℝ) / 10 ^ 8)) ^ 11 - 1) ^ 2 - (198553 : ℝ) / 10 ^ 8 := by norm_num
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab hcont ⟨ha, hb⟩
  have hc0' : ((1 + 2 * c) ^ 11 - 1) ^ 2 = c := by
    have : ((1 + 2 * c) ^ 11 - 1) ^ 2 - c = 0 := hc0
    linarith
  have hpos : (0 : ℝ) < (198552 : ℝ) / 10 ^ 8 := by norm_num
  have hcpos : 0 < c := lt_trans hpos hc.1
  refine ⟨c, hcpos, hc0', ?_, ?_, hc.1, hc.2⟩
  · intro x hx hTx
    have h1 := key_fp x hx hTx
    have h2 := key_fp c hcpos hc0'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := unique_aux x c hx hlt; linarith
    · have := unique_aux c x hcpos hgt; linarith
  · have : (19 / 10000 : ℝ) < (198552 : ℝ) / 10 ^ 8 := by norm_num
    exact lt_trans this hc.1

end AB

namespace AB

open Filter Topology

lemma chanFid_le_one {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) : chanFid (pureChan ψ) ≤ 1 := by
  have hlam := L25.exists_eigen ψ hψ
  rw [(lemma_8 hq2 ψ _ hψ hlam).2]
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have h1 : ∀ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖ ≤ 1 := by
    intro u _
    have := norm_inner_le_norm (𝕜 := ℂ) (ψ 0) (ψ u)
    rw [hψ.1 0, hψ.1 u, mul_one] at this
    simpa [gram] using this
  have h2 : ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖ ≤ (q : ℝ) - 1 := by
    calc ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖
        ≤ ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), (1 : ℝ) := Finset.sum_le_sum h1
      _ = (q : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ZMod.card, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by have := NeZero.ne q; omega)]
        simp
  rw [one_div, inv_mul_le_iff₀ hq1, mul_one]
  exact h2

lemma T_le (x δ : ℝ) (hx0 : 0 ≤ x) (hxd : x ≤ δ) (hδ : 0 < δ) :
    ((1 + 2 * x) ^ 11 - 1) ^ 2 ≤ (((1 + 2 * δ) ^ 11 - 1) / δ) ^ 2 * x ^ 2 := by
  rw [T_eq, geom]
  have e : 2 * δ * S δ / δ = 2 * S δ := by field_simp
  rw [e]
  have h1 := S_mono x δ hx0 hxd
  have h0 := S_pos x hx0
  have h2 : S x ^ 2 ≤ S δ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

lemma iterate (F : ℕ → ℝ) (ν δ : ℝ) (hν : 0 < ν) (hνδ : ν * δ < 1) (hF0 : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, F t ≤ δ → F (t + 1) ≤ ν * F t ^ 2) (t : ℕ) (ht : F t ≤ δ) :
    ∀ s : ℕ, F (t + s) ≤ δ ∧ F (t + s) ≤ ν⁻¹ * (ν * F t) ^ (2 ^ s) := by
  intro s
  induction s with
  | zero =>
    refine ⟨by simpa using ht, ?_⟩
    simp only [add_zero, pow_zero, pow_one]
    rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
  | succ s ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := hstep (t + s) h1
    have h0 := hF0 (t + s)
    rw [← add_assoc]
    constructor
    · have : ν * F (t + s) ^ 2 ≤ F (t + s) := by
        have : ν * F (t + s) ≤ ν * δ := mul_le_mul_of_nonneg_left h1 hν.le
        nlinarith
      linarith
    · calc F (t + s + 1) ≤ ν * F (t + s) ^ 2 := h3
        _ ≤ ν * (ν⁻¹ * (ν * F t) ^ (2 ^ s)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h2 2) hν.le
        _ = ν⁻¹ * (ν * F t) ^ (2 ^ (s + 1)) := by
            have e : (ν * F t) ^ (2 ^ (s + 1)) = ((ν * F t) ^ (2 ^ s)) ^ 2 := by
              rw [pow_succ 2 s, pow_mul]
            rw [e]
            field_simp

end AB

namespace AB

open Filter Topology

lemma avg_bounds {q : ℕ} [NeZero q] (hq : q.Prime) {dv dc : ℕ} (hdv : 2 ≤ dv) (hdc : 2 ≤ dc)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ)
    (t : ℕ) : 0 ≤ regFid dv dc ψ t ∧ 0 ≤ regErr dv dc ψ t ∧
      regErr dv dc ψ t ≤ ((q : ℝ) - 1) * regFid dv dc ψ t := by
  have hq2 : 2 ≤ q := hq.two_le
  have hpt : ∀ a : RegTraj q dv dc t,
      chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a) ^ 2 / 4 ≤
          optErr (treeChan (pureChan ψ) t (constTree dv dc t) a) ∧
        optErr (treeChan (pureChan ψ) t (constTree dv dc t) a) ≤
          ((q : ℝ) - 1) * chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a) :=
    fun a => L11.err_bounds hq _ (L11.tree_inMq hq ψ hψ dv dc hdv hdc t a)
  simp only [regFid, regErr, trajAvg]
  set N := (Fintype.card (TrajD q t (constTree dv dc t)) : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · apply mul_nonneg (inv_nonneg.2 hN0)
    apply Finset.sum_nonneg
    intro a _
    exact L25.chanFid_nonneg hq2 _
  · apply mul_nonneg (inv_nonneg.2 hN0)
    apply Finset.sum_nonneg
    intro a _
    have := (hpt a).1
    have : 0 ≤ chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a) ^ 2 / 4 := by positivity
    linarith
  · have hs : ∑ a : TrajD q t (constTree dv dc t), optErr (treeChan (pureChan ψ) t (constTree dv dc t) a) ≤
        ((q : ℝ) - 1) * ∑ a : TrajD q t (constTree dv dc t),
          chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => (hpt a).2)
    calc N⁻¹ * ∑ a : TrajD q t (constTree dv dc t), optErr (treeChan (pureChan ψ) t (constTree dv dc t) a)
        ≤ N⁻¹ * (((q : ℝ) - 1) * ∑ a : TrajD q t (constTree dv dc t),
            chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a)) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hN0)
      _ = ((q : ℝ) - 1) * (N⁻¹ * ∑ a : TrajD q t (constTree dv dc t),
            chanFid (treeChan (pureChan ψ) t (constTree dv dc t) a)) := by ring

lemma stepA {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (t : ℕ) :
    regFid 3 12 ψ (t + 1) ≤ chanFid (pureChan ψ) * ((1 + 2 * regFid 3 12 ψ t) ^ 11 - 1) ^ 2 ∧
      chanFid (pureChan ψ) * ((1 + 2 * regFid 3 12 ψ t) ^ 11 - 1) ^ 2 ≤
        ((1 + 2 * regFid 3 12 ψ t) ^ 11 - 1) ^ 2 := by
  have hq : Nat.Prime 3 := by norm_num
  have h := T26.fid_rec hq ψ hψ 3 12 (by norm_num) (by norm_num) t
  have e : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [e] at h
  refine ⟨by simpa using h, ?_⟩
  have h1 := chanFid_le_one (q := 3) (by norm_num) ψ hψ
  have h2 : 0 ≤ ((1 + 2 * regFid 3 12 ψ t) ^ 11 - 1) ^ 2 := sq_nonneg _
  exact mul_le_of_le_one_left h2 h1

end AB

/-- arXiv:2609.05857v2, Appendix B, p. 36 (finite-iteration criterion): for symmetric ternary PSCs
and the `(3, 12)`-regular ensemble, with `T(x) = ((1 + 2x)^{11} − 1)²`, `δ = 1.9·10⁻³`,
`ν_δ = (((1 + 2δ)^{11} − 1)/δ)²` and `β_δ = −log(ν_δ δ)`:
(a) `F_{t+1}(W) ≤ F(W)((1 + 2F_t(W))^{11} − 1)² ≤ ((1 + 2F_t(W))^{11} − 1)²` (Eq. (27));
(b) `T` has a unique positive fixed point `δ⋆` (`δ⋆ ≈ 1.98552·10⁻³`), and `δ < δ⋆`;
(c) `ν_δ δ < 1` (`ν_δ δ ≈ 0.955286`) and `β_δ > 0`;
(d) whenever `0 ≤ F_t(W) ≤ δ`: `F_{t+1}(W) ≤ ν_δ F_t(W)² ≤ (ν_δ δ)F_t(W) ≤ F_t(W) ≤ δ`, and for every
`s ≥ 0`, `F_{t+s}(W) ≤ ν_δ⁻¹(ν_δ F_t(W))^{2^s} ≤ ν_δ⁻¹ exp(−β_δ 2^s)`;
(e) if `F_t(W) ≤ δ` for some `t`, then `W ∈ Reg_BPQM(3, 12)`. -/
theorem solution :
    let T : ℝ → ℝ := fun x => ((1 + 2 * x) ^ 11 - 1) ^ 2
    let δ : ℝ := 19 / 10000
    let ν : ℝ := (((1 + 2 * δ) ^ 11 - 1) / δ) ^ 2
    let β : ℝ := -Real.log (ν * δ)
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      ∀ t : ℕ, regFid 3 12 ψ (t + 1) ≤ chanFid (pureChan ψ) * T (regFid 3 12 ψ t) ∧
        chanFid (pureChan ψ) * T (regFid 3 12 ψ t) ≤ T (regFid 3 12 ψ t)) ∧
    (∃ δs : ℝ, 0 < δs ∧ T δs = δs ∧ (∀ x : ℝ, 0 < x → T x = x → x = δs) ∧ δ < δs ∧
      (198552 : ℝ) / 10 ^ 8 < δs ∧ δs < (198553 : ℝ) / 10 ^ 8) ∧
    (ν * δ < 1 ∧ (955285 : ℝ) / 10 ^ 6 < ν * δ ∧ ν * δ < (955287 : ℝ) / 10 ^ 6 ∧ 0 < β) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      ∀ t : ℕ, regFid 3 12 ψ t ≤ δ →
        (regFid 3 12 ψ (t + 1) ≤ ν * regFid 3 12 ψ t ^ 2 ∧
          ν * regFid 3 12 ψ t ^ 2 ≤ (ν * δ) * regFid 3 12 ψ t ∧
          (ν * δ) * regFid 3 12 ψ t ≤ regFid 3 12 ψ t) ∧
        ∀ s : ℕ, regFid 3 12 ψ (t + s) ≤ ν⁻¹ * (ν * regFid 3 12 ψ t) ^ (2 ^ s) ∧
          ν⁻¹ * (ν * regFid 3 12 ψ t) ^ (2 ^ s) ≤ ν⁻¹ * Real.exp (-β * 2 ^ s)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      (∃ t : ℕ, regFid 3 12 ψ t ≤ δ) → RegBPQM 3 12 ψ) := by
  intro T δ ν β
  have hδ : δ = 19 / 10000 := rfl
  have hν : ν = (((1 + 2 * δ) ^ 11 - 1) / δ) ^ 2 := rfl
  have hβ : β = -Real.log (ν * δ) := rfl
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  have hνδ1 : ν * δ < 1 := by rw [hν, hδ]; norm_num
  have hνδl : (955285 : ℝ) / 10 ^ 6 < ν * δ := by rw [hν, hδ]; norm_num
  have hνδu : ν * δ < (955287 : ℝ) / 10 ^ 6 := by rw [hν, hδ]; norm_num
  have hνδ0 : 0 < ν * δ := lt_trans (by norm_num) hνδl
  have hν0 : 0 < ν := by
    by_contra h
    have h' : ν ≤ 0 := le_of_not_gt h
    have : ν * δ ≤ 0 := by nlinarith
    linarith
  have hβ0 : 0 < β := by
    rw [hβ]
    have := Real.log_neg hνδ0 hνδ1
    linarith
  have hexpβ : Real.exp (-β) = ν * δ := by
    rw [hβ, neg_neg, Real.exp_log hνδ0]
  -- the one-step bound below δ
  have hstep : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι),
      IsSymPSC ψ → ∀ t, regFid 3 12 ψ t ≤ δ → regFid 3 12 ψ (t + 1) ≤ ν * regFid 3 12 ψ t ^ 2 := by
    intro ι _ _ ψ hψ t ht
    obtain ⟨h1, h2⟩ := AB.stepA ψ hψ t
    have h0 := (AB.avg_bounds (q := 3) (by norm_num) (dv := 3) (dc := 12) (by norm_num) (by norm_num) ψ hψ t).1
    have h3 := AB.T_le (regFid 3 12 ψ t) δ h0 ht hδ0
    rw [← hν] at h3
    linarith
  refine ⟨?_, ?_, ⟨hνδ1, hνδl, hνδu, hβ0⟩, ?_, ?_⟩
  · intro ι _ _ ψ hψ t
    exact AB.stepA ψ hψ t
  · obtain ⟨δs, h1, h2, h3, h4, h5, h6⟩ := AB.fixed_point
    exact ⟨δs, h1, h2, h3, by rw [hδ]; exact h4, h5, h6⟩
  · intro ι _ _ ψ hψ t ht
    have hF0 : ∀ t, 0 ≤ regFid 3 12 ψ t := fun t =>
      (AB.avg_bounds (q := 3) (by norm_num) (dv := 3) (dc := 12) (by norm_num) (by norm_num) ψ hψ t).1
    have hit := AB.iterate (regFid 3 12 ψ) ν δ hν0 hνδ1 hF0 (hstep ι ψ hψ) t ht
    have h0 := hF0 t
    refine ⟨⟨hstep ι ψ hψ t ht, ?_, ?_⟩, fun s => ⟨(hit s).2, ?_⟩⟩
    · have : ν * regFid 3 12 ψ t ≤ ν * δ := mul_le_mul_of_nonneg_left ht hν0.le
      nlinarith
    · have : ν * δ * regFid 3 12 ψ t ≤ 1 * regFid 3 12 ψ t :=
        mul_le_mul_of_nonneg_right hνδ1.le h0
      linarith
    · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hν0.le)
      have h1 : ν * regFid 3 12 ψ t ≤ Real.exp (-β) := by
        rw [hexpβ]; exact mul_le_mul_of_nonneg_left ht hν0.le
      have h2 : 0 ≤ ν * regFid 3 12 ψ t := mul_nonneg hν0.le h0
      calc (ν * regFid 3 12 ψ t) ^ (2 ^ s) ≤ (Real.exp (-β)) ^ (2 ^ s) := pow_le_pow_left₀ h2 h1 _
        _ = Real.exp (-β * 2 ^ s) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · intro ι _ _ ψ hψ ⟨t, ht⟩
    have hb := fun t => AB.avg_bounds (q := 3) (by norm_num) (dv := 3) (dc := 12) (by norm_num)
      (by norm_num) ψ hψ t
    have hF0 : ∀ t, 0 ≤ regFid 3 12 ψ t := fun t => (hb t).1
    have hit := AB.iterate (regFid 3 12 ψ) ν δ hν0 hνδ1 hF0 (hstep ι ψ hψ) t ht
    -- the bound tends to zero
    have hlim : Tendsto (fun s : ℕ => ν⁻¹ * Real.exp (-β * 2 ^ s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℕ => β * (2 : ℝ) ^ s) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hβ0
      have h2 : Tendsto (fun s : ℕ => Real.exp (-(β * (2 : ℝ) ^ s))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have h3 := h2.const_mul ν⁻¹
      simp only [mul_zero] at h3
      refine h3.congr (fun s => ?_)
      simp only [Function.comp, neg_mul]
    have hbd : ∀ s, regFid 3 12 ψ (s + t) ≤ ν⁻¹ * Real.exp (-β * 2 ^ s) := by
      intro s
      have h0 := hF0 t
      have h1 : ν * regFid 3 12 ψ t ≤ Real.exp (-β) := by
        rw [hexpβ]; exact mul_le_mul_of_nonneg_left ht hν0.le
      have h2 : 0 ≤ ν * regFid 3 12 ψ t := mul_nonneg hν0.le h0
      rw [add_comm]
      calc regFid 3 12 ψ (t + s) ≤ ν⁻¹ * (ν * regFid 3 12 ψ t) ^ (2 ^ s) := (hit s).2
        _ ≤ ν⁻¹ * (Real.exp (-β)) ^ (2 ^ s) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 _) (inv_nonneg.2 hν0.le)
        _ = ν⁻¹ * Real.exp (-β * 2 ^ s) := by
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hFs : Tendsto (fun s => regFid 3 12 ψ (s + t)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun s => hF0 _) hbd
    have hF : Tendsto (regFid 3 12 ψ) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat t).1 hFs
    refine ⟨hψ, hF, ?_⟩
    have h2 : Tendsto (fun t => (((3 : ℕ) : ℝ) - 1) * regFid 3 12 ψ t) atTop (𝓝 0) := by
      simpa using hF.const_mul (((3 : ℕ) : ℝ) - 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun t => (hb t).2.1)
      (fun t => (hb t).2.2)
