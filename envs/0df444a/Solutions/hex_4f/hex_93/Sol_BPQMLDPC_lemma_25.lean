-- Prove2me | solution 1 for BPQMLDPC.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:06:39.006483+00:00
-- url     : https://prove2.me/submissions/e52f16b0-dce6-46a0-9cfd-d37c8d858501

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Theorems.hex_a8.hex_82.Thm_QaryBPQM_lemma_25
import Theorems.hex_c3.hex_07.Thm_BPQMLDPC_lemma_16
import Theorems.hex_41.hex_16.Thm_BPQMLDPC_lemma_24
import Theorems.hex_c9.hex_8f.Thm_QaryBPQM_lemma_12
import Theorems.hex_bf.hex_18.Thm_QaryBPQM_lemma_13
import Theorems.hex_0c.hex_2e.Thm_QaryBPQM_lemma_19

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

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

lemma fold_bounds {q : ℕ} [NeZero q] (hq : q.Prime) : ∀ (n : ℕ) {κ : Fin (n + 1) → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ), (∀ i, InMq (W i)) →
      chanFid (bitFold W) ≤ ((q : ℝ) - 1) ^ n * ∏ i, chanFid (W i) ∧
        1 + ((q : ℝ) - 1) * chanFid (checkFold n W) ≤ ∏ i, (1 + ((q : ℝ) - 1) * chanFid (W i)) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  intro n
  induction n with
  | zero =>
    intro κ _ _ W hW
    have h0 : chanFid (fun l => (W 0 l).submatrix finOneEquiv finOneEquiv) = chanFid (W 0) := by
      have := chanFid_reindex (W 0) finOneEquiv.symm (inMq_nonneg _ (hW 0))
      simpa using this
    rw [bitFold_zero, checkFold_zero, h0, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.prod_univ_succ,
      Fin.prod_univ_zero, pow_zero, one_mul, mul_one, mul_one]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    intro κ _ _ W hW
    obtain ⟨ihb, ihc⟩ := ih (fun i : Fin (n + 1) => W i.succ) (fun i => hW i.succ)
    obtain ⟨hbT, hcT⟩ := fold_inMq hq n (fun i : Fin (n + 1) => W i.succ) (fun i => hW i.succ)
    have hF0 := chanFid_nonneg hq2 (W 0)
    have hFT := chanFid_nonneg hq2 (bitFold (fun i : Fin (n + 1) => W i.succ))
    have hFC := chanFid_nonneg hq2 (checkFold n (fun i : Fin (n + 1) => W i.succ))
    obtain ⟨hb, -⟩ := two_bounds hq (W 0) (bitFold (fun i : Fin (n + 1) => W i.succ)) (hW 0) hbT
    obtain ⟨-, hc⟩ := two_bounds hq (W 0) (checkFold n (fun i : Fin (n + 1) => W i.succ)) (hW 0) hcT
    constructor
    · rw [bitFold_succ, chanFid_reindex _ (Fin.consEquiv κ)
        (inMq_nonneg _ (closure_bit hq _ _ (hW 0) hbT)), Fin.prod_univ_succ]
      calc chanFid (bitComb (W 0) (bitFold (fun i : Fin (n + 1) => W i.succ)))
          ≤ ((q : ℝ) - 1) * chanFid (W 0) * chanFid (bitFold (fun i : Fin (n + 1) => W i.succ)) := hb
        _ ≤ ((q : ℝ) - 1) * chanFid (W 0) * (((q : ℝ) - 1) ^ n * ∏ i : Fin (n + 1), chanFid (W i.succ)) :=
            mul_le_mul_of_nonneg_left ihb (mul_nonneg hq1 hF0)
        _ = ((q : ℝ) - 1) ^ (n + 1) * (chanFid (W 0) * ∏ i : Fin (n + 1), chanFid (W i.succ)) := by
            ring
    · rw [checkFold_succ, chanFid_reindex _ (Fin.consEquiv κ)
        (inMq_nonneg _ (closure_check hq _ _ (hW 0) hcT)), Fin.prod_univ_succ]
      have h1 : 0 ≤ 1 + ((q : ℝ) - 1) * chanFid (W 0) := by
        have := mul_nonneg hq1 hF0; linarith
      calc 1 + ((q : ℝ) - 1) * chanFid (checkComb (W 0) (checkFold n (fun i : Fin (n + 1) => W i.succ)))
          ≤ 1 + ((q : ℝ) - 1) * (chanFid (W 0) + chanFid (checkFold n (fun i : Fin (n + 1) => W i.succ)) +
              ((q : ℝ) - 1) * chanFid (W 0) * chanFid (checkFold n (fun i : Fin (n + 1) => W i.succ))) := by
            have := mul_le_mul_of_nonneg_left hc hq1
            linarith
        _ = (1 + ((q : ℝ) - 1) * chanFid (W 0)) *
              (1 + ((q : ℝ) - 1) * chanFid (checkFold n (fun i : Fin (n + 1) => W i.succ))) := by ring
        _ ≤ (1 + ((q : ℝ) - 1) * chanFid (W 0)) *
              ∏ i : Fin (n + 1), (1 + ((q : ℝ) - 1) * chanFid (W i.succ)) :=
            mul_le_mul_of_nonneg_left ihc h1

end folds

end L25

/-- arXiv:2609.05857v2, Lemma 25, p. 23: for `W_1, …, W_d ∈ M_q` (`d = n + 1 ≥ 1`),
`F(W_1 ⊛ ⋯ ⊛ W_d) ≤ (q − 1)^{d−1} Π_i F(W_i)` and
`1 + (q − 1)F(W_1 ⊞ ⋯ ⊞ W_d) ≤ Π_i (1 + (q − 1)F(W_i))`, the d-fold check node being the binary
check node of Definition 11 folded from the right as in the proof. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) (n : ℕ) {κ : Fin (n + 1) → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) (hW : ∀ i, InMq (W i)) :
    chanFid (bitFold W) ≤ ((q : ℝ) - 1) ^ n * ∏ i, chanFid (W i) ∧
      1 + ((q : ℝ) - 1) * chanFid (checkFold n W) ≤ ∏ i, (1 + ((q : ℝ) - 1) * chanFid (W i)) := L25.fold_bounds hq n W hW
