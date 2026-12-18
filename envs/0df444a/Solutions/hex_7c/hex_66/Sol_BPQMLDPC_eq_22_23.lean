-- Prove2me | solution 1 for BPQMLDPC.eq_22_23
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T01:41:24.314488+00:00
-- url     : https://prove2.me/submissions/f2ed2770-0e4c-40b8-9b5e-c1fcbcc87de4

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

namespace T26b
lemma trajD_nonempty {q : ℕ} : ∀ (t : ℕ) (D : DTree t), Nonempty (TrajD q t D)
  | 0, _ => ⟨()⟩
  | t + 1, D => ⟨fun r s => (1, Classical.choice (trajD_nonempty t _))⟩
end T26b

namespace D24

open Filter Topology

/-- the check node of degree one: `q · 1{c = 0}` -/
lemma nc_one {q : ℕ} [NeZero q] (j : ℕ) (hj : j = 1) {κ : Fin (j - 1) → Type}
    [∀ s, Fintype (κ s)]
    (a : Fin (j - 1) → ZMod q) (V : (s : Fin (j - 1)) → ZMod q → Matrix (κ s) (κ s) ℂ)
    (c : ZMod q) (x y : (s : Fin (j - 1)) → κ s) :
    normCheck j a V c x y = if c = 0 then (q : ℂ) else 0 := by
  subst hj
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun s => absurd s.isLt (by simp)⟩
  simp only [normCheck, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hprod : ∀ u : Fin (1 - 1) → ZMod q,
      piKron (fun s => mulChan (V s) (a s) (u s)) x y = 1 := by
    intro u
    simp only [piKron]
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  simp only [hprod]
  have hsum : ∀ u : Fin (1 - 1) → ZMod q, ∑ s, u s = 0 := by
    intro u; rw [Finset.univ_eq_empty, Finset.sum_empty]
  simp only [hsum, add_zero]
  have hpow : ((q : ℂ) ^ (((1 : ℕ) : ℤ) - 2))⁻¹ = (q : ℂ) := by
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    norm_num
  rw [hpow]
  by_cases hc : c = 0
  · subst hc
    simp only [if_true]
    rw [Finset.filter_true_of_mem (fun u _ => by simp), Finset.sum_const, Finset.card_univ,
      Fintype.card_unique]
    simp
  · simp [hc]

end D24

namespace D24

open Filter Topology

/-- the degree tree: a root of degree `3` whose two check branches have degree `1` -/
def Dstar : DTree 1 := DTree.mk' 3 (fun _ => ⟨1, fun _ => ()⟩)

section tree

variable {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ZMod q → EuclideanSpace ℂ ι) (D : DTree 1)

/-- the check part of the depth-one tree channel -/
noncomputable def Pc (a : TrajD q 1 D) (c : ZMod q) :=
  piKron (fun r : Fin (D.vdeg - 1) =>
    normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) c)

/-- the scalar value of every entry of `Pc` -/
noncomputable def rr (c : ZMod q) : ℝ := (if c = 0 then (q : ℝ) else 0) ^ (D.vdeg - 1)

lemma rr_nonneg (c : ZMod q) : 0 ≤ rr (q := q) D c := by
  unfold rr
  apply pow_nonneg
  split_ifs <;> positivity

lemma Pc_entry (hb : ∀ r, (D.br r).1 = 1) (a : TrajD q 1 D) (c : ZMod q) (x y) :
    Pc ψ D a c x y = ((rr (q := q) D c : ℝ) : ℂ) := by
  simp only [Pc, piKron]
  have h1 : ∀ r : Fin (D.vdeg - 1),
      normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) c (x r) (y r) =
      if c = 0 then (q : ℂ) else 0 := fun r => nc_one _ (hb r) _ _ c (x r) (y r)
  rw [Finset.prod_congr rfl (fun r _ => h1 r), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold rr
  push_cast
  split_ifs <;> simp

lemma Pc_eq (hb : ∀ r, (D.br r).1 = 1) (a : TrajD q 1 D) (c : ZMod q) :
    Pc ψ D a c = Matrix.vecMulVec (fun _ => ((Real.sqrt (rr (q := q) D c) : ℝ) : ℂ))
      (star (fun _ => ((Real.sqrt (rr (q := q) D c) : ℝ) : ℂ))) := by
  ext x y
  rw [Pc_entry ψ D hb, Matrix.vecMulVec_apply]
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (rr_nonneg D c)]

lemma T_eq (a : TrajD q 1 D) :
    treeChan (pureChan ψ) 1 D a = bitComb (pureChan ψ) (Pc ψ D a) := rfl

lemma T_nonneg (hb : ∀ r, (D.br r).1 = 1) (a : TrajD q 1 D) (j : ZMod q) :
    0 ≤ treeChan (pureChan ψ) 1 D a j := by
  rw [T_eq]
  apply L24.bit_nonneg
  · intro j; exact L24.pureDM_nonneg _
  · intro j; rw [Pc_eq ψ D hb]
    exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_vecMulVec_self_star _)

lemma card_X (hb : ∀ r, (D.br r).1 = 1) :
    Fintype.card ((r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
      TOutD ι 0 ((D.br r).2 s)) = 1 := by
  rw [Fintype.card_pi]
  apply Finset.prod_eq_one
  intro r _
  haveI : IsEmpty (Fin ((D.br r).1 - 1)) := ⟨fun s => by have h1 := s.isLt; have h2 := hb r; omega⟩
  rw [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]

lemma T_trace (hψ : ∀ u, ‖ψ u‖ = 1) (hb : ∀ r, (D.br r).1 = 1) (a : TrajD q 1 D) :
    (treeChan (pureChan ψ) 1 D a 0).trace = ((rr (q := q) D 0 : ℝ) : ℂ) := by
  rw [T_eq]
  show (pureChan ψ 0 ⊗ₖ Pc ψ D a 0).trace = _
  rw [Matrix.trace_kronecker]
  have h1 : (pureChan ψ 0).trace = 1 := by
    show ∑ i, (ψ 0) i * (starRingEnd ℂ) ((ψ 0) i) = 1
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψ 0)
    rw [hψ 0] at h
    simp only [PiLp.inner_apply, RCLike.inner_apply] at h
    rw [h]; simp
  have h2 : (Pc ψ D a 0).trace = ((rr (q := q) D 0 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag]
    simp only [Pc_entry ψ D hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_X D hb]
    simp
  rw [h1, h2, one_mul]

lemma optErr_le (hψ : ∀ u, ‖ψ u‖ = 1) (hb : ∀ r, (D.br r).1 = 1) (a : TrajD q 1 D) :
    optErr (treeChan (pureChan ψ) 1 D a) ≤ 1 - (1 / (q : ℝ)) * rr (q := q) D 0 := by
  set N : ZMod q → Matrix (TOutD ι 1 D) (TOutD ι 1 D) ℂ := fun j => if j = 0 then 1 else 0
  have hN : IsPOVMq N := by
    constructor
    · intro j
      by_cases hj : j = 0
      · simp only [N, hj, if_true]; exact Matrix.PosSemidef.one
      · simp only [N, hj, if_false]; exact Matrix.PosSemidef.zero
    · simp only [N]
      rw [Finset.sum_ite_eq']
      simp
  have h1 := L18.le_optSucc _ (T_nonneg ψ D hb a) N hN
  have h2 : succProb N (treeChan (pureChan ψ) 1 D a) = (1 / (q : ℝ)) * rr (q := q) D 0 := by
    unfold succProb
    rw [Finset.sum_eq_single 0]
    · simp only [N, if_true, Matrix.one_mul]
      rw [T_trace ψ D hψ hb a, Complex.ofReal_re]
    · intro j _ hj
      simp only [N, hj, if_false, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold optErr
  linarith

end tree

end D24

namespace D22

open Filter Topology

section analysis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma smul_nonneg' (s : ℝ) (hs : 0 ≤ s) (M : Matrix ι ι ℂ) (hM : 0 ≤ M) : 0 ≤ ((s : ℂ) • M) := by
  apply Matrix.nonneg_iff_posSemidef.2
  exact (Matrix.nonneg_iff_posSemidef.1 hM).smul (by exact_mod_cast hs)

lemma sqrt_smul' (s : ℝ) (hs : 0 ≤ s) (M : Matrix ι ι ℂ) (hM : 0 ≤ M) :
    CFC.sqrt ((s : ℂ) • M) = ((Real.sqrt s : ℝ) : ℂ) • CFC.sqrt M := by
  apply CFC.sqrt_unique
  · rw [smul_mul_smul, CFC.sqrt_mul_sqrt_self M hM, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hs]
  · exact smul_nonneg' _ (Real.sqrt_nonneg s) _ (CFC.sqrt_nonneg M)

lemma conj_nonneg (A B : Matrix ι ι ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ CFC.sqrt A * B * CFC.sqrt A := by
  apply Matrix.nonneg_iff_posSemidef.2
  have h1 := (Matrix.nonneg_iff_posSemidef.1 hB).mul_mul_conjTranspose_same (CFC.sqrt A)
  have h2 : (CFC.sqrt A)ᴴ = CFC.sqrt A := L24.herm_of_nonneg (CFC.sqrt_nonneg A)
  rw [h2] at h1
  exact h1

lemma rootFid_smul (s : ℝ) (hs : 0 ≤ s) (A B : Matrix ι ι ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    rootFid ((s : ℂ) • A) ((s : ℂ) • B) = s * rootFid A B := by
  unfold rootFid
  rw [sqrt_smul' s hs A hA]
  have e : ((Real.sqrt s : ℝ) : ℂ) • CFC.sqrt A * ((s : ℂ) • B) * (((Real.sqrt s : ℝ) : ℂ) • CFC.sqrt A) =
      ((s ^ 2 : ℝ) : ℂ) • (CFC.sqrt A * B * CFC.sqrt A) := by
    rw [smul_mul_smul, smul_mul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have := Real.mul_self_sqrt hs
    nlinarith [this]
  rw [e, sqrt_smul' (s ^ 2) (sq_nonneg s) _ (conj_nonneg A B hA hB), Real.sqrt_sq hs,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma chanFid_smul {q : ℕ} [NeZero q] (s : ℝ) (hs : 0 ≤ s) (W : ZMod q → Matrix ι ι ℂ)
    (hW : ∀ j, 0 ≤ W j) : chanFid (fun c => (s : ℂ) • W c) = s * chanFid W := by
  unfold chanFid
  simp only [rootFid_smul s hs _ _ (hW _) (hW _)]
  simp only [← Finset.mul_sum]
  ring

/-- the square root of a Kronecker product with a projection -/
lemma sqrt_kron_left (P : Matrix κ κ ℂ) (hP0 : 0 ≤ P) (hPP : P * P = P) (M : Matrix ι ι ℂ)
    (hM : 0 ≤ M) : CFC.sqrt (P ⊗ₖ M) = P ⊗ₖ CFC.sqrt M := by
  apply CFC.sqrt_unique
  · rw [← Matrix.mul_kronecker_mul, hPP, CFC.sqrt_mul_sqrt_self M hM]
  · exact Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hP0).kronecker
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)))

lemma kron_nonneg (A : Matrix κ κ ℂ) (B : Matrix ι ι ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ A ⊗ₖ B :=
  Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hA).kronecker
    (Matrix.nonneg_iff_posSemidef.1 hB))

lemma rootFid_kron_left (P : Matrix κ κ ℂ) (hP0 : 0 ≤ P) (hPP : P * P = P) (hPt : P.trace = 1)
    (A B : Matrix ι ι ℂ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    rootFid (P ⊗ₖ A) (P ⊗ₖ B) = rootFid A B := by
  unfold rootFid
  rw [sqrt_kron_left P hP0 hPP A hA, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hPP, hPP, sqrt_kron_left P hP0 hPP _ (conj_nonneg A B hA hB), Matrix.trace_kronecker, hPt,
    one_mul]

lemma chanFid_kron_left {q : ℕ} [NeZero q] (P : Matrix κ κ ℂ) (hP0 : 0 ≤ P) (hPP : P * P = P)
    (hPt : P.trace = 1) (W : ZMod q → Matrix ι ι ℂ) (hW : ∀ j, 0 ≤ W j) :
    chanFid (fun c => P ⊗ₖ W c) = chanFid W := by
  unfold chanFid
  simp only [rootFid_kron_left P hP0 hPP hPt _ _ (hW _) (hW _)]

lemma chanFid_kron_right {q : ℕ} [NeZero q] (P : Matrix κ κ ℂ) (hP0 : 0 ≤ P) (hPP : P * P = P)
    (hPt : P.trace = 1) (W : ZMod q → Matrix ι ι ℂ) (hW : ∀ j, 0 ≤ W j) :
    chanFid (fun c => W c ⊗ₖ P) = chanFid W := by
  have h := L25.chanFid_reindex (fun c => P ⊗ₖ W c) (Equiv.prodComm κ ι)
    (fun j => kron_nonneg _ _ hP0 (hW j))
  rw [chanFid_kron_left P hP0 hPP hPt W hW] at h
  rw [← h]
  congr 1
  funext c
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]

/-- a binary channel vanishing at `1` has fidelity `0` -/
lemma chanFid_of_zero (W : ZMod 2 → Matrix ι ι ℂ) (h1 : W 1 = 0) : chanFid W = 0 := by
  unfold chanFid
  have hr1 : ∀ A : Matrix ι ι ℂ, rootFid A 0 = 0 := by
    intro A; unfold rootFid; simp [CFC.sqrt_zero]
  have hr2 : ∀ A : Matrix ι ι ℂ, rootFid 0 A = 0 := by
    intro A; unfold rootFid; simp [CFC.sqrt_zero]
  have : ∑ u : ZMod 2, ∑ u' ∈ Finset.univ.erase u, rootFid (W u) (W u') = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro u' hu'
    have hne : u' ≠ u := Finset.ne_of_mem_erase hu'
    have : u = 1 ∨ u' = 1 := by
      have hu : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hu u with h | h <;> rcases hu u' with h' | h'
      · exact absurd (h'.trans h.symm) hne
      · exact Or.inr h'
      · exact Or.inl h
      · exact Or.inl h
    rcases this with h | h
    · rw [h, h1, hr2]
    · rw [h, h1, hr1]
  rw [this, mul_zero]

end analysis

end D22

namespace D22

open Filter Topology

noncomputable def eta1 : ℕ →₀ ℝ := Finsupp.single 1 (1 / 2) + Finsupp.single 6 (1 / 2)
noncomputable def gam1 : ℕ →₀ ℝ := Finsupp.single 1 (19 / 20) + Finsupp.single 3 (1 / 20)

noncomputable def psi1 : ZMod 2 → EuclideanSpace ℂ (Fin 2) := fun j =>
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (4 / 5 : ℂ) else if j = 0 then 3 / 5 else -3 / 5)

lemma eta1_apply (i : ℕ) : eta1 i = (if 1 = i then 1 / 2 else 0) + (if 6 = i then 1 / 2 else 0) := by
  simp only [eta1, Finsupp.add_apply, Finsupp.single_apply]

lemma gam1_apply (j : ℕ) : gam1 j = (if 1 = j then 19 / 20 else 0) + (if 3 = j then 1 / 20 else 0) := by
  simp only [gam1, Finsupp.add_apply, Finsupp.single_apply]

lemma eta1_dist : IsDegDist eta1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [eta1_apply]; split_ifs <;> norm_num
  · simp only [eta1]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    norm_num
  · rw [eta1_apply]; norm_num

lemma gam1_dist : IsDegDist gam1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [gam1_apply]; split_ifs <;> norm_num
  · simp only [gam1]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    norm_num
  · rw [gam1_apply]; norm_num

lemma genPoly_gam1 (x : ℝ) : genPoly gam1 x = 19 / 20 + 1 / 20 * x ^ 2 := by
  simp only [genPoly, gam1]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  norm_num

lemma psi1_inner (u v : ZMod 2) : inner ℂ (psi1 u) (psi1 v) =
    if u = v then 1 else 7 / 25 := by
  have hu : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  simp only [psi1, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two]
  rcases hu u with rfl | rfl <;> rcases hu v with rfl | rfl <;>
    simp [map_ofNat, map_div₀, map_neg] <;> norm_num

lemma psi1_norm (u : ZMod 2) : ‖psi1 u‖ = 1 := by
  have h := psi1_inner u u
  rw [if_pos rfl, inner_self_eq_norm_sq_to_K] at h
  have h3 : ‖psi1 u‖ ^ 2 = 1 := by
    have h' : ((‖psi1 u‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h
    exact Complex.ofReal_injective h'
  have h4 : 0 ≤ ‖psi1 u‖ := norm_nonneg _
  nlinarith

lemma psi1_sym : IsSymPSC psi1 := by
  refine ⟨psi1_norm, fun i j => ?_⟩
  simp only [gram, psi1_inner]
  by_cases h : i = j
  · subst h; simp
  · have h' : ¬ ((0 : ZMod 2) = j - i) := fun h'' => h (sub_eq_zero.1 h''.symm).symm
    rw [if_neg h, if_neg h']

lemma psi1_fid : chanFid (pureChan psi1) = 7 / 25 := by
  have hlam := L25.exists_eigen psi1 psi1_sym
  rw [(lemma_8 (le_refl 2) psi1 _ psi1_sym hlam).2]
  have : (Finset.univ.erase (0 : ZMod 2)) = {1} := by decide
  rw [this, Finset.sum_singleton]
  simp only [gram, psi1_inner]
  norm_num

end D22

namespace D22

open Filter Topology

/-- the weight of a depth-one tree -/
lemma treeWt1 (η γ : ℕ → ℝ) (ρ : ℕ → ℝ) (D : DTree 1) :
    treeWt η γ 1 ρ D = ρ D.vdeg * ∏ r : Fin (D.vdeg - 1), γ (D.br r).1 := by
  simp only [treeWt, Finset.prod_const_one, mul_one]

lemma treeWt1_nonneg (η γ : ℕ →₀ ℝ) (hη : IsDegDist η) (hγ : IsDegDist γ) (ρ : ℕ →₀ ℝ)
    (hρ : IsDegDist ρ) (D : DTree 1) : 0 ≤ treeWt η γ 1 ρ D := by
  rw [treeWt1]
  exact mul_nonneg (hρ.1 _) (Finset.prod_nonneg (fun r _ => hγ.1 _))

/-- the weights of the depth-one trees sum to one -/
lemma wsum1 (η γ : ℕ →₀ ℝ) (K : ℕ) (hηs : ∑ i ∈ Finset.range (K + 1), η i = 1)
    (hγs : ∑ j ∈ Finset.range (K + 1), γ j = 1) :
    ∑ D ∈ treesUpTo K 1, treeWt η γ 1 η D = 1 := by
  show ∑ D ∈ ((Finset.range (K + 1)).sigma fun i =>
      Fintype.piFinset fun _ : Fin (i - 1) =>
        (Finset.range (K + 1)).sigma fun j =>
          Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K 0 :
      Finset (Σ i : ℕ, Fin (i - 1) → CBranch 0)), treeWt η γ 1 η D = 1
  refine (Finset.sum_sigma _ _ (fun D : (Σ i : ℕ, Fin (i - 1) → CBranch 0) =>
    treeWt η γ 1 η D)).trans ?_
  have h1 : ∀ i ∈ Finset.range (K + 1),
      ∑ br ∈ Fintype.piFinset (fun _ : Fin (i - 1) =>
        (Finset.range (K + 1)).sigma fun j =>
          Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K 0),
        treeWt η γ 1 η (⟨i, br⟩ : Σ i : ℕ, Fin (i - 1) → CBranch 0) = η i := by
    intro i _
    show ∑ br ∈ Fintype.piFinset (fun _ : Fin (i - 1) =>
        (Finset.range (K + 1)).sigma fun j =>
          Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K 0),
        η i * ∏ r : Fin (i - 1), (γ (br r).1 * ∏ s : Fin ((br r).1 - 1), (1 : ℝ)) = η i
    simp only [Finset.prod_const_one, mul_one]
    rw [← Finset.mul_sum]
    have h4 := Finset.prod_univ_sum (fun _ : Fin (i - 1) => ((Finset.range (K + 1)).sigma fun j =>
          Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K 0)) (fun _ (b : CBranch 0) => γ b.1)
    beta_reduce at h4
    rw [← h4]
    have h2 : ∑ b ∈ ((Finset.range (K + 1)).sigma fun j =>
        Fintype.piFinset fun _ : Fin (j - 1) => treesUpTo K 0), γ b.1 = 1 := by
      rw [Finset.sum_sigma]
      have h3 : ∀ j ∈ Finset.range (K + 1),
          ∑ f ∈ Fintype.piFinset (fun _ : Fin (j - 1) => treesUpTo K 0), γ j = γ j := by
        intro j _
        rw [Finset.sum_const, Fintype.card_piFinset]
        have hc : (∏ _x : Fin (j - 1), (treesUpTo K 0).card) = 1 :=
          Finset.prod_eq_one (fun x _ => rfl)
        rw [hc, one_smul]
      rw [Finset.sum_congr rfl h3, hγs]
    simp only [h2, Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl h1, hηs]

lemma range_sum_eta1 : ∑ i ∈ Finset.range (degBound eta1 eta1 gam1 + 1), eta1 i = 1 := by
  have h6 : 6 ≤ degBound eta1 eta1 gam1 := by
    unfold degBound
    apply Finset.le_sup (f := id)
    simp [eta1, Finsupp.support_add_eq, Finsupp.support_single_ne_zero]
  simp only [eta1_apply, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  norm_num

lemma range_sum_gam1 : ∑ j ∈ Finset.range (degBound eta1 eta1 gam1 + 1), gam1 j = 1 := by
  have h3 : 3 ≤ degBound eta1 eta1 gam1 := by
    unfold degBound
    apply Finset.le_sup (f := id)
    simp [gam1, Finsupp.support_add_eq, Finsupp.support_single_ne_zero]
  simp only [gam1_apply, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  norm_num

end D22

namespace D22

open Filter Topology
open L24 L25 L11

lemma step1 {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (D : DTree 1) (hv : 2 ≤ D.vdeg)
    (hb : ∀ r, 2 ≤ (D.br r).1) (a : TrajD q 1 D) :
    chanFid (treeChan (pureChan ψ) 1 D a) ≤
      chanFid (pureChan ψ) * ∏ r : Fin (D.vdeg - 1), (∏ s : Fin ((D.br r).1 - 1),
        (1 + ((q : ℝ) - 1) * chanFid (pureChan ψ)) - 1) := by
  haveI : Fact (1 < q) := ⟨hq.one_lt⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hW := pure_inMq ψ hψ
  have hNC : ∀ r : Fin (D.vdeg - 1), InMq (normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2)) :=
    fun r => normCheck_inMq hq (D.br r).1 (hb r) _ _ (fun s => Units.ne_zero _) (fun s => hW)
  have hP := piKron_inMq hq (D.vdeg - 1) (by omega) _ hNC
  show chanFid (bitComb (pureChan ψ) (fun c => piKron (fun r : Fin (D.vdeg - 1) =>
      normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) c))) ≤ _
  have h1 := (two_bounds hq _ _ hW hP).1
  have h2 := T26.piKron_bound hq (D.vdeg - 1) (by omega) _ hNC
  have h3 : ∀ r : Fin (D.vdeg - 1), ((q : ℝ) - 1) * chanFid (normCheck (D.br r).1
      (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2)) ≤
      ∏ s : Fin ((D.br r).1 - 1), (1 + ((q : ℝ) - 1) * chanFid (pureChan ψ)) - 1 := by
    intro r
    have h0 : 1 + ((q : ℝ) - 1) * chanFid (normCheck (D.br r).1
        (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2)) ≤
        ∏ s : Fin ((D.br r).1 - 1), (1 + ((q : ℝ) - 1) * chanFid (pureChan ψ)) :=
      T26.normCheck_bound hq (D.br r).1 (hb r) (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
        (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) (fun s => Units.ne_zero _)
        (fun s => hW)
    linarith
  have hF0 := chanFid_nonneg hq2 (pureChan ψ)
  have h4 : ∏ r : Fin (D.vdeg - 1), (((q : ℝ) - 1) * chanFid (normCheck (D.br r).1
      (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
      (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2))) ≤
      ∏ r : Fin (D.vdeg - 1), (∏ s : Fin ((D.br r).1 - 1),
        (1 + ((q : ℝ) - 1) * chanFid (pureChan ψ)) - 1) :=
    Finset.prod_le_prod (fun r _ => mul_nonneg hq1 (chanFid_nonneg hq2 _)) (fun r _ => h3 r)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h4
  have e : ((q : ℝ) - 1) ^ (D.vdeg - 1) = ((q : ℝ) - 1) * ((q : ℝ) - 1) ^ (D.vdeg - 1 - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc chanFid (bitComb (pureChan ψ) (fun c => piKron (fun r : Fin (D.vdeg - 1) =>
        normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) c)))
      ≤ ((q : ℝ) - 1) * chanFid (pureChan ψ) * chanFid (fun c => piKron (fun r : Fin (D.vdeg - 1) =>
        normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2) c)) := h1
    _ ≤ ((q : ℝ) - 1) * chanFid (pureChan ψ) * (((q : ℝ) - 1) ^ (D.vdeg - 1 - 1) *
        ∏ r : Fin (D.vdeg - 1), chanFid (normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2))) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hq1 hF0)
    _ = chanFid (pureChan ψ) * (((q : ℝ) - 1) ^ (D.vdeg - 1) *
        ∏ r : Fin (D.vdeg - 1), chanFid (normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod q)ˣ) : ZMod q))
          (fun s => treeChan (pureChan ψ) 0 ((D.br r).2 s) (a r s).2))) := by rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hF0

end D22

namespace D22

open Filter Topology
open L24 L25 L11

noncomputable def Jm (X : Type) : Matrix X X ℂ := fun _ _ => 1

lemma Jm_props (X : Type) [Fintype X] [DecidableEq X] (hX : Fintype.card X = 1) :
    0 ≤ Jm X ∧ Jm X * Jm X = Jm X ∧ (Jm X).trace = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Jm X = Matrix.vecMulVec (fun _ => (1 : ℂ)) (star fun _ => (1 : ℂ)) := by
      ext x y; simp [Jm, Matrix.vecMulVec_apply]
    rw [this]
    exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_vecMulVec_self_star _)
  · ext x y
    simp [Jm, Matrix.mul_apply, Finset.sum_const, Finset.card_univ, hX]
  · simp [Jm, Matrix.trace, Finset.sum_const, Finset.card_univ, hX]

lemma trajAvg_le' {q : ℕ} [NeZero q] (t : ℕ) (D : DTree t) (φ : TrajD q t D → ℝ) (c : ℝ)
    (h : ∀ a, φ a ≤ c) : trajAvg q t D φ ≤ c := by
  unfold trajAvg
  have hne := T26b.trajD_nonempty (q := q) t D
  have hpos : (0 : ℝ) < Fintype.card (TrajD q t D) := by exact_mod_cast Fintype.card_pos
  have hs : ∑ a : TrajD q t D, φ a ≤ Fintype.card (TrajD q t D) * c := by
    calc ∑ a : TrajD q t D, φ a ≤ ∑ _a : TrajD q t D, c := Finset.sum_le_sum (fun a _ => h a)
      _ = Fintype.card (TrajD q t D) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [inv_mul_le_iff₀ hpos]
  exact hs

lemma W_nonneg (j : ZMod 2) : 0 ≤ pureChan psi1 j := L24.pureDM_nonneg _

lemma fid_vdeg1 (D : DTree 1) (hv : D.vdeg = 1) (a : TrajD 2 1 D) :
    chanFid (treeChan (pureChan psi1) 1 D a) = 7 / 25 := by
  have hb : ∀ r : Fin (D.vdeg - 1), (D.br r).1 = 1 := fun r => absurd r.isLt (by omega)
  have hP : ∀ c, D24.Pc psi1 D a c = Jm _ := by
    intro c
    ext x y
    rw [D24.Pc_entry psi1 D hb]
    simp only [Jm, D24.rr, hv]
    simp
  have hT : treeChan (pureChan psi1) 1 D a = fun c => pureChan psi1 c ⊗ₖ Jm _ := by
    rw [D24.T_eq]
    funext c
    simp only [bitComb, hP]
  rw [hT]
  obtain ⟨h1, h2, h3⟩ := Jm_props ((r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
    TOutD (Fin 2) 0 ((D.br r).2 s)) (D24.card_X D hb)
  have key := chanFid_kron_right _ h1 h2 h3 _ W_nonneg
  rw [psi1_fid] at key
  exact key

lemma fid_deg1branch (D : DTree 1) (r₀ : Fin (D.vdeg - 1)) (h : (D.br r₀).1 = 1)
    (a : TrajD 2 1 D) : chanFid (treeChan (pureChan psi1) 1 D a) = 0 := by
  apply chanFid_of_zero
  show pureChan psi1 1 ⊗ₖ piKron (fun r : Fin (D.vdeg - 1) =>
      normCheck (D.br r).1 (fun s => (((a r s).1 : (ZMod 2)ˣ) : ZMod 2))
        (fun s => treeChan (pureChan psi1) 0 ((D.br r).2 s) (a r s).2) 1) = 0
  ext ⟨i, x⟩ ⟨i', y⟩
  simp only [Matrix.kroneckerMap_apply, piKron, Matrix.zero_apply]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ r₀)
  rw [D24.nc_one _ h _ _ 1 (x r₀) (y r₀)]
  simp

lemma fid_all3 (D : DTree 1) (hv : D.vdeg = 6) (hb : ∀ r, (D.br r).1 = 3) (a : TrajD 2 1 D) :
    chanFid (treeChan (pureChan psi1) 1 D a) ≤ 7 / 25 := by
  have h := step1 (by norm_num) psi1 psi1_sym D (by omega) (fun r => by rw [hb r]; norm_num) a
  rw [psi1_fid] at h
  have e1 : ∀ r : Fin (D.vdeg - 1), ∏ s : Fin ((D.br r).1 - 1),
      (1 + (((2 : ℕ) : ℝ) - 1) * (7 / 25 : ℝ)) - 1 = (32 / 25 : ℝ) ^ 2 - 1 := by
    intro r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hb r]
    norm_num
  rw [Finset.prod_congr rfl (fun r _ => e1 r), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hv] at h
  calc chanFid (treeChan (pureChan psi1) 1 D a) ≤ 7 / 25 * ((32 / 25 : ℝ) ^ 2 - 1) ^ (6 - 1) := h
    _ ≤ 7 / 25 := by norm_num

lemma wt_ne (D : DTree 1) (hw : treeWt eta1 gam1 1 eta1 D ≠ 0) :
    (D.vdeg = 1 ∨ D.vdeg = 6) ∧ ∀ r, (D.br r).1 = 1 ∨ (D.br r).1 = 3 := by
  rw [treeWt1] at hw
  have h1 : eta1 D.vdeg ≠ 0 := left_ne_zero_of_mul hw
  have h2 : ∏ r : Fin (D.vdeg - 1), gam1 (D.br r).1 ≠ 0 := right_ne_zero_of_mul hw
  refine ⟨?_, fun r => ?_⟩
  · rw [eta1_apply] at h1
    by_contra hc
    simp only [not_or] at hc
    rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at h1
    norm_num at h1
  · have h3 : gam1 (D.br r).1 ≠ 0 := Finset.prod_ne_zero_iff.1 h2 r (Finset.mem_univ r)
    rw [gam1_apply] at h3
    by_contra hc
    simp only [not_or] at hc
    rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at h3
    norm_num at h3

lemma fid_le (D : DTree 1) (hw : treeWt eta1 gam1 1 eta1 D ≠ 0) (a : TrajD 2 1 D) :
    chanFid (treeChan (pureChan psi1) 1 D a) ≤ 7 / 25 := by
  obtain ⟨hv, hb⟩ := wt_ne D hw
  rcases hv with hv | hv
  · rw [fid_vdeg1 D hv a]
  · by_cases h : ∃ r, (D.br r).1 = 1
    · obtain ⟨r₀, hr₀⟩ := h
      rw [fid_deg1branch D r₀ hr₀ a]; norm_num
    · simp only [not_exists] at h
      apply fid_all3 D hv _ a
      intro r
      rcases hb r with h' | h'
      · exact absurd h' (h r)
      · exact h'

lemma irrFid1_le : irrFid eta1 gam1 psi1 1 ≤ 7 / 25 := by
  unfold irrFid treeExp
  have hterm : ∀ D ∈ treesUpTo (degBound eta1 eta1 gam1) 1,
      treeWt eta1 gam1 1 eta1 D * trajAvg 2 1 D (fun a => chanFid (treeChan (pureChan psi1) 1 D a)) ≤
        treeWt eta1 gam1 1 eta1 D * (7 / 25) := by
    intro D _
    by_cases hw : treeWt eta1 gam1 1 eta1 D = 0
    · rw [hw, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (treeWt1_nonneg _ _ eta1_dist gam1_dist _ eta1_dist D)
      exact trajAvg_le' 1 D _ _ (fun a => fid_le D hw a)
  calc ∑ D ∈ treesUpTo (degBound eta1 eta1 gam1) 1,
        treeWt eta1 gam1 1 eta1 D * trajAvg 2 1 D (fun a => chanFid (treeChan (pureChan psi1) 1 D a))
      ≤ ∑ D ∈ treesUpTo (degBound eta1 eta1 gam1) 1, treeWt eta1 gam1 1 eta1 D * (7 / 25) :=
        Finset.sum_le_sum hterm
    _ = 7 / 25 := by
        rw [← Finset.sum_mul, wsum1 eta1 gam1 _ range_sum_eta1 range_sum_gam1, one_mul]

end D22

namespace D22

open Filter Topology
open L24 L25 L11

noncomputable def Dk : DTree 1 := DTree.mk' 6 (fun _ => ⟨1, fun _ => ()⟩)
noncomputable def D1 : DTree 1 := DTree.mk' 1 (fun r => (Fin.elim0 r : CBranch 0))
noncomputable def b1 : CBranch 1 := ⟨3, ![Dk, D1]⟩

lemma unit2 (x : (ZMod 2)ˣ) : (x : ZMod 2) = 1 := by
  have h := x.ne_zero
  revert h
  generalize (x : ZMod 2) = y
  decide +revert

lemma mulChan_one' {ι : Type} (W : ZMod 2 → Matrix ι ι ℂ) (a : ZMod 2) (ha : a = 1) :
    mulChan W a = W := by
  subst ha
  funext l
  simp only [mulChan]
  congr 1
  rw [ZMod.inv_one, one_mul]

lemma pureDM_idem (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) : pureDM v * pureDM v = pureDM v := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [hv] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  ext a b
  simp only [pureDM, Matrix.mul_apply]
  have e : ∑ x, v a * (starRingEnd ℂ) (v x) * (v x * (starRingEnd ℂ) (v b)) =
      v a * (starRingEnd ℂ) (v b) * ∑ x, v x * (starRingEnd ℂ) (v x) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [e, h]; simp

lemma pureDM_trace (v : EuclideanSpace ℂ (Fin 2)) (hv : ‖v‖ = 1) : (pureDM v).trace = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [hv] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h
  show ∑ i, v i * (starRingEnd ℂ) (v i) = 1
  rw [h]; simp

/-- the channel of `Dk`: `32 · 1{c = 0} · W(0) ⊗ J` -/
lemma TDk_eq (a : TrajD 2 1 Dk) (c : ZMod 2) :
    treeChan (pureChan psi1) 1 Dk a c = if c = 0 then
      ((32 : ℝ) : ℂ) • (pureChan psi1 0 ⊗ₖ Jm _) else 0 := by
  have hb : ∀ r : Fin (Dk.vdeg - 1), (Dk.br r).1 = 1 := fun r => rfl
  rw [D24.T_eq]
  ext ⟨i, x⟩ ⟨i', y⟩
  simp only [bitComb, Matrix.kroneckerMap_apply, D24.Pc_entry psi1 Dk hb, D24.rr]
  by_cases hc : c = 0
  · subst hc
    simp only [if_true, Matrix.smul_apply, Matrix.kroneckerMap_apply, Jm, smul_eq_mul, mul_one]
    show _ * (((2 : ℝ) ^ (6 - 1) : ℝ) : ℂ) = _
    push_cast; ring
  · simp only [hc, if_false, Matrix.zero_apply]
    have : ((0 : ℝ) ^ (Dk.vdeg - 1) : ℝ) = 0 :=
      zero_pow (by show (6 - 1 : ℕ) ≠ 0; norm_num)
    rw [this]; simp

lemma TD1_eq (a : TrajD 2 1 D1) (c : ZMod 2) :
    treeChan (pureChan psi1) 1 D1 a c = pureChan psi1 c ⊗ₖ Jm _ := by
  have hb : ∀ r : Fin (D1.vdeg - 1), (D1.br r).1 = 1 := fun r => Fin.elim0 r
  rw [D24.T_eq]
  ext ⟨i, x⟩ ⟨i', y⟩
  simp only [bitComb, Matrix.kroneckerMap_apply, D24.Pc_entry psi1 D1 hb, D24.rr, Jm]
  show _ * (((if c = 0 then (2 : ℝ) else 0) ^ (1 - 1) : ℝ) : ℂ) = _
  simp

end D22

namespace D22

open Filter Topology
open L24 L25 L11

lemma B_nonneg {κ : Type} [Fintype κ] [DecidableEq κ] {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (V : ZMod 2 → Matrix κ κ ℂ) (hV : ∀ j, 0 ≤ V j) (e : ι' ≃ κ) (j : ZMod 2) :
    0 ≤ (V j).submatrix e e := by
  apply Matrix.nonneg_iff_posSemidef.2
  exact (Matrix.nonneg_iff_posSemidef.1 (hV j)).submatrix e

lemma fid_NCg2 {κ : Fin (0 + 2) → Type} {inst : ∀ s, Fintype (κ s)} {instD : ∀ s, DecidableEq (κ s)}
    (co : Fin (0 + 2) → ZMod 2) (V : (s : Fin (0 + 2)) → ZMod 2 → Matrix (κ s) (κ s) ℂ)
    (hco : ∀ s, co s = 1) (P : Matrix (κ 0) (κ 0) ℂ) (hP0 : 0 ≤ P) (hPP : P * P = P)
    (hPt : P.trace = 1) (hV0 : ∀ c, V 0 c = if c = 0 then ((32 : ℝ) : ℂ) • P else 0)
    (hV1nn : ∀ c, 0 ≤ V (Fin.succ 0) c) :
    chanFid (NCg (0 + 2) co V) = 16 * chanFid (V (Fin.succ 0)) := by
  have hq : Nat.Prime 2 := Nat.prime_two
  have hm1 : (-1 : ZMod 2) ≠ 0 := by decide
  rw [NCg_succ hq 0 co V]
  have hA : mulChan (V 0) (co 0) = V 0 := mulChan_one' _ _ (hco 0)
  have hV0nn : ∀ c, 0 ≤ V 0 c := fun c => by
    rw [hV0 c]
    split_ifs
    · exact smul_nonneg' _ (by norm_num) _ hP0
    · exact le_rfl
  set B := NCg (0 + 1) (fun s => co s.succ) (fun s => V s.succ) with hBdef
  have hB1 : B = fun c => (mulChan (mulChan (V (Fin.succ 0)) (co (Fin.succ 0))) (-1) c).submatrix
      (L25.finOneEquiv (κ := fun s : Fin 1 => κ s.succ))
      (L25.finOneEquiv (κ := fun s : Fin 1 => κ s.succ)) := NCg_one hq _ _
  have hBnn : ∀ c, 0 ≤ B c := by
    intro c; rw [hB1]
    exact B_nonneg (mulChan (mulChan (V (Fin.succ 0)) (co (Fin.succ 0))) (-1)) (fun j => hV1nn _) _ c
  have hFB : chanFid B = chanFid (V (Fin.succ 0)) := by
    rw [hB1]
    have h1 := L25.chanFid_reindex (mulChan (mulChan (V (Fin.succ 0)) (co (Fin.succ 0))) (-1))
      (L25.finOneEquiv (κ := fun s : Fin 1 => κ s.succ)).symm (fun j => hV1nn _)
    simp only [Equiv.symm_symm] at h1
    rw [h1, L24.chanFid_mul hq _ _ hm1, L24.chanFid_mul hq _ _ (by rw [hco]; decide)]
  have hC : ∀ l, checkComb (mulChan (V 0) (co 0)) B l = ((16 : ℝ) : ℂ) • (P ⊗ₖ B (-l)) := by
    intro l
    rw [hA]
    simp only [checkComb]
    rw [Finset.sum_eq_single (0 : ZMod 2)]
    · rw [hV0 0, if_pos rfl, Matrix.smul_kronecker, smul_smul, zero_sub]
      congr 1
      push_cast; norm_num
    · intro u _ hu
      rw [hV0 u, if_neg hu, Matrix.zero_kronecker]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCnn : ∀ j, 0 ≤ mulChan (checkComb (mulChan (V 0) (co 0)) B) (-1) j :=
    fun j => L24.check_nonneg _ _ (fun k => by rw [hA]; exact hV0nn k) hBnn _
  have h3 := L25.chanFid_reindex (mulChan (checkComb (mulChan (V 0) (co 0)) B) (-1))
    (Fin.consEquiv _) hCnn
  rw [h3, L24.chanFid_mul hq _ _ hm1]
  have h4 : chanFid (checkComb (mulChan (V 0) (co 0)) B) =
      chanFid (fun l => ((16 : ℝ) : ℂ) • (P ⊗ₖ B (-l))) := by
    congr 1; funext l; exact hC l
  rw [h4, chanFid_smul 16 (by norm_num) _ (fun j => kron_nonneg _ _ hP0 (hBnn _)),
    chanFid_kron_left _ hP0 hPP hPt (fun l => B (-l)) (fun j => hBnn _)]
  have h5 : chanFid (fun l => B (-l)) = chanFid B := by
    have := L24.chanFid_mul hq B (-1) hm1
    rw [← this]
    congr 1
    funext l
    rw [mulChan_neg_one hq]
  rw [h5, hFB]

end D22

namespace D22

open Filter Topology
open L24 L25 L11

/-- the pure state `W(0) ⊗ J` on the output space of `Dk` -/
noncomputable def Pk : Matrix (TOutD (Fin 2) 1 Dk) (TOutD (Fin 2) 1 Dk) ℂ :=
  fun x y => pureChan psi1 0 x.1 y.1

lemma sum_TOut (f : TOutD (Fin 2) 1 Dk → ℂ) :
    ∑ z : TOutD (Fin 2) 1 Dk, f z = ∑ i : Fin 2, ∑ x : ((r : Fin (Dk.vdeg - 1)) →
      (s : Fin ((Dk.br r).1 - 1)) → TOutD (Fin 2) 0 ((Dk.br r).2 s)), f (i, x) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)

lemma cardXk : Fintype.card ((r : Fin (Dk.vdeg - 1)) → (s : Fin ((Dk.br r).1 - 1)) →
    TOutD (Fin 2) 0 ((Dk.br r).2 s)) = 1 := D24.card_X Dk (fun r => rfl)

lemma Pk_nonneg : 0 ≤ Pk := by
  have : Pk = Matrix.vecMulVec (fun x : TOutD (Fin 2) 1 Dk => (psi1 0) x.1)
      (star (fun x : TOutD (Fin 2) 1 Dk => (psi1 0) x.1)) := by
    ext x y; simp [Pk, pureChan, pureDM, Matrix.vecMulVec_apply]
  rw [this]
  exact Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_vecMulVec_self_star _)

lemma Pk_idem : Pk * Pk = Pk := by
  ext x y
  rw [Matrix.mul_apply, sum_TOut]
  simp only [Pk, Finset.sum_const, Finset.card_univ, cardXk, one_smul]
  have h := congrFun (congrFun (pureDM_idem (psi1 0) (psi1_norm 0)) x.1) y.1
  rw [Matrix.mul_apply] at h
  exact h

lemma Pk_trace : Pk.trace = 1 := by
  unfold Matrix.trace
  rw [sum_TOut]
  simp only [Matrix.diag, Pk, Finset.sum_const, Finset.card_univ, cardXk, one_smul]
  exact pureDM_trace _ (psi1_norm 0)

lemma TDk_eq' (a : TrajD 2 1 Dk) (c : ZMod 2) :
    treeChan (pureChan psi1) 1 Dk a c = if c = 0 then ((32 : ℝ) : ℂ) • Pk else 0 := by
  have h := TDk_eq a c
  ext x y
  rw [h]
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl, if_pos rfl]
    show ((32 : ℝ) : ℂ) * (pureChan psi1 0 x.1 y.1 * Jm _ x.2 y.2) =
      ((32 : ℝ) : ℂ) * pureChan psi1 0 x.1 y.1
    simp [Jm]
  · rw [if_neg hc, if_neg hc]
    rfl

lemma TD1_nonneg (a : TrajD 2 1 D1) (c : ZMod 2) : 0 ≤ treeChan (pureChan psi1) 1 D1 a c := by
  have hJ1 := Jm_props ((r : Fin (D1.vdeg - 1)) → (s : Fin ((D1.br r).1 - 1)) →
    TOutD (Fin 2) 0 ((D1.br r).2 s)) (D24.card_X D1 (fun r => Fin.elim0 r))
  rw [TD1_eq]; exact kron_nonneg _ _ (W_nonneg c) hJ1.1

lemma fid_check_b1 (a : CTraj 2 1 b1) :
    chanFid (checkChan (pureChan psi1) 1 b1 a) = 16 * (7 / 25) := by
  have hJ1 := Jm_props ((r : Fin (D1.vdeg - 1)) → (s : Fin ((D1.br r).1 - 1)) →
    TOutD (Fin 2) 0 ((D1.br r).2 s)) (D24.card_X D1 (fun r => Fin.elim0 r))
  have hF1 : chanFid (treeChan (pureChan psi1) 1 D1 (a (Fin.succ (0 : Fin (0 + 1)))).2) = 7 / 25 :=
    fid_vdeg1 D1 rfl _
  unfold checkChan
  rw [normCheck_eq b1.1 (by decide)]
  have key := fid_NCg2 (κ := fun s => TOutD (Fin 2) 1 (b1.2 s))
    (inst := fun s => instFintypeTOutD (Fin 2) 1 (b1.2 s))
    (instD := fun s => instDecEqTOutD (Fin 2) 1 (b1.2 s))
    (fun s => (((a s).1 : (ZMod 2)ˣ) : ZMod 2))
    (fun s => treeChan (pureChan psi1) 1 (b1.2 s) (a s).2)
    (fun s => unit2 _) Pk Pk_nonneg Pk_idem Pk_trace (fun c => TDk_eq' (a (0 : Fin (0 + 2))).2 c)
    (fun c => TD1_nonneg (a (Fin.succ (0 : Fin (0 + 1)))).2 c)
  refine key.trans ?_
  exact congrArg (fun z => 16 * z) hF1

end D22

namespace D22

open Filter Topology
open L24 L25 L11

lemma K6 : 6 ≤ degBound eta1 eta1 gam1 := by
  unfold degBound
  apply Finset.le_sup (f := id)
  simp [eta1, Finsupp.support_add_eq, Finsupp.support_single_ne_zero]

lemma Dk_mem : Dk ∈ treesUpTo (degBound eta1 eta1 gam1) 1 := by
  have h6 := K6
  simp only [treesUpTo]
  exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by show 6 < _; omega),
    Fintype.mem_piFinset.2 (fun r => Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by show 1 < _; omega),
      Fintype.mem_piFinset.2 (fun s => Finset.mem_singleton_self _)⟩)⟩

lemma D1_mem : D1 ∈ treesUpTo (degBound eta1 eta1 gam1) 1 := by
  have h6 := K6
  simp only [treesUpTo]
  exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by show 1 < _; omega),
    Fintype.mem_piFinset.2 (fun r => Fin.elim0 r)⟩

lemma b1_mem : b1 ∈ branchesUpTo (degBound eta1 eta1 gam1) 1 := by
  have h6 := K6
  unfold branchesUpTo
  refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by show 3 < _; omega),
    Fintype.mem_piFinset.2 (fun s => ?_)⟩
  rcases s with ⟨s, hs⟩
  have hs' : s < 2 := hs
  interval_cases s
  · exact Dk_mem
  · exact D1_mem

lemma wDk : treeWt eta1 gam1 1 eta1 Dk = 1 / 2 * (19 / 20) ^ 5 := by
  rw [treeWt1]
  show eta1 6 * ∏ r : Fin (6 - 1), gam1 1 = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, eta1_apply, gam1_apply]
  norm_num

lemma wD1 : treeWt eta1 gam1 1 eta1 D1 = 1 / 2 := by
  haveI : IsEmpty (Fin (1 - 1)) := ⟨fun s => absurd s.isLt (by simp)⟩
  rw [treeWt1]
  show eta1 1 * ∏ r : Fin (1 - 1), gam1 (Fin.elim0 r : CBranch 0).1 = _
  rw [Finset.univ_eq_empty, Finset.prod_empty, eta1_apply]
  norm_num

lemma wb1 : branchWt eta1 gam1 1 b1 = 1 / 20 * (1 / 2 * (19 / 20) ^ 5) * (1 / 2) := by
  unfold branchWt
  show gam1 3 * ∏ s : Fin 2, treeWt eta1 gam1 1 eta1 (![Dk, D1] s) = _
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [wDk, wD1, gam1_apply]
  norm_num

lemma branchWt_nonneg (b : CBranch 1) : 0 ≤ branchWt eta1 gam1 1 b := by
  unfold branchWt
  exact mul_nonneg (gam1_dist.1 _) (Finset.prod_nonneg (fun s _ =>
    treeWt1_nonneg _ _ eta1_dist gam1_dist _ eta1_dist _))

lemma irrCheckFid_ge : 1 / 20 * (1 / 2 * (19 / 20) ^ 5) * (1 / 2) * (16 * (7 / 25)) ≤
    irrCheckFid eta1 gam1 psi1 1 := by
  unfold irrCheckFid
  have hterm : ∀ b ∈ branchesUpTo (degBound eta1 eta1 gam1) 1,
      0 ≤ branchWt eta1 gam1 1 b * ((Fintype.card (CTraj 2 1 b) : ℝ)⁻¹ *
        ∑ a : CTraj 2 1 b, chanFid (checkChan (pureChan psi1) 1 b a)) := by
    intro b _
    apply mul_nonneg (branchWt_nonneg b)
    apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    exact Finset.sum_nonneg (fun a _ => L25.chanFid_nonneg (le_refl 2) _)
  have h1 := Finset.single_le_sum hterm b1_mem
  have h2 : (Fintype.card (CTraj 2 1 b1) : ℝ)⁻¹ *
      ∑ a : CTraj 2 1 b1, chanFid (checkChan (pureChan psi1) 1 b1 a) = 16 * (7 / 25) := by
    simp only [fid_check_b1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : Nonempty (CTraj 2 1 b1) :=
      ⟨fun s => (1, Classical.choice (T26b.trajD_nonempty 1 _))⟩
    have hpos : (0 : ℝ) < Fintype.card (CTraj 2 1 b1) := by exact_mod_cast Fintype.card_pos
    field_simp
  rw [h2, wb1] at h1
  exact h1

lemma irrFid1_nonneg : 0 ≤ irrFid eta1 gam1 psi1 1 := by
  unfold irrFid treeExp
  apply Finset.sum_nonneg
  intro D _
  apply mul_nonneg (treeWt1_nonneg _ _ eta1_dist gam1_dist _ eta1_dist D)
  unfold trajAvg
  apply mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
  exact Finset.sum_nonneg (fun a _ => L25.chanFid_nonneg (le_refl 2) _)

lemma eq22_fails : ¬ (1 + (((2 : ℕ) : ℝ) - 1) * irrCheckFid eta1 gam1 psi1 1 ≤
    genPoly gam1 (1 + (((2 : ℕ) : ℝ) - 1) * irrFid eta1 gam1 psi1 1)) := by
  intro h
  rw [genPoly_gam1] at h
  have h1 := irrCheckFid_ge
  have h2 := irrFid1_le
  have h3 := irrFid1_nonneg
  have e : (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  rw [e, one_mul, one_mul] at h
  have h4 : (1 + irrFid eta1 gam1 psi1 1) ^ 2 ≤ (1 + 7 / 25) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

end D22

/-- Disproof of Eqs. (22)–(23) as formalized: with degree-one check nodes allowed, a depth-one
subtree whose variable node has five degree-one check children carries the operator
`32 · 1{c = 0} · W(0) ⊗ J`; at a degree-three check node next to a copy of `W` it multiplies
the fidelity by `16`, which breaks the check-node bound (22) at `t = 1`. -/
theorem solution : ¬ (∀ {q : ℕ} [NeZero q] (hq : q.Prime) (η γ : ℕ →₀ ℝ) (hη : IsDegDist η)
    (hγ : IsDegDist γ) {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (t : ℕ),
    1 + ((q : ℝ) - 1) * irrCheckFid η γ ψ t ≤ genPoly γ (1 + ((q : ℝ) - 1) * irrFid η γ ψ t) ∧
      irrFid η γ ψ (t + 1) ≤ chanFid (pureChan ψ) * genPoly η (((q : ℝ) - 1) * irrCheckFid η γ ψ t) ∧
      chanFid (pureChan ψ) * genPoly η (((q : ℝ) - 1) * irrCheckFid η γ ψ t) ≤
        chanFid (pureChan ψ) * genPoly η (genPoly γ (1 + ((q : ℝ) - 1) * irrFid η γ ψ t) - 1)) := by
  intro h
  exact D22.eq22_fails (h (q := 2) Nat.prime_two D22.eta1 D22.gam1 D22.eta1_dist D22.gam1_dist
    (ι := Fin 2) D22.psi1 D22.psi1_sym 1).1
