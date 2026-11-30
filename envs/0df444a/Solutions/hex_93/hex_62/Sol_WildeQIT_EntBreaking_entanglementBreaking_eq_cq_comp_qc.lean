-- Prove2me | solution 1 for WildeQIT.EntBreaking.entanglementBreaking_eq_cq_comp_qc
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:12:17.211288+00:00
-- url     : https://prove2.me/submissions/20543fc6-b37f-4c74-8da0-71d94233a2b7

import Definitions.hex_dc.hex_7f.Def_WildeQIT_EntBreaking_IsChoiKrausDecomposition
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_bb.hex_67.Def_WildeQIT_EntBreaking_IsEntanglementBreaking
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_7a.hex_cc.Def_WildeQIT_EntBreaking_cqChannel
import Definitions.hex_22.hex_99.Def_WildeQIT_EntBreaking_qcChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCK
open Matrix
open scoped ComplexOrder
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]

theorem idT_kraus {ι R : Type} [Fintype ι] [Fintype R] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) [DecidableEq R] (X : Matrix (R × a) (R × a) ℂ) :
    QAlgorithms.idTensorSuperop (R := R) N X
      = ∑ l, (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0) * X
          * (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0).conjTranspose := by
  ext ⟨r, j⟩ ⟨r', j'⟩
  show N (Matrix.of fun i i' => X (r, i) (r', i')) j j' = _
  rw [hV, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  set W := (Matrix.of fun (p : R × b) (q : R × a) => if p.1 = q.1 then V l p.2 q.2 else 0) with hW
  have left : ∀ (q : R × a), (W * X) (r, j) q = ∑ i, V l j i * X (r, i) q := by
    intro q
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · exact Finset.sum_congr rfl (fun i _ => by simp [hW])
    · intro s _ hs
      exact Finset.sum_eq_zero (fun i _ => by simp [hW, Ne.symm hs])
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [left, Matrix.mul_apply]
    congr 1
    simp [hW, Matrix.conjTranspose_apply]
  · intro s _ hs
    refine Finset.sum_eq_zero (fun i' _ => ?_)
    simp [hW, Matrix.conjTranspose_apply, Ne.symm hs]
  · intro h; exact absurd (Finset.mem_univ r') h

theorem cp_of_kraus {ι : Type} [Fintype ι] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) :
    QAlgorithms.Entanglement.IsCompletelyPositive N := by
  intro r X hX
  rw [idT_kraus N V hV]
  exact Matrix.posSemidef_sum _ (fun l _ => hX.mul_mul_conjTranspose_same _)

theorem tr_pair (M M' : Matrix a a ℂ) (h : ∀ X : Matrix a a ℂ, (M * X).trace = (M' * X).trace) : M = M' := by
  ext i j
  have := h (Matrix.single j i 1)
  rwa [Matrix.trace_mul_single, Matrix.trace_mul_single, MulOpposite.op_one, one_smul, one_smul] at this

theorem tr_kraus {ι : Type} [Fintype ι] (V : ι → Matrix b a ℂ) (X : Matrix a a ℂ) (Y : Matrix b b ℂ) :
    (Y * ∑ l, V l * X * (V l).conjTranspose).trace = ((∑ l, (V l).conjTranspose * Y * V l) * X).trace := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show Y * (V l * X * (V l).conjTranspose) = (Y * V l * X) * (V l).conjTranspose by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Existence of a Kraus form with at most |a||b| operators, from complete positivity. -/
theorem kraus_exists (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (hcp : QAlgorithms.Entanglement.IsCompletelyPositive N) :
    ∃ V : Fin (Fintype.card a * Fintype.card b) → Matrix b a ℂ, ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose := by
  classical
  set m := Fintype.card a with hm
  set e : a ≃ Fin m := Fintype.equivFin a with he
  set Ω : Fin m × a → ℂ := fun p => if e p.2 = p.1 then 1 else 0 with hΩ
  have psd : (Matrix.vecMulVec Ω (star Ω)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star Ω
  set C := QAlgorithms.idTensorSuperop (R := Fin m) N (Matrix.vecMulVec Ω (star Ω)) with hC
  have Cpsd : C.PosSemidef := by
    have h := hcp m _ psd
    exact h
  have Cval : ∀ (i i' : a) (j j' : b), C (e i, j) (e i', j') = N (Matrix.single i i' 1) j j' := by
    intro i i' j j'
    show N (Matrix.of fun k k' => Matrix.vecMulVec Ω (star Ω) (e i, k) (e i', k')) j j' = _
    have : (Matrix.of fun k k' => Matrix.vecMulVec Ω (star Ω) (e i, k) (e i', k')) = Matrix.single i i' (1:ℂ) := by
      ext k k'
      rw [Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      simp only [hΩ, e.injective.eq_iff]
      by_cases h1 : k = i <;> by_cases h2 : k' = i'
      · subst h1; subst h2; simp
      · rw [if_neg h2, star_zero, mul_zero, if_neg (fun h => h2 h.2.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
    rw [this]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin m × b) (Fin m × b) ℂ, C = B.conjTranspose * B := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 Cpsd)
    exact ⟨B, by rw [hB, Matrix.star_eq_conjTranspose]⟩
  have card : Fintype.card (Fin m × b) = m * Fintype.card b := by
    rw [Fintype.card_prod, Fintype.card_fin]
  set f : Fin (m * Fintype.card b) ≃ Fin m × b := (Fintype.equivFinOfCardEq card).symm with hf
  set V : Fin (m * Fintype.card b) → Matrix b a ℂ := fun l => Matrix.of fun j i => star (B (f l) (e i, j)) with hV
  refine ⟨V, fun X => ?_⟩
  have onsingle : ∀ i i' : a, N (Matrix.single i i' (1:ℂ)) = ∑ l, V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose := by
    intro i i'
    ext j j'
    rw [← Cval, hB, Matrix.sum_apply, Matrix.mul_apply,
      ← f.sum_comp (fun k => B.conjTranspose (e i, j) k * B k (e i', j'))]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have : (V l * Matrix.single i i' (1:ℂ) * (V l).conjTranspose) j j' = V l j i * star (V l j' i') := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i']
      · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
      · intro k _ hk
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine Eq.trans ?_ this.symm
    show star (B (f l) (e i, j)) * B (f l) (e i', j') = star (B (f l) (e i, j)) * star (star (B (f l) (e i', j')))
    rw [star_star]
  set R : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ :=
    { toFun := fun X => ∑ l, V l * X * (V l).conjTranspose
      map_add' := fun x y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] } with hR
  have eqR : N = R := by
    refine Matrix.ext_linearMap ℂ (fun i i' => ?_)
    refine LinearMap.ext_ring ?_
    exact onsingle i i'
  conv_lhs => rw [eqR]
  rfl

theorem sum_one {ι : Type} [Fintype ι] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) (V : ι → Matrix b a ℂ)
    (hV : ∀ X, N X = ∑ l, V l * X * (V l).conjTranspose) (tp : ∀ X : Matrix a a ℂ, (N X).trace = X.trace) [DecidableEq b] :
    ∑ l, (V l).conjTranspose * V l = 1 := by
  refine tr_pair _ _ (fun X => ?_)
  have h := tr_kraus V X 1
  simp only [Matrix.one_mul, Matrix.mul_one] at h
  rw [Matrix.one_mul, ← h, ← hV, tp]

/-- An entanglement-breaking channel is measure-and-prepare, from the separability of its Choi state. -/
theorem eb_form {b : Type} [Fintype b] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (tp : ∀ X : Matrix a a ℂ, (N X).trace = X.trace)
    (hcp : QAlgorithms.Entanglement.IsCompletelyPositive N)
    (hEB : WildeQIT.EntBreaking.IsEntanglementBreaking N) [Nonempty a] :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → a → ℂ) (φ : ι → b → ℂ),
      (∀ x, 0 ≤ w x) ∧ (∀ x, ∑ i, ‖u x i‖ ^ 2 = 1) ∧ (∀ x, ∑ j, ‖φ x j‖ ^ 2 = 1) ∧
      ∀ i i' : a, N (Matrix.single i i' (1:ℂ)) = ∑ x, ((w x : ℂ) * (u x i * star (u x i'))) • Matrix.vecMulVec (φ x) (star (φ x)) := by
  classical
  set m := Fintype.card a with hm
  have m0 : 0 < m := Fintype.card_pos
  have mC : (m:ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  set e : a ≃ Fin m := Fintype.equivFin a with he
  set Ω : Fin m × a → ℂ := fun p => if e p.2 = p.1 then 1 else 0 with hΩ
  set ρ : Matrix (Fin m × a) (Fin m × a) ℂ := ((m:ℝ)⁻¹ : ℝ) • Matrix.vecMulVec Ω (star Ω) with hρ
  have psd : ρ.PosSemidef := by
    have h := (Matrix.posSemidef_vecMulVec_self_star Ω).smul (show (0:ℂ) ≤ (((m:ℝ)⁻¹ : ℝ) : ℂ) by
      exact_mod_cast inv_nonneg.2 (Nat.cast_nonneg m))
    exact h
  have trρ : ρ.trace = 1 := by
    have : Matrix.trace (Matrix.vecMulVec Ω (star Ω)) = (m:ℂ) := by
      rw [Matrix.trace_vecMulVec]
      unfold dotProduct
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have : ∀ y : a, ∑ k : Fin m, Ω (k, y) * star Ω (k, y) = 1 := by
        intro y
        rw [Finset.sum_eq_single (e y)]
        · simp [hΩ]
        · intro k _ hk
          simp [hΩ, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hρ, Matrix.trace_smul, this, Complex.real_smul]
    push_cast
    rw [inv_mul_cancel₀ mC]
  obtain ⟨ι, fι, p, ψ, φ, p0, _, ψn, φn, hs⟩ := hEB m ρ ⟨psd, trρ⟩
  have val : ∀ (i i' : a) (j j' : b), QAlgorithms.idTensorSuperop (R := Fin m) N ρ (e i, j) (e i', j')
      = (((m:ℝ)⁻¹ : ℝ) : ℂ) * N (Matrix.single i i' (1:ℂ)) j j' := by
    intro i i' j j'
    show N (Matrix.of fun k k' => ρ (e i, k) (e i', k')) j j' = _
    have : (Matrix.of fun k k' => ρ (e i, k) (e i', k')) = (((m:ℝ)⁻¹ : ℝ) : ℂ) • Matrix.single i i' (1:ℂ) := by
      ext k k'
      rw [Matrix.of_apply, Matrix.smul_apply, hρ, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      congr 1
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      simp only [hΩ, e.injective.eq_iff]
      by_cases h1 : k = i <;> by_cases h2 : k' = i'
      · subst h1; subst h2; simp
      · rw [if_neg h2, star_zero, mul_zero, if_neg (fun h => h2 h.2.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1.symm)]
    rw [this, map_smul, Matrix.smul_apply, smul_eq_mul]
  refine ⟨ι, fι, fun x => (m:ℝ) * p x, fun x i => ψ x (e i), φ, fun x => mul_nonneg (Nat.cast_nonneg _) (p0 x), ?_, φn, ?_⟩
  · intro x
    rw [← ψn x]
    exact e.sum_comp (fun k => ‖ψ x k‖ ^ 2)
  intro i i'
  ext j j'
  have h := val i i' j j'
  rw [hs] at h
  have mi : (((m:ℝ)⁻¹ : ℝ) : ℂ) = (m:ℂ)⁻¹ := by push_cast; rfl
  rw [mi, eq_inv_mul_iff_mul_eq₀ mC] at h
  rw [← h, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  push_cast; ring

end WCK
end

namespace WildeQIT.EntBreaking

/-- **Corollary 4.6.1**, Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
p. 169: "An entanglement-breaking channel `N^EB_{A→B}` is a serial concatenation of a
quantum–classical channel `M_{A→Z}` with a classical–quantum channel `P_{Z→B}`, i.e.,
`N^EB_{A→B} = P_{Z→B} ∘ M_{A→Z}`. That is, every entanglement-breaking channel can be written as a
measurement followed by a preparation."

If `N` is an entanglement-breaking channel, there are a finite classical system `Z = ℂ^m`, a POVM
`{Λ_z}` on `A` (Definition 4.2.1, the published `FuchsVdGraaf.IsPOVM`) and density operators
`{σ_z}` on `B` such that `N = P ∘ M` as linear maps, where
`M(X) = ∑_z Tr{Λ_z X} |z⟩⟨z|_Z` is the quantum–classical channel (4.288) and
`P(Y) = ∑_z ⟨z|Y|z⟩ σ_z` is the classical–quantum channel (4.283).

**Formalization Note.** `Z` has the outcome set `Fin m` (every finite set is in bijection with
one) and its standard basis `{|z⟩}`, used by both channels, as in the book's proof ((4.314)–(4.315)). The equality is of linear maps on all of
`L(ℋ_A)`. -/
theorem _root_.solution {a b : Type} [Fintype a] [Fintype b]
    [DecidableEq a] (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hN : IsQuantumChannel N) (hEB : IsEntanglementBreaking N) :
    ∃ (m : ℕ) (Λ : Fin m → Matrix a a ℂ) (σ : Fin m → Matrix b b ℂ),
      FuchsVdGraaf.IsPOVM Λ ∧ (∀ z, WildeQIT.IsDensityOperator (σ z)) ∧
        N = (cqChannel σ).comp (qcChannel Λ)  := by
  classical
  rcases isEmpty_or_nonempty a with ha | ha
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, ?_⟩, fun i => i.elim0, ?_⟩
    · exact Subsingleton.elim _ _
    · refine LinearMap.ext (fun X => ?_)
      have : X = 0 := Subsingleton.elim _ _
      rw [this, map_zero, map_zero]
  obtain ⟨ι, fι, w, u, φ, w0, un, φn, hD⟩ := WCK.eb_form N hN.2 hN.1 hEB
  set f := Fintype.equivFin ι with hf
  set Λ : Fin (Fintype.card ι) → Matrix a a ℂ := fun z => ((w (f.symm z) : ℝ) : ℂ) • Matrix.vecMulVec (star (u (f.symm z))) (u (f.symm z)) with hΛ
  set σ : Fin (Fintype.card ι) → Matrix b b ℂ := fun z => Matrix.vecMulVec (φ (f.symm z)) (star (φ (f.symm z))) with hσ
  have unit : ∀ (v : b → ℂ), ∑ j, ‖v j‖ ^ 2 = 1 → (Matrix.vecMulVec v (star v)).trace = 1 := by
    intro v hv
    rw [Matrix.trace_vecMulVec]
    unfold dotProduct
    have : ∀ j, v j * star v j = ((‖v j‖^2 : ℝ) : ℂ) := by
      intro j
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have dens : ∀ z, WildeQIT.IsDensityOperator (σ z) := fun z =>
    ⟨by open scoped ComplexOrder in exact Matrix.posSemidef_vecMulVec_self_star _, unit _ (φn _)⟩
  have act : N = (WildeQIT.EntBreaking.cqChannel σ).comp (WildeQIT.EntBreaking.qcChannel Λ) := by
    refine Matrix.ext_linearMap ℂ (fun i i' => ?_)
    refine LinearMap.ext_ring ?_
    show N (Matrix.single i i' (1:ℂ)) = ∑ z, (Matrix.diagonal (fun k => (Λ k * Matrix.single i i' (1:ℂ)).trace)) z z • σ z
    rw [hD, ← f.symm.sum_comp (fun x => ((w x : ℂ) * (u x i * star (u x i'))) • Matrix.vecMulVec (φ x) (star (φ x)))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Matrix.diagonal_apply_eq, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    congr 1
    show _ = ((w (f.symm z) : ℝ) : ℂ) * (star (u (f.symm z) i') * u (f.symm z) i)
    ring
  refine ⟨_, Λ, σ, ⟨fun z => ?_, ?_⟩, dens, act⟩
  · open scoped ComplexOrder in
    have h := (Matrix.posSemidef_vecMulVec_self_star (star (u (f.symm z)))).smul
      (show (0:ℂ) ≤ ((w (f.symm z) : ℝ) : ℂ) by exact_mod_cast w0 _)
    rw [star_star] at h
    exact h
  · refine WCK.tr_pair _ _ (fun X => ?_)
    rw [Matrix.one_mul, Matrix.sum_mul, Matrix.trace_sum, ← hN.2 X]
    have h := congrArg (fun F : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ => (F X).trace) act
    rw [h]
    show _ = (∑ z, (Matrix.diagonal (fun k => (Λ k * X).trace)) z z • σ z).trace
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Matrix.diagonal_apply_eq, Matrix.trace_smul, (dens z).2, smul_eq_mul, mul_one]


end WildeQIT.EntBreaking

