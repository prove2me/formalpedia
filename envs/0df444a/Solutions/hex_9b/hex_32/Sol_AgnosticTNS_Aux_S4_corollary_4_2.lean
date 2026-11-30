-- Prove2me | solution 1 for AgnosticTNS.Aux.S4.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:20.043135+00:00
-- url     : https://prove2.me/submissions/46effc04-3c20-4cdb-8a34-cbb782108ba2

import Mathlib
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
import Theorems.hex_c7.hex_1a.Thm_AgnosticTNS_claim_2_2
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
open Matrix
open scoped ComplexOrder Kronecker

namespace AgnosticTNS.Aux.S4.C1

set_option linter.unusedSectionVars false
variable {n d : ℕ}

abbrev ex (d : ℕ) (A : Finset (Fin n)) :
    (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Fin d)

lemma ex_symm_mem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∈ A) : (ex d A).symm (a, b) i = a ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma ex_symm_nmem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∉ A) : (ex d A).symm (a, b) i = b ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma embed_sub (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X).submatrix (ex d A).symm (ex d A).symm = X ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, embedOp, of_apply, kronecker_apply, one_apply]
  have h1 : (fun x : ↥A => (ex d A).symm (a, b) x.1) = a := by
    funext x; exact ex_symm_mem A a b x.1 x.2
  have h2 : (fun x : ↥A => (ex d A).symm (a', b') x.1) = a' := by
    funext x; exact ex_symm_mem A a' b' x.1 x.2
  rw [h1, h2]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos (fun i hi => by rw [ex_symm_nmem A a b i hi, ex_symm_nmem A a' b i hi]), if_pos rfl,
      mul_one]
  · rw [if_neg hb, mul_zero, if_neg]
    intro h; apply hb; funext j
    have := h j.1 j.2
    rwa [ex_symm_nmem A a b j.1 j.2, ex_symm_nmem A a' b' j.1 j.2] at this

lemma embed_eq (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X = (X ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (ex d A) (ex d A) := by
  rw [← embed_sub, submatrix_submatrix]; simp

lemma embed_mul (A : Finset (Fin n)) (X Y : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A (X * Y) = embedOp A X * embedOp A Y := by
  rw [embed_eq, embed_eq, embed_eq, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

lemma embed_one (A : Finset (Fin n)) :
    embedOp A (1 : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) = 1 := by
  rw [embed_eq, one_kronecker_one]; simp

lemma embed_conjTranspose (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X)ᴴ = embedOp A Xᴴ := by
  rw [embed_eq, embed_eq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]


lemma ptrace_eq (A : Finset (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A X = WildeQIT.partialTraceRight (X.submatrix (ex d A).symm (ex d A).symm) := by
  ext a b
  simp only [ptrace, of_apply, WildeQIT.partialTraceRight, submatrix_apply]
  have key : ∀ x y : Fin n → Fin d,
      ((∀ i : ↥A, x i = a i) ∧ (∀ i : ↥A, y i = b i) ∧ (∀ i, i ∉ A → x i = y i)) ↔
      ((ex d A x).1 = a ∧ (ex d A y).1 = b ∧ (ex d A x).2 = (ex d A y).2) := by
    intro x y
    simp only [ex, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  simp_rw [key]
  rw [← (ex d A).symm.sum_comp]
  simp_rw [← (ex d A).symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [if_neg]; tauto
      · simp
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
    · simp
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
  · simp



noncomputable def nsq {ι : Type} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma star_dot_self {ι : Type} [Fintype ι] (x : ι → ℂ) : star x ⬝ᵥ x = ((nsq x : ℝ) : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- the coefficient matrix of `ψ` across `S | Sᶜ` -/
noncomputable def Mm (S : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    Matrix (↥S → Fin d) ({i // i ∉ S} → Fin d) ℂ :=
  Matrix.of fun a b => ψ ((ex d S).symm (a, b))

lemma ptrace_pure (S : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    ptrace S (vecMulVec ψ (star ψ)) = Mm S ψ * (Mm S ψ)ᴴ := by
  rw [ptrace_eq]; ext a a'
  simp only [WildeQIT.partialTraceRight, Mm, of_apply, mul_apply, vecMulVec_apply,
    submatrix_apply, conjTranspose_apply, Pi.star_apply]

lemma embed_mulVec (S : Finset (Fin n)) (U : Matrix (↥S → Fin d) (↥S → Fin d) ℂ)
    (ψ : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    (embedOp S U *ᵥ ψ) x = (U * Mm S ψ) (ex d S x).1 (ex d S x).2 := by
  rw [embed_eq, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, mulVec, dotProduct, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mul_apply, Mm, of_apply]

lemma nsq_embed_unitary (S : Finset (Fin n))
    (U : Matrix (↥S → Fin d) (↥S → Fin d) ℂ)
    (hU : Uᴴ * U = 1) (ψ : (Fin n → Fin d) → ℂ) :
    ∑ x, ‖(embedOp S U *ᵥ ψ) x‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  have hMM : (embedOp S U)ᴴ * embedOp S U = 1 := by
    rw [embed_conjTranspose, ← embed_mul, hU, embed_one]
  have h1 : star (embedOp S U *ᵥ ψ) ⬝ᵥ (embedOp S U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hMM, one_mulVec]
  rw [star_dot_self, star_dot_self] at h1
  exact_mod_cast h1

lemma nu_of_vanish (hd : 1 ≤ d) (A : Finset (Fin n)) (φ : (Fin n → Fin d) → ℂ)
    (h : ∀ x, (∃ q ∈ A, (x q : ℕ) ≠ 0) → φ x = 0) :
    ∃ ν : ({i // i ∉ A} → Fin d) → ℂ, ∑ z, ‖ν z‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 ∧
      ∀ x, φ x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by
  set z0 : ↥A → Fin d := fun _ => ⟨0, hd⟩ with hz0
  refine ⟨fun z => φ ((ex d A).symm (z0, z)), ?_, ?_⟩
  · rw [← (ex d A).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single z0]
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      have : ∃ q ∈ A, (((ex d A).symm (a, b)) q : ℕ) ≠ 0 := by
        by_contra hc
        push Not at hc
        apply ha; funext q
        rw [hz0]; apply Fin.ext
        have := hc q.1 q.2
        rwa [ex_symm_mem A a b q.1 q.2] at this
      rw [h _ this]; simp
    · simp
  · intro x
    split_ifs with hx
    · congr 1
      funext i
      by_cases hi : i ∈ A
      · rw [ex_symm_mem A _ _ i hi]; exact Fin.ext (hx i hi)
      · rw [ex_symm_nmem A _ _ i hi]
    · push Not at hx
      exact h x hx

lemma row_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β ℂ) (hH : (M * Mᴴ).IsHermitian) (b : α) (hb : hH.eigenvalues b = 0) (z : β) :
    (star (hH.eigenvectorUnitary : Matrix α α ℂ) * M) b z = 0 := by
  set V : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  set R := star V * M
  have hcol : ∀ a, ((M * Mᴴ) * V) a b = 0 := by
    intro a
    have h := hH.mulVec_eigenvectorBasis b
    rw [hb, zero_smul] at h
    have := congrFun h a
    simpa [mulVec, dotProduct, mul_apply, V, IsHermitian.eigenvectorUnitary_apply] using this
  have hRR : (R * Rᴴ) b b = 0 := by
    have : R * Rᴴ = star V * ((M * Mᴴ) * V) := by
      simp only [R, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [this, mul_apply]
    exact Finset.sum_eq_zero fun a _ => by rw [hcol a, mul_zero]
  rw [mul_apply] at hRR
  have hs : ∑ z, ((Complex.normSq (R b z) : ℝ) : ℂ) = 0 := by
    rw [← hRR]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  have hs' : ∑ z, Complex.normSq (R b z) = 0 := by exact_mod_cast hs
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Complex.normSq_nonneg (R b z))).mp hs' z
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

/-- core: a rank bound `≤ d^{|S|-|A|}` gives a disentangling unitary. -/
lemma disent (hd : 1 ≤ d) (S A : Finset (Fin n)) (hAS : A ⊆ S) (ψ : (Fin n → Fin d) → ℂ)
    (hcard : (ptrace S (vecMulVec ψ (star ψ))).rank ≤ d ^ (S.card - A.card)) :
    ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ,
      ∀ x, (∃ q ∈ A, (x q : ℕ) ≠ 0) → (embedOp S U *ᵥ ψ) x = 0 := by
  classical
  set M := Mm S ψ
  have hρ := ptrace_pure S ψ
  have hH : (M * Mᴴ).IsHermitian := isHermitian_mul_conjTranspose_self M
  set V : Matrix (↥S → Fin d) (↥S → Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (↥S → Fin d) (↥S → Fin d) ℂ)
  let Zp : (↥S → Fin d) → Prop := fun a => ∀ q : ↥S, q.1 ∈ A → (a q : ℕ) = 0
  -- cardinality of the zero-on-A configurations
  have hZ : d ^ (S.card - A.card) ≤ Fintype.card {a // Zp a} := by
    let T := {q : ↥S // q.1 ∉ A}
    have h1 : S.card - A.card ≤ Fintype.card T := by
      have e1 : Fintype.card T = Fintype.card ↥S - Fintype.card {q : ↥S // q.1 ∈ A} :=
        Fintype.card_subtype_compl _
      have e2 : Fintype.card {q : ↥S // q.1 ∈ A} ≤ A.card := by
        have := Fintype.card_le_of_injective (fun q : {q : ↥S // q.1 ∈ A} =>
          (⟨q.1.1, q.2⟩ : ↥A)) (fun q q' h => by
            apply Subtype.ext; apply Subtype.ext
            simpa using congrArg Subtype.val h)
        simpa using this
      rw [e1, Fintype.card_coe]; omega
    have h2 : Fintype.card (T → Fin d) ≤ Fintype.card {a // Zp a} := by
      refine Fintype.card_le_of_injective (fun b => ⟨fun q => if h : q.1 ∈ A then ⟨0, hd⟩
        else b ⟨q, h⟩, fun q hq => by simp [hq]⟩) ?_
      intro b b' hbb
      funext t
      have := congrFun (congrArg Subtype.val hbb) t.1
      simpa [t.2] using this
    rw [Fintype.card_fun, Fintype.card_fin] at h2
    exact (Nat.pow_le_pow_right hd h1).trans h2
  have hN : Fintype.card {j // hH.eigenvalues j ≠ 0} ≤ Fintype.card {a // Zp a} := by
    rw [← hH.rank_eq_card_non_zero_eigs, ← hρ]; exact hcard.trans hZ
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hN
  let g' : {j // hH.eigenvalues j ≠ 0} ↪ (↥S → Fin d) := g.trans (Function.Embedding.subtype _)
  let e := Equiv.ofInjective g' g'.injective
  let π := e.extendSubtype
  have hπ : ∀ j, hH.eigenvalues j ≠ 0 → Zp (π j) := by
    intro j hj
    have h := Equiv.extendSubtype_apply_of_mem e j hj
    rw [h]
    obtain ⟨_, ⟨k, rfl⟩⟩ := e ⟨j, hj⟩
    exact (g k).2
  set U : Matrix (↥S → Fin d) (↥S → Fin d) ℂ := (star V).submatrix π.symm (Equiv.refl _) with hU
  refine ⟨U, ?_, ?_⟩
  · have hsU : star U = V.submatrix (Equiv.refl _) π.symm := by
      ext a b; simp [hU, Matrix.star_apply]
    rw [Matrix.mem_unitaryGroup_iff, hsU, hU, submatrix_mul_equiv, Unitary.coe_star_mul_self]
    exact submatrix_one_equiv _
  · intro x hx
    rw [embed_mulVec]
    have hUM : U * M = (star V * M).submatrix π.symm id := by
      ext a b; simp [hU, mul_apply]
    rw [hUM, submatrix_apply]
    apply row_zero M hH
    by_contra hne
    have := hπ _ hne
    rw [Equiv.apply_symm_apply] at this
    obtain ⟨q, hq, hq0⟩ := hx
    apply hq0
    have h2 := this ⟨q, hAS hq⟩ hq
    simpa [ex, Equiv.piEquivPiSubtypeProd] using h2


lemma le_pow_ceil_logb (hd : 2 ≤ d) (R : ℕ) : R ≤ d ^ ⌈Real.logb d R⌉₊ := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0; exact Nat.zero_le _
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hR : (0 : ℝ) < R := by exact_mod_cast hpos
  have h1 : (R : ℝ) = (d : ℝ) ^ Real.logb d R := (Real.rpow_logb (by linarith) hd1.ne' hR).symm
  have h2 : (d : ℝ) ^ Real.logb d R ≤ (d : ℝ) ^ (⌈Real.logb d R⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd1.le (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h1.le.trans h2

lemma ceil_logb_le (hd : 2 ≤ d) (R m : ℕ) (h : R ≤ d ^ m) : ⌈Real.logb d R⌉₊ ≤ m := by
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0; simp
  apply Nat.ceil_le.mpr
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hR : (0 : ℝ) < R := by exact_mod_cast hpos
  rw [Real.logb_le_iff_le_rpow hd1 hR, Real.rpow_natCast]
  exact_mod_cast h

theorem c41 {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ψ : (Fin n → Fin d) → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (S : Finset (Fin n)) (R : ℕ)
    (hR : (ptrace S (vecMulVec ψ (star ψ))).rank = R) :
    (∀ A ⊆ S, A.card + ⌈Real.logb d R⌉₊ ≤ S.card →
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0) ∧
    ∃ A ⊆ S, A.card = S.card - ⌈Real.logb d R⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by
  have part1 : ∀ A ⊆ S, A.card + ⌈Real.logb d R⌉₊ ≤ S.card →
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by
    intro A hAS hc
    have hRpow : R ≤ d ^ (S.card - A.card) :=
      (le_pow_ceil_logb hd R).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨U, hU, hvan⟩ := disent (by omega) S A hAS ψ (hR ▸ hRpow)
    obtain ⟨ν, hν, hνx⟩ := nu_of_vanish (by omega) A _ hvan
    refine ⟨U, hU, ν, ?_, hνx⟩
    have hU' : Uᴴ * U = 1 := by
      rw [← star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').mp hU
    rw [hν, nsq_embed_unitary S U hU' ψ, hψ]
  refine ⟨part1, ?_⟩
  have hcS : ⌈Real.logb d R⌉₊ ≤ S.card := by
    apply ceil_logb_le hd
    rw [← hR]
    refine (Matrix.rank_le_card_width _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq (show S.card - ⌈Real.logb d R⌉₊ ≤ S.card by omega)
  exact ⟨A, hAS, hAc, part1 A hAS (by omega)⟩


lemma from_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ψ : (Fin n → Fin d) → ℂ)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (S : Finset (Fin n)) (B : ℝ)
    (hB : Real.logb d ((ptrace S (vecMulVec ψ (star ψ))).rank : ℕ) ≤ B) :
    ∃ A ⊆ S, A.card = S.card - ⌈B⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by
  have h41 := c41 hn hd ψ hψ S _ rfl
  have hcR := Nat.ceil_mono hB
  have hRS : ⌈Real.logb d ((ptrace S (vecMulVec ψ (star ψ))).rank : ℕ)⌉₊ ≤ S.card := by
    apply ceil_logb_le hd
    refine (Matrix.rank_le_card_width _).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq (show S.card - ⌈B⌉₊ ≤ S.card by omega)
  exact ⟨A, hAS, hAc, h41.1 A hAS (by omega)⟩

lemma logb_rank_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n))
    (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNS d G w) (S : Finset (Fin n)) :
    Real.logb d ((ptrace S (vecMulVec ψ (star ψ))).rank : ℕ) ≤
      ∑ e ∈ cut G S, Real.logb d (w e) := by
  have h22 := (claim_2_2 hn hd G w ψ hψ S).1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hnn : ∀ e, 0 ≤ Real.logb d (w e) := by
    intro e
    rcases Nat.eq_zero_or_pos (w e) with h0 | hpos
    · rw [h0]; simp
    · exact Real.logb_nonneg hd1 (by exact_mod_cast hpos)
  rcases Nat.eq_zero_or_pos (ptrace S (vecMulVec ψ (star ψ))).rank with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero]
    exact Finset.sum_nonneg fun e _ => hnn e
  have hprod : 0 < ∏ e ∈ cut G S, w e := lt_of_lt_of_le hpos h22
  have hw : ∀ e ∈ cut G S, (w e : ℝ) ≠ 0 := by
    intro e he
    have := Finset.prod_ne_zero_iff.mp hprod.ne' e he
    exact_mod_cast this
  rw [← Real.logb_prod _ _ hw]
  apply Real.logb_le_logb_of_le hd1 (by exact_mod_cast hpos)
  exact_mod_cast h22

end AgnosticTNS.Aux.S4.C1

open AgnosticTNS
open AgnosticTNS.Aux.S4.C1 in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    (∀ (w : G.edgeSet → ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNS d G w →
      ∃ A ⊆ S, A.card = S.card - ⌈∑ e ∈ cut G S, Real.logb d (w e)⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0) ∧
    ∀ (χ : ℕ) (ψ : (Fin n → Fin d) → ℂ), ψ ∈ TNSchi d G χ →
      ∃ A ⊆ S, A.card = S.card - ⌈((cut G S).card : ℝ) * Real.logb d χ⌉₊ ∧
      ∃ U ∈ Matrix.unitaryGroup (↥S → Fin d) ℂ, ∃ ν : ({i // i ∉ A} → Fin d) → ℂ,
        ∑ z, ‖ν z‖ ^ 2 = 1 ∧
        ∀ x, (embedOp S U *ᵥ ψ) x = if ∀ q ∈ A, (x q : ℕ) = 0 then ν (fun i => x i.1) else 0 := by
  refine ⟨fun w ψ hψ => from_bound hn hd ψ hψ.2 S _ (logb_rank_le hn hd G w ψ hψ S), ?_⟩
  intro χ ψ hψ
  simp only [TNSchi, Set.mem_iUnion] at hψ
  obtain ⟨w, hwχ, hψ⟩ := hψ
  apply from_bound hn hd ψ hψ.2 S
  refine (logb_rank_le hn hd G w ψ hψ S).trans ?_
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have : ∀ e ∈ cut G S, Real.logb d (w e) ≤ Real.logb d χ := by
    intro e _
    apply Real.logb_le_logb_of_le hd1 (by exact_mod_cast (hwχ e).1)
    exact_mod_cast (hwχ e).2
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
