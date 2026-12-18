-- Prove2me | solution 1 for QMA2QuantumSep.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:07:15.538885+00:00
-- url     : https://prove2.me/submissions/2c23216f-13e8-4b2e-9c3a-1830bde3746d

import Mathlib
import Definitions.hex_cf.hex_9b.Def_QMA2QuantumSep_QueryModel
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Theorems.hex_91.hex_91.Thm_HKOT23_BHH_symmetric_word_function_mem_tensor_span
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_bd.hex_e4.Thm_QMA2QuantumSep_lemma_4_2
import Theorems.hex_ef.hex_b1.Thm_QMA2QuantumSep_lemma_4_3
import Theorems.hex_d6.hex_6a.Thm_QMA2QuantumSep_lemma_5_5
import Theorems.hex_26.hex_8b.Thm_MomentSearch_theorem_24

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false

noncomputable section
open scoped ComplexConjugate Matrix

namespace L43

/-! ## words and monomials -/

section Words
variable {E : Type} [Fintype E] [DecidableEq E]

/-- the multiplicity vector of a word -/
def wm {t : ℕ} (Y : Fin t → E) : E →₀ ℕ := ∑ i, Finsupp.single (Y i) 1

lemma wm_perm {t : ℕ} (Y : Fin t → E) (τ : Equiv.Perm (Fin t)) : wm (Y ∘ τ) = wm Y := by
  unfold wm
  exact Equiv.sum_comp τ (fun i => Finsupp.single (Y i) 1)

lemma prod_word' {t : ℕ} (x : E → ℂ) (Y : Fin t → E) :
    ∏ i, x (Y i) = (wm Y).prod (fun e k => x e ^ k) := by
  induction t with
  | zero => simp [wm]
  | succ t ih =>
    rw [Fin.prod_univ_succ, ih (fun i => Y i.succ)]
    have : wm Y = Finsupp.single (Y 0) 1 + wm (fun i => Y i.succ) := by
      unfold wm; rw [Fin.sum_univ_succ]
    rw [this, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]; simp

lemma prod_word {t : ℕ} (x : E → ℂ) (Y : Fin t → E) :
    ∏ i, x (Y i) = MvPolynomial.eval x (MvPolynomial.monomial (wm Y) 1) := by
  rw [MvPolynomial.eval_monomial, one_mul, prod_word']

lemma wm_degree {t : ℕ} (Y : Fin t → E) : (wm Y).degree = t := by
  induction t with
  | zero => simp [wm]
  | succ t ih =>
    have : wm Y = Finsupp.single (Y 0) 1 + wm (fun i => Y i.succ) := by
      unfold wm; rw [Fin.sum_univ_succ]
    rw [this, map_add, ih, Finsupp.degree_single]; ring

lemma wm_surj (t : ℕ) (s : E →₀ ℕ) (hs : s.degree = t) : ∃ Y : Fin t → E, wm Y = s := by
  induction t generalizing s with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have : s = 0 := by
      rw [Finsupp.degree_eq_zero_iff] at hs; exact hs
    subst this; simp [wm]
  | succ t ih =>
    have hne : s ≠ 0 := by intro h; subst h; simp at hs
    obtain ⟨e, he⟩ : ∃ e, e ∈ s.support := Finsupp.support_nonempty_iff.2 hne
    have hse : 1 ≤ s e := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
    set s' := s - Finsupp.single e 1
    have hs' : s = Finsupp.single e 1 + s' := by
      ext a; simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases ha : a = e
      · subst ha; simp; omega
      · simp [Finsupp.single_apply, Ne.symm ha]
    have hdeg : s'.degree = t := by
      have := congrArg Finsupp.degree hs'
      rw [map_add, Finsupp.degree_single, hs] at this; omega
    obtain ⟨Y', hY'⟩ := ih s' hdeg
    refine ⟨Fin.cons e Y', ?_⟩
    unfold wm; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hs']; congr 1

lemma tensor_rep (t : ℕ) (F : MvPolynomial E ℂ) (hF : F.IsHomogeneous t) :
    ∃ M : (Fin t → E) → ℂ, (∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → E), M (Y ∘ τ) = M Y) ∧
      ∀ x : E → ℂ, MvPolynomial.eval x F = ∑ Y : Fin t → E, M Y * ∏ i, x (Y i) := by
  classical
  let fib : (E →₀ ℕ) → Finset (Fin t → E) := fun s => Finset.univ.filter (fun Y => wm Y = s)
  refine ⟨fun Y => MvPolynomial.coeff (wm Y) F / ((fib (wm Y)).card : ℂ), ?_, ?_⟩
  · intro τ Y; simp only [wm_perm]
  · intro x
    simp_rw [prod_word x]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image wm) (g := wm)
      (fun Y _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    have h2 : ∀ s ∈ Finset.univ.image (wm (t := t)),
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin t → E => wm Y = s),
          MvPolynomial.coeff (wm Y) F / ((fib (wm Y)).card : ℂ) *
            MvPolynomial.eval x (MvPolynomial.monomial (wm Y) 1) =
        MvPolynomial.coeff s F * MvPolynomial.eval x (MvPolynomial.monomial s 1) := by
      intro s hs
      obtain ⟨Y₀, _, hY₀⟩ := Finset.mem_image.1 hs
      have hc : ((fib s).card : ℂ) ≠ 0 := by
        rw [Nat.cast_ne_zero]; exact Finset.card_ne_zero.2 ⟨Y₀, by simp [fib, hY₀]⟩
      rw [Finset.sum_congr rfl (fun Y hY => by rw [(Finset.mem_filter.1 hY).2])]
      rw [Finset.sum_const]
      show ((fib s).card) • _ = _
      rw [nsmul_eq_mul]
      field_simp
    rw [Finset.sum_congr rfl h2]
    conv_lhs => rw [F.as_sum, map_sum]
    have hmono : ∀ s : E →₀ ℕ, MvPolynomial.eval x (MvPolynomial.monomial s (MvPolynomial.coeff s F)) =
        MvPolynomial.coeff s F * MvPolynomial.eval x (MvPolynomial.monomial s 1) := by
      intro s; simp [MvPolynomial.eval_monomial]
    simp_rw [hmono]
    apply Finset.sum_subset
    · intro s hs
      have hdeg : s.degree = t := by
        have := hF (MvPolynomial.mem_support_iff.1 hs)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      obtain ⟨Y, hY⟩ := wm_surj t s hdeg
      exact Finset.mem_image.2 ⟨Y, Finset.mem_univ _, hY⟩
    · intro s _ hs
      rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul]

lemma polar (t : ℕ) (N : (Fin t → E) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → E), N (Y ∘ τ) = N Y)
    (h0 : ∀ x : E → ℂ, ∑ Y : Fin t → E, N Y * ∏ i, x (Y i) = 0) : N = 0 := by
  classical
  let Λ : ((Fin t → E) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∑ Y, N Y * g Y
      map_add' := fun g h => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun Y _ => by ring) }
  have hspan := HKOT23.BHH.symmetric_word_function_mem_tensor_span t (fun Y => conj (N Y))
    (fun τ Y => by simp only [hsym])
  have hle : Submodule.span ℂ (Set.range (fun x : E → ℂ => fun w : Fin t → E => ∏ i, x (w i))) ≤
      LinearMap.ker Λ := by
    rw [Submodule.span_le]
    rintro g ⟨x, rfl⟩
    exact h0 x
  have hz : Λ (fun Y => conj (N Y)) = 0 := hle hspan
  have hz' : ∑ Y, (‖N Y‖ ^ 2 : ℝ) = 0 := by
    have : (∑ Y, ((‖N Y‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← hz]; refine Finset.sum_congr rfl (fun Y _ => ?_)
      rw [Complex.mul_conj']; push_cast; ring
    exact_mod_cast this
  funext Y
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun Y _ => sq_nonneg ‖N Y‖)).1 hz' Y (Finset.mem_univ _)
  simpa using this

lemma eval_smul_hom (t : ℕ) (F : MvPolynomial E ℂ) (hF : F.IsHomogeneous t) (c : ℂ) (y : E → ℂ) :
    MvPolynomial.eval (c • y) F = c ^ t * MvPolynomial.eval y F := by
  obtain ⟨M, _, hM⟩ := tensor_rep t F hF
  rw [hM, hM, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- homogeneous components of an invariant polynomial are invariant -/
lemma hom_invariant (L : ℕ) (G : MvPolynomial E ℂ) (hdeg : G.totalDegree ≤ L) (y₁ y₂ : E → ℂ)
    (h : ∀ c : ℂ, MvPolynomial.eval (c • y₁) G = MvPolynomial.eval (c • y₂) G) (t : ℕ) :
    MvPolynomial.eval y₁ (MvPolynomial.homogeneousComponent t G) =
      MvPolynomial.eval y₂ (MvPolynomial.homogeneousComponent t G) := by
  classical
  by_cases ht : t ≤ L
  · have hsum : ∀ (c : ℂ) (y : E → ℂ), MvPolynomial.eval (c • y) G =
        ∑ i ∈ Finset.range (L + 1), c ^ i * MvPolynomial.eval y (MvPolynomial.homogeneousComponent i G) := by
      intro c y
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega : G.totalDegree + 1 ≤ L + 1))]
      · exact Finset.sum_congr rfl (fun i _ =>
          eval_smul_hom i _ (MvPolynomial.homogeneousComponent_isHomogeneous i G) c y)
      · intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        rw [MvPolynomial.homogeneousComponent_eq_zero i G (by omega), map_zero]
    let Q : Polynomial ℂ := ∑ i ∈ Finset.range (L + 1),
      Polynomial.C (MvPolynomial.eval y₁ (MvPolynomial.homogeneousComponent i G) -
        MvPolynomial.eval y₂ (MvPolynomial.homogeneousComponent i G)) * Polynomial.X ^ i
    have hQ : Q = 0 := by
      apply Polynomial.funext
      intro c
      simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have := h c
      rw [hsum, hsum] at this
      rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hc := congrArg (fun P => Polynomial.coeff P t) hQ
    simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range,
      Polynomial.coeff_zero] at hc
    rw [if_pos (by omega)] at hc
    exact sub_eq_zero.1 hc
  · rw [MvPolynomial.homogeneousComponent_eq_zero t G (by omega), map_zero, map_zero]

end Words

/-! ## conjugation invariance of the coefficient tensor -/

section Conj
variable {R : Type} [Fintype R] [DecidableEq R]

/-- `x ↦ ev (W X Wᴴ)` on entry functions -/
def conjE (W : Matrix R R ℂ) (x : R × R → ℂ) : R × R → ℂ :=
  fun e => ∑ z : R × R, W e.1 z.1 * x z * conj (W e.2 z.2)

def MW {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) : (Fin t → R × R) → ℂ :=
  fun Z => ∑ Y, M Y * ∏ i, (W (Y i).1 (Z i).1 * conj (W (Y i).2 (Z i).2))

lemma eval_conjE {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) (x : R × R → ℂ) :
    ∑ Y, M Y * ∏ i, conjE W x (Y i) = ∑ Z, MW W M Z * ∏ i, x (Z i) := by
  unfold conjE MW
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Z _ => Finset.sum_congr rfl (fun Y _ => ?_))
  rw [mul_assoc]; congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  ring

lemma MW_sym {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → R × R), M (Y ∘ τ) = M Y)
    (τ : Equiv.Perm (Fin t)) (Z : Fin t → R × R) : MW W M (Z ∘ τ) = MW W M Z := by
  unfold MW
  rw [← (Equiv.arrowCongr τ.symm (Equiv.refl (R × R))).sum_comp]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  have hY : (Equiv.arrowCongr τ.symm (Equiv.refl (R × R))) Y = Y ∘ τ := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [hY, hsym]
  congr 1
  exact Equiv.prod_comp τ (fun i => W (Y i).1 (Z i).1 * conj (W (Y i).2 (Z i).2))

lemma MW_eq {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → R × R), M (Y ∘ τ) = M Y)
    (hinv : ∀ x : R × R → ℂ, ∑ Y, M Y * ∏ i, conjE W x (Y i) = ∑ Y, M Y * ∏ i, x (Y i)) :
    MW W M = M := by
  have := polar t (fun Z => MW W M Z - M Z)
    (fun τ Z => by simp only [MW_sym W M hsym, hsym])
    (fun x => by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← eval_conjE, hinv, sub_self])
  funext Z
  have h := congrFun this Z
  simp only [Pi.zero_apply, sub_eq_zero] at h
  exact h

def tp (W : Matrix R R ℂ) (t : ℕ) : Matrix (Fin t → R) (Fin t → R) ℂ :=
  fun y z => ∏ i, W (y i) (z i)

def Mm {t : ℕ} (M : (Fin t → R × R) → ℂ) : Matrix (Fin t → R) (Fin t → R) ℂ :=
  fun y y' => M (fun i => (y i, y' i))

lemma sum_split_words {t : ℕ} (f : (Fin t → R × R) → ℂ) :
    ∑ Y, f Y = ∑ y : Fin t → R, ∑ y' : Fin t → R, f (fun i => (y i, y' i)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => R) (fun _ => R)) _ _
    (fun Y => rfl)

lemma MW_mat {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) (z z' : Fin t → R) :
    MW W M (fun i => (z i, z' i)) = ((tp W t)ᵀ * Mm M * (tp W t).map conj) z z' := by
  unfold MW
  rw [sum_split_words]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Mm, tp, map_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

lemma tp_unitary (W : Matrix R R ℂ) (hW : W * Wᴴ = 1) (t : ℕ) :
    (tp W t).map conj * (tp W t)ᵀ = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, tp, map_prod]
  have e1 : ∀ y : Fin t → R, (∏ i, conj (W (u i) (y i))) * ∏ i, W (v i) (y i) =
      ∏ i, (conj (W (u i) (y i)) * W (v i) (y i)) := fun y => (Finset.prod_mul_distrib).symm
  simp_rw [e1]
  rw [show (∑ y : Fin t → R, ∏ i, conj (W (u i) (y i)) * W (v i) (y i)) =
      ∏ i, ∑ r, conj (W (u i) r) * W (v i) r from
      (Fintype.prod_sum (fun i r => conj (W (u i) r) * W (v i) r)).symm]
  have hrow : ∀ a b : R, ∑ r, conj (W a r) * W b r = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hW b) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    rw [show (∑ r, conj (W a r) * W b r) = ∑ r, W b r * star (W a r) from
      Finset.sum_congr rfl (fun r _ => by rw [mul_comm]; rfl), this]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hrow]
  rw [Finset.prod_ite_zero, Matrix.one_apply, Finset.prod_const_one]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies, funext_iff]

lemma comm_of_MW {t : ℕ} (W : Matrix R R ℂ) (hW : W * Wᴴ = 1) (M : (Fin t → R × R) → ℂ)
    (hM : MW W M = M) : Mm M * tp (W.map conj) t = tp (W.map conj) t * Mm M := by
  have h1 : (tp W t)ᵀ * Mm M * (tp W t).map conj = Mm M := by
    ext z z'
    rw [← MW_mat, hM]; rfl
  have h2 := tp_unitary W hW t
  have htp : tp (W.map conj) t = (tp W t).map conj := by
    ext y z; simp [tp, map_prod]
  rw [htp]
  calc Mm M * (tp W t).map conj = ((tp W t).map conj * (tp W t)ᵀ) * Mm M * (tp W t).map conj := by
        rw [h2, Matrix.one_mul]
    _ = (tp W t).map conj * ((tp W t)ᵀ * Mm M * (tp W t).map conj) := by
        simp only [Matrix.mul_assoc]
    _ = (tp W t).map conj * Mm M := by rw [h1]

end Conj

/-! ## the commutant of `U^{⊗t} ⊗ V^{⊗t}` -/

section Comm
open IncoherentPurity.Adaptive

variable {D t : ℕ}

abbrev Wd (D t : ℕ) := Fin t → Fin D

lemma tensorPower_one : tensorPower (1 : Matrix (Fin D) (Fin D) ℂ) t = 1 := by
  ext y z
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · have : ∃ i, y i ≠ z i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem commutant_UV (N : Matrix (Wd D t × Wd D t) (Wd D t × Wd D t) ℂ)
    (hN : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      N * Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) =
        Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) * N) :
    N ∈ Submodule.span ℂ (Set.range (fun p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) =>
      Matrix.kroneckerMap (· * ·) (permutationOp D t p.1) (permutationOp D t p.2))) := by
  classical
  set P := permutationOp D t
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ P
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  set w := P ∘ a
  -- blocks
  let blk : Wd D t → Wd D t → Matrix (Wd D t) (Wd D t) ℂ := fun β β' α α' => N (α, β) (α', β')
  have hblkP : ∀ β β', blk β β' ∈ Submodule.span ℂ (Set.range w) := by
    intro β β'
    rw [hsp]
    apply HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
    intro U
    have h := hN U.val U.2 1 (one_mem _)
    rw [tensorPower_one] at h
    ext α α''
    have := congrFun (congrFun h (α, β)) (α'', β')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    show ∑ x, tensorPower U.val t α x * N (x, β) (α'', β') =
      ∑ x, N (α, β) (x, β') * tensorPower U.val t x α''
    exact this.symm
  let blkS : Wd D t → Wd D t → Submodule.span ℂ (Set.range w) := fun β β' => ⟨blk β β', hblkP β β'⟩
  let c : Wd D t → Wd D t → κ →₀ ℂ := fun β β' => hli.repr (blkS β β')
  have hrep : ∀ β β', blk β β' = ∑ k, c β β' k • w k := by
    intro β β'
    have := hli.linearCombination_repr (blkS β β')
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at this
    · exact this.symm
    · intro i; simp
  let C : κ → Matrix (Wd D t) (Wd D t) ℂ := fun k β β' => c β β' k
  have hC : ∀ k, C k ∈ Submodule.span ℂ (Set.range P) := by
    intro k
    apply HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
    intro V
    have h := hN 1 (one_mem _) V.val V.2
    rw [tensorPower_one] at h
    have heq : ∀ β β'', ∑ β', tensorPower V.val t β' β'' • blkS β β' =
        ∑ β', tensorPower V.val t β β' • blkS β' β'' := by
      intro β β''
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, blkS]
      ext α α''
      have := congrFun (congrFun h (α, β)) (α'', β'')
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blk]
      show ∑ x, tensorPower V.val t x β'' * N (α, β) (α'', x) =
        ∑ x, tensorPower V.val t β x * N (α, x) (α'', β'')
      rw [show (∑ x, tensorPower V.val t x β'' * N (α, β) (α'', x)) =
        ∑ x, N (α, β) (α'', x) * tensorPower V.val t x β'' from
        Finset.sum_congr rfl (fun x _ => mul_comm _ _), this]
    ext β β''
    have := congrArg (fun f => f k) (congrArg hli.repr (heq β β''))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    show ∑ x, tensorPower V.val t β x * (hli.repr (blkS x β'')) k =
      ∑ x, (hli.repr (blkS β x)) k * tensorPower V.val t x β''
    rw [← this]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  choose γ hγ using fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hC k)
  have hNsum : N = ∑ k, ∑ σ, γ k σ • Matrix.kroneckerMap (· * ·) (P (a k)) (P σ) := by
    ext ⟨α, β⟩ ⟨α', β'⟩
    have h1 := congrFun (congrFun (hrep β β') α) α'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    show blk β β' α α' = _
    rw [h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h2 := congrFun (congrFun (hγ k) β) β'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [show c β β' k = C k β β' from rfl, ← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [w, Function.comp]
    ring
  rw [hNsum]
  refine Submodule.sum_mem _ (fun k _ => Submodule.sum_mem _ (fun σ _ => ?_))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a k, σ), rfl⟩)

end Comm

/-! ## the first fundamental theorem for local-unitary invariants -/

section FFT
open IncoherentPurity.Adaptive QMA2QuantumSep

variable {D : ℕ}

abbrev ED (D : ℕ) := (Fin D × Fin D) × (Fin D × Fin D)

def ev (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : ED D → ℂ := fun e => X e.1 e.2

lemma conjE_ev (U V : Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    conjE (Matrix.kroneckerMap (· * ·) U V) (ev X) = ev (luConj U V X) := by
  funext e
  unfold conjE ev luConj
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma map_conj_mul_conjTranspose (U : Matrix (Fin D) (Fin D) ℂ) (hU : U * Uᴴ = 1) :
    U.map conj * (U.map conj)ᴴ = 1 := by
  ext i j
  have := congrFun (congrFun hU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at this ⊢
  have h2 : ∑ k, conj (U i k) * star (conj (U j k)) = conj (∑ k, U i k * star (U j k)) := by
    rw [map_sum]; exact Finset.sum_congr rfl (fun k _ => by simp)
  rw [h2, this]
  simp [Matrix.one_apply]

lemma kron_unitary (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    Matrix.kroneckerMap (· * ·) U V * (Matrix.kroneckerMap (· * ·) U V)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]

lemma kron_map_conj (U V : Matrix (Fin D) (Fin D) ℂ) :
    (Matrix.kroneckerMap (· * ·) U V).map conj =
      Matrix.kroneckerMap (· * ·) (U.map conj) (V.map conj) := by
  ext a b; simp [Matrix.kroneckerMap_apply]

def eW (D t : ℕ) : (Fin t → Fin D × Fin D) ≃ (Fin t → Fin D) × (Fin t → Fin D) :=
  Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Fin D) (fun _ => Fin D)

lemma tp_kron (t : ℕ) (U V : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.reindex (eW D t) (eW D t) (tp (Matrix.kroneckerMap (· * ·) U V) t) =
      Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) := by
  ext ⟨α, β⟩ ⟨α', β'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tp, tensorPower,
    Matrix.kroneckerMap_apply, eW, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
    Finset.prod_mul_distrib]

lemma perm_sum (t : ℕ) (π σ : Equiv.Perm (Fin t)) (y : Fin t → Fin D × Fin D)
    (f : (Fin t → Fin D × Fin D) → ℂ) :
    ∑ y', permutationOp D t π (fun i => (y i).1) (fun i => (y' i).1) *
      permutationOp D t σ (fun i => (y i).2) (fun i => (y' i).2) * f y' =
      f (fun i => ((y (π i)).1, (y (σ i)).2)) := by
  classical
  set y₀ : Fin t → Fin D × Fin D := fun i => ((y (π i)).1, (y (σ i)).2)
  have key : ∀ y', permutationOp D t π (fun i => (y i).1) (fun i => (y' i).1) *
      permutationOp D t σ (fun i => (y i).2) (fun i => (y' i).2) = if y' = y₀ then 1 else 0 := by
    intro y'
    simp only [permutationOp]
    by_cases h : y' = y₀
    · subst h
      rw [if_pos, if_pos, if_pos rfl, mul_one]
      · funext i; simp [y₀]
      · funext i; simp [y₀]
    · rw [if_neg h]
      by_cases h1 : (fun i => (y i).1) = (fun i => (y' i).1) ∘ ⇑π.symm
      · by_cases h2 : (fun i => (y i).2) = (fun i => (y' i).2) ∘ ⇑σ.symm
        · exfalso; apply h
          funext j
          have e1 := congrFun h1 (π j)
          have e2 := congrFun h2 (σ j)
          simp only [Function.comp, Equiv.symm_apply_apply] at e1 e2
          simp only [y₀]
          exact Prod.ext e1.symm e2.symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  simp_rw [key, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem fft_hom (t : ℕ) (F : MvPolynomial (ED D) ℂ) (hF : F.IsHomogeneous t)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) F = MvPolynomial.eval (ev X) F) :
    ∃ c : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) → ℂ, ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      MvPolynomial.eval (ev X) F = ∑ p, c p * jInv p.1.symm p.2.symm X := by
  classical
  obtain ⟨M, hsym, hM⟩ := tensor_rep t F hF
  have hMW : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      MW (Matrix.kroneckerMap (· * ·) U V) M = M := by
    intro U hU V hV
    apply MW_eq _ M hsym
    intro x
    rw [← hM, ← hM]
    have hx : x = ev (Matrix.of fun r c => x (r, c)) := by funext e; rfl
    rw [hx, conjE_ev, hinv _ U hU V hV]
  have hcomm : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      Mm M * tp (Matrix.kroneckerMap (· * ·) U V) t = tp (Matrix.kroneckerMap (· * ·) U V) t * Mm M := by
    intro U hU V hV
    have hU' : U.map conj * (U.map conj)ᴴ = 1 :=
      map_conj_mul_conjTranspose U (Matrix.mem_unitaryGroup_iff.1 hU)
    have hV' : V.map conj * (V.map conj)ᴴ = 1 :=
      map_conj_mul_conjTranspose V (Matrix.mem_unitaryGroup_iff.1 hV)
    have hUmem : U.map conj ∈ Matrix.unitaryGroup (Fin D) ℂ := Matrix.mem_unitaryGroup_iff.2 hU'
    have hVmem : V.map conj ∈ Matrix.unitaryGroup (Fin D) ℂ := Matrix.mem_unitaryGroup_iff.2 hV'
    have h := comm_of_MW _ (kron_unitary _ _ hU' hV') M (hMW _ hUmem _ hVmem)
    rw [kron_map_conj] at h
    have e1 : (U.map conj).map conj = U := by ext; simp
    have e2 : (V.map conj).map conj = V := by ext; simp
    rw [e1, e2] at h
    exact h
  set N := Matrix.reindex (eW D t) (eW D t) (Mm M) with hNdef
  have hN : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      N * Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) =
        Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) * N := by
    intro U hU V hV
    rw [← tp_kron, hNdef, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hcomm U hU V hV]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (commutant_UV N hN)
  refine ⟨c, fun X => ?_⟩
  rw [hM, sum_split_words]
  have hMm : ∀ y y' : Fin t → Fin D × Fin D, M (fun i => (y i, y' i)) =
      ∑ p, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
        permutationOp D t p.2 (eW D t y).2 (eW D t y').2) := by
    intro y y'
    have h2 := congrFun (congrFun hc (eW D t y)) (eW D t y')
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply] at h2
    rw [h2]
    simp only [hNdef, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rfl
  simp only [hMm, Finset.sum_mul]
  calc _ = ∑ y : Fin t → Fin D × Fin D, ∑ p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
        ∑ y' : Fin t → Fin D × Fin D, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
          permutationOp D t p.2 (eW D t y).2 (eW D t y').2) * ∏ i, ev X (y i, y' i) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t), ∑ y : Fin t → Fin D × Fin D,
        ∑ y' : Fin t → Fin D × Fin D, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
          permutationOp D t p.2 (eW D t y).2 (eW D t y').2) * ∏ i, ev X (y i, y' i) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        unfold jInv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have := perm_sum t p.1 p.2 y (fun y' => ∏ i, ev X (y i, y' i))
        beta_reduce at this
        simp only [Equiv.symm_symm]
        rw [show (∏ i, X (y i) ((y (p.1 i)).1, (y (p.2 i)).2)) =
          ∏ i, ev X (y i, ((y (p.1 i)).1, (y (p.2 i)).2)) from rfl]
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        simp only [eW, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
        ring

lemma luConj_smul (U V : Matrix (Fin D) (Fin D) ℂ) (c : ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    luConj U V (c • X) = c • luConj U V X := by
  unfold luConj; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem fft_all (L : ℕ) (G : MvPolynomial (ED D) ℂ) (hdeg : G.totalDegree ≤ L)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) G = MvPolynomial.eval (ev X) G) :
    ∃ c : (t : ℕ) → Equiv.Perm (Fin t) × Equiv.Perm (Fin t) → ℂ,
      ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
        MvPolynomial.eval (ev X) G = ∑ t ∈ Finset.range (L + 1), ∑ p, c t p * jInv p.1.symm p.2.symm X := by
  classical
  have hcomp : ∀ t, ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) (MvPolynomial.homogeneousComponent t G) =
          MvPolynomial.eval (ev X) (MvPolynomial.homogeneousComponent t G) := by
    intro t X U hU V hV
    apply hom_invariant L G hdeg
    intro c
    have e1 : c • ev (luConj U V X) = ev (luConj U V (c • X)) := by
      rw [luConj_smul]; funext e; rfl
    have e2 : c • ev X = ev (c • X) := by funext e; rfl
    rw [e1, e2, hinv _ U hU V hV]
  choose c hc using fun t => fft_hom t (MvPolynomial.homogeneousComponent t G)
    (MvPolynomial.homogeneousComponent_isHomogeneous t G) (hcomp t)
  refine ⟨c, fun X => ?_⟩
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
  rw [map_sum, Finset.sum_subset (Finset.range_subset_range.2 (by omega : G.totalDegree + 1 ≤ L + 1))]
  · exact Finset.sum_congr rfl (fun t _ => hc t X)
  · intro t _ ht
    rw [Finset.mem_range, not_lt] at ht
    rw [MvPolynomial.homogeneousComponent_eq_zero t G (by omega), map_zero]

end FFT

/-! ## padding -/

section Pad
open QMA2QuantumSep

variable {d D : ℕ}

def ιd (hdD : d * d ≤ D) (k : Fin d × Fin d) : Fin D :=
  ⟨k.1.val * d + k.2.val, by
    have h1 := k.1.isLt; have h2 := k.2.isLt
    calc k.1.val * d + k.2.val < k.1.val * d + d := by omega
      _ = (k.1.val + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ h1
      _ ≤ D := hdD⟩

lemma embedIdx_ιd (hdD : d * d ≤ D) (k : Fin d × Fin d) : embedIdx d D (ιd hdD k) = some k := by
  have h1 := k.1.isLt; have h2 := k.2.isLt
  have hlt : k.1.val * d + k.2.val < d * d := by
    calc k.1.val * d + k.2.val < k.1.val * d + d := by omega
      _ = (k.1.val + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ h1
  have hd : 0 < d := by omega
  unfold embedIdx ιd
  simp only [hlt, dif_pos]
  congr 1
  ext
  · simp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2, zero_add]
  · simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

lemma embedIdx_some (hdD : d * d ≤ D) (i : Fin D) (k : Fin d × Fin d) (h : embedIdx d D i = some k) :
    i = ιd hdD k := by
  unfold embedIdx at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  subst h
  ext
  simp only [ιd]
  exact (Nat.div_add_mod' (i : ℕ) d).symm

lemma embedIdx_none (hdD : d * d ≤ D) (i : Fin D) (h : i ∉ Set.range (ιd hdD)) :
    embedIdx d D i = none := by
  cases hk : embedIdx d D i with
  | none => rfl
  | some k => exact absurd ⟨k, (embedIdx_some hdD i k hk).symm⟩ h

lemma ιd_inj (hdD : d * d ≤ D) : Function.Injective (ιd hdD) := by
  intro k k' h
  have := congrArg (embedIdx d D) h
  rw [embedIdx_ιd, embedIdx_ιd] at this
  exact Option.some.inj this

lemma padOp_emb (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (a b a' b' : Fin d × Fin d) :
    padOp d D X (ιd hdD a, ιd hdD b) (ιd hdD a', ιd hdD b') = X (a, b) (a', b') := by
  unfold padOp
  rw [embedIdx_ιd, embedIdx_ιd, embedIdx_ιd, embedIdx_ιd]

lemma padOp_zero_row (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hx : ¬ (x.1 ∈ Set.range (ιd hdD) ∧ x.2 ∈ Set.range (ιd hdD))) :
    padOp d D X x y = 0 := by
  unfold padOp
  rw [not_and_or] at hx
  rcases hx with h | h
  · rw [embedIdx_none hdD _ h]
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> rfl

lemma padOp_zero_col (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hy : ¬ (y.1 ∈ Set.range (ιd hdD) ∧ y.2 ∈ Set.range (ιd hdD))) :
    padOp d D X x y = 0 := by
  unfold padOp
  rw [not_and_or] at hy
  rcases hy with h | h
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> rfl
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;> rfl

lemma jInv_pad (hdD : d * d ≤ D) {t : ℕ} (π σ : Equiv.Perm (Fin t))
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    jInv π σ (padOp d D X) = jInv π σ X := by
  classical
  unfold jInv
  symm
  apply Fintype.sum_of_injective (fun y' : Fin t → (Fin d × Fin d) × (Fin d × Fin d) =>
    fun i => (ιd hdD (y' i).1, ιd hdD (y' i).2))
  · intro y₁ y₂ h
    funext i
    have := congrFun h i
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (ιd_inj hdD this.1) (ιd_inj hdD this.2)
  · intro y hy
    have : ∃ i, ¬ ((y i).1 ∈ Set.range (ιd hdD) ∧ (y i).2 ∈ Set.range (ιd hdD)) := by
      by_contra hc
      push Not at hc
      apply hy
      choose f hf using fun i => (hc i).1
      choose g hg using fun i => (hc i).2
      exact ⟨fun i => (f i, g i), funext fun i => Prod.ext (hf i) (hg i)⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (padOp_zero_row hdD X _ _ hi)
  · intro y'
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [padOp_emb]

lemma jInv_prod {t : ℕ} (π σ : Equiv.Perm (Fin t)) (ψ ϕ : Fin D → ℂ) (hψ : IsUnitVec ψ)
    (hϕ : IsUnitVec ϕ) : jInv π σ (prodProj ψ ϕ) = 1 := by
  classical
  unfold jInv prodProj
  have e1 : ∀ y : Fin t → Fin D × Fin D,
      ∏ i, (ψ (y i).1 * star (ψ (y (π.symm i)).1) * (ϕ (y i).2 * star (ϕ (y (σ.symm i)).2))) =
        ∏ i, ((Complex.normSq (ψ (y i).1) : ℂ) * (Complex.normSq (ϕ (y i).2) : ℂ)) := by
    intro y
    have h1 : ∏ i, star (ψ (y (π.symm i)).1) = ∏ i, star (ψ (y i).1) :=
      Equiv.prod_comp π.symm (fun i => star (ψ (y i).1))
    have h2 : ∏ i, star (ϕ (y (σ.symm i)).2) = ∏ i, star (ϕ (y i).2) :=
      Equiv.prod_comp σ.symm (fun i => star (ϕ (y i).2))
    simp only [Finset.prod_mul_distrib, h1, h2]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [Complex.star_def] <;> ring
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun (i : Fin t) (z : Fin D × Fin D) =>
    (Complex.normSq (ψ z.1) : ℂ) * (Complex.normSq (ϕ z.2) : ℂ))]
  have : ∑ z : Fin D × Fin D, (Complex.normSq (ψ z.1) : ℂ) * (Complex.normSq (ϕ z.2) : ℂ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : (∑ a, (Complex.normSq (ψ a) : ℂ)) = 1 := by exact_mod_cast hψ
    have h2 : (∑ b, (Complex.normSq (ϕ b) : ℂ)) = 1 := by exact_mod_cast hϕ
    rw [h2, ← Finset.sum_mul, h1, one_mul]
  rw [this, Finset.prod_const_one]

lemma piPlus_one_apply (p p' : (Fin 1 × Fin 1) × (Fin 1 × Fin 1)) : piPlus 1 p p' = 1 := by
  unfold piPlus symProj
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have : ∀ π : Equiv.Perm (Fin 4), permOp 1 4 π (split4 p) (split4 p') = 1 := by
    intro π; unfold permOp; rw [if_pos (Subsingleton.elim _ _)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

lemma jInv_piPlus_one {t : ℕ} (π σ : Equiv.Perm (Fin t)) : jInv π σ (piPlus 1) = 1 := by
  unfold jInv
  simp only [piPlus_one_apply, Finset.prod_const_one, Finset.sum_const, Finset.card_univ]
  have : Fintype.card (Fin t → (Fin 1 × Fin 1) × (Fin 1 × Fin 1)) = 1 := by
    rw [Fintype.card_fun]; simp
  rw [this]; simp

lemma padOp_conjTranspose
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    (padOp d D X)ᴴ = padOp d D Xᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, padOp]
  cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;>
    cases embedIdx d D y.2 <;> simp [Matrix.conjTranspose_apply]

lemma padOp_real
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (hX : ∀ i j, (X i j).im = 0) (x y : Fin D × Fin D) : (padOp d D X x y).im = 0 := by
  simp only [padOp]
  cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;>
    cases embedIdx d D y.2 <;> simp [hX]

lemma padOp_mul (hdD : d * d ≤ D)
    (X Y : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    padOp d D X * padOp d D Y = padOp d D (X * Y) := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  by_cases hx : x.1 ∈ Set.range (ιd hdD) ∧ x.2 ∈ Set.range (ιd hdD)
  · by_cases hz : z.1 ∈ Set.range (ιd hdD) ∧ z.2 ∈ Set.range (ιd hdD)
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      obtain ⟨⟨a'', ha''⟩, ⟨b'', hb''⟩⟩ := hz
      have hx' : x = (ιd hdD a, ιd hdD b) := Prod.ext ha.symm hb.symm
      have hz' : z = (ιd hdD a'', ιd hdD b'') := Prod.ext ha''.symm hb''.symm
      rw [hx', hz', padOp_emb, Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective (fun k : (Fin d × Fin d) × (Fin d × Fin d) =>
        (ιd hdD k.1, ιd hdD k.2))
      · intro k k' h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (ιd_inj hdD h.1) (ιd_inj hdD h.2)
      · intro y hy
        have : ¬ (y.1 ∈ Set.range (ιd hdD) ∧ y.2 ∈ Set.range (ιd hdD)) := by
          rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
          exact hy ⟨(k1, k2), Prod.ext hk1 hk2⟩
        rw [padOp_zero_col hdD X _ _ this, zero_mul]
      · intro k
        rw [padOp_emb, padOp_emb]
    · rw [padOp_zero_col hdD _ _ _ hz]
      exact Finset.sum_eq_zero (fun y _ => by rw [padOp_zero_col hdD Y _ _ hz, mul_zero])
  · rw [padOp_zero_row hdD _ _ _ hx]
    exact Finset.sum_eq_zero (fun y _ => by rw [padOp_zero_row hdD X _ _ hx, zero_mul])

end Pad

/-! ## projector facts -/

section Proj
open QMA2QuantumSep

variable {d k : ℕ}

lemma permOp_mul (π ρ : Equiv.Perm (Fin k)) : permOp d k π * permOp d k ρ = permOp d k (π * ρ) := by
  classical
  ext x z
  simp only [Matrix.mul_apply, permOp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

lemma permOp_conjTranspose (π : Equiv.Perm (Fin k)) : (permOp d k π)ᴴ = permOp d k π⁻¹ := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have : (y ∘ π = x) ↔ (x ∘ ⇑(π⁻¹) = y) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : y ∘ π = x
  · rw [if_pos h, if_pos (this.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; simp

/-- a character-weighted symmetrizer -/
def symz (d k : ℕ) (s : Equiv.Perm (Fin k) → ℂ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  (1 / (Nat.factorial k : ℂ)) • ∑ π : Equiv.Perm (Fin k), s π • permOp d k π

lemma symz_idem (s : Equiv.Perm (Fin k) → ℂ) (hs : ∀ π ρ, s (π * ρ) = s π * s ρ) :
    symz d k s * symz d k s = symz d k s := by
  unfold symz
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, permOp_mul, smul_smul]
  have key : ∀ π : Equiv.Perm (Fin k), ∑ ρ, (s π * s ρ) • permOp d k (π * ρ) =
      ∑ τ, s τ • permOp d k τ := by
    intro π
    simp_rw [← hs]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => s τ • permOp d k τ)
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

lemma symz_herm (s : Equiv.Perm (Fin k) → ℂ) (hr : ∀ π, star (s π) = s π)
    (hi : ∀ π, s π⁻¹ = s π) : (symz d k s)ᴴ = symz d k s := by
  unfold symz
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul, permOp_conjTranspose, hr]
  congr 1
  · simp
  · rw [← (Equiv.inv (Equiv.Perm (Fin k))).sum_comp]
    · refine Finset.sum_congr rfl (fun π _ => ?_)
      simp [hi]
    · intro a _; exact Finset.mem_coe.2 (Finset.mem_univ a)

lemma symz_real (s : Equiv.Perm (Fin k) → ℂ) (hr : ∀ π, (s π).im = 0) (x y : Fin k → Fin d) :
    (symz d k s x y).im = 0 := by
  unfold symz
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.mul_im, Complex.im_sum,
    Complex.re_sum]
  have h1 : (1 / (Nat.factorial k : ℂ)).im = 0 := by
    rw [one_div, Complex.inv_im]; simp
  rw [h1, zero_mul, add_zero]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero (fun π _ => ?_)
  have hp : (permOp d k π x y).im = 0 := by unfold permOp; split_ifs <;> simp
  rw [hp, hr π]; ring

lemma antiProj_eq : antiProj d k = symz d k (fun π => ((Equiv.Perm.sign π : ℤ) : ℂ)) := rfl

lemma symProj_eq : symProj d k = symz d k (fun _ => 1) := by
  unfold symProj symz; simp

def e4 (d : ℕ) : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ (Fin 4 → Fin d) where
  toFun := split4
  invFun := fun x => ((x 0, x 1), (x 2, x 3))
  left_inv := fun p => by simp [split4]
  right_inv := fun x => by funext i; fin_cases i <;> rfl

lemma piMinus_eq : piMinus d = (antiProj d 4).submatrix (e4 d) (e4 d) := rfl
lemma piPlus_eq : piPlus d = (symProj d 4).submatrix (e4 d) (e4 d) := rfl

lemma sub_herm {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ κ ℂ) (e : ι ≃ κ) (h : Aᴴ = A) :
    (A.submatrix e e)ᴴ = A.submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, h]

lemma sub_idem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (e : ι ≃ κ) (h : A * A = A) :
    A.submatrix e e * A.submatrix e e = A.submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, h]

lemma piMinus_herm : (piMinus d)ᴴ = piMinus d := by
  rw [piMinus_eq]; apply sub_herm
  rw [antiProj_eq]; apply symz_herm
  · intro π; simp
  · intro π; simp
lemma piMinus_idem : piMinus d * piMinus d = piMinus d := by
  rw [piMinus_eq]; apply sub_idem
  rw [antiProj_eq]; apply symz_idem
  intro π ρ; simp
lemma piMinus_real (x y : (Fin d × Fin d) × (Fin d × Fin d)) : (piMinus d x y).im = 0 := by
  rw [piMinus_eq, Matrix.submatrix_apply, antiProj_eq]; apply symz_real
  intro π; simp
lemma piPlus_herm : (piPlus d)ᴴ = piPlus d := by
  rw [piPlus_eq]; apply sub_herm
  rw [symProj_eq]; apply symz_herm
  · intro π; simp
  · intro π; simp
lemma piPlus_idem : piPlus d * piPlus d = piPlus d := by
  rw [piPlus_eq]; apply sub_idem
  rw [symProj_eq]; apply symz_idem
  intro π ρ; simp
lemma piPlus_real (x y : (Fin d × Fin d) × (Fin d × Fin d)) : (piPlus d x y).im = 0 := by
  rw [piPlus_eq, Matrix.submatrix_apply, symProj_eq]; apply symz_real
  intro π; simp

end Proj

end L43

namespace T54

open Polynomial

/-! ## Chebyshev growth outside `[-1,1]` -/

lemma cheb_closed (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x =
      ((x + Real.sqrt (x ^ 2 - 1)) ^ n + (x - Real.sqrt (x ^ 2 - 1)) ^ n) / 2 := by
  set s := Real.sqrt (x ^ 2 - 1)
  have hs : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have key : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x = ((x + s) ^ n + (x - s) ^ n) / 2 ∧
      (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval x = ((x + s) ^ (n + 1) + (x - s) ^ (n + 1)) / 2 := by
    intro n
    induction n with
    | zero => simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h2 : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [h2, Polynomial.Chebyshev.T_add_two]
      have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat]
      rw [h1, ih.1, ih.2]
      have e : (x + s) * (x - s) = 1 := by nlinarith
      have : (x + s) ^ (k + 1 + 1) + (x - s) ^ (k + 1 + 1) =
          (2 * x) * ((x + s) ^ (k + 1) + (x - s) ^ (k + 1)) - (x + s) * (x - s) * ((x + s) ^ k + (x - s) ^ k) := by
        ring
      rw [this, e]; ring
  exact (key n).1

lemma cheb_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x ≤ (x + Real.sqrt (x ^ 2 - 1)) ^ n := by
  rw [cheb_closed x hx]
  set s := Real.sqrt (x ^ 2 - 1)
  have hs : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsx : s ≤ x := by nlinarith
  have h1 : 1 ≤ x + s := by linarith
  have h2 : 0 ≤ x - s := by linarith
  have h3 : x - s ≤ 1 := by
    have e : (x + s) * (x - s) = 1 := by nlinarith
    nlinarith
  have : (x - s) ^ n ≤ (x + s) ^ n := pow_le_pow_left₀ h2 (by linarith) n
  linarith

/-- growth of a polynomial bounded on `[-1,1]` -/
lemma growth (P : Polynomial ℝ) (n : ℕ) (hP : P.natDegree ≤ n) (M : ℝ) (hM : 0 < M)
    (hb : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |P.eval y| ≤ M) (x : ℝ) (hx : 1 ≤ x) :
    P.eval x ≤ M * (x + Real.sqrt (x ^ 2 - 1)) ^ n := by
  have hdeg : (C (1 / M) * P).degree ≤ n :=
    Polynomial.degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hP)
  have := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx hdeg
    (fun y hy => by
      rw [eval_mul, eval_C, abs_mul, abs_of_pos (by positivity)]
      rw [div_mul_eq_mul_div, one_mul, div_le_one hM]
      exact hb y hy.1 hy.2)
  simp only [Function.iterate_zero, id, eval_mul, eval_C] at this
  have h2 := cheb_le x hx n
  have : P.eval x / M ≤ (x + Real.sqrt (x ^ 2 - 1)) ^ n := by
    rw [div_eq_inv_mul, ← one_div]; linarith
  rw [div_le_iff₀ hM] at this
  linarith

lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

lemma two_sqrt_le (a : ℝ) (ha : 0 ≤ a) : 2 * Real.sqrt a ≤ 1 + a := by
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, sq_nonneg (Real.sqrt a - 1)]

lemma ineq (N d : ℝ) (hd : 1 ≤ d) (hdN : 2 * d ≤ N) (ρ : ℝ) (hρ : ρ = Real.sqrt (1 - 2 * d ^ 2 / N ^ 2)) :
    d * ((1 + 1 / N) / ρ - 1 + Real.sqrt (((1 + 1 / N) / ρ) ^ 2 - 1)) ≤ 2 + 8 * d ^ 2 / N := by
  have hN : 2 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  set t := 2 * d ^ 2 / N ^ 2 with ht
  have hdN' : d / N ≤ 1 / 2 := by rw [div_le_iff₀ hNp]; linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    have : t = 2 * (d / N) ^ 2 := by rw [ht]; ring
    rw [this]; nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ d) hNp.le]
  have hρ1 : ρ ≤ 1 := by rw [hρ, Real.sqrt_le_one]; linarith
  have hρt : 1 - t ≤ ρ := by
    rw [hρ]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hρ2 : 1 / 2 ≤ ρ := by linarith
  have hρp : 0 < ρ := by linarith
  set δ := (1 + 1 / N) / ρ - 1 with hδ
  have hδeq : δ = (1 + 1 / N - ρ) / ρ := by rw [hδ]; field_simp
  have h1N : 0 < 1 / N := by positivity
  have h1N2 : 1 / N ≤ 1 / 2 := by rw [div_le_div_iff₀ hNp (by norm_num)]; linarith
  have hδ0 : 0 ≤ δ := by rw [hδeq]; apply div_nonneg _ hρp.le; linarith
  have hδ1 : δ ≤ 2 * (1 / N + t) := by
    rw [hδeq, div_le_iff₀ hρp]; nlinarith
  have hδ2 : δ ≤ 2 := by linarith
  have hy : ((1 + 1 / N) / ρ) ^ 2 - 1 = δ * (δ + 2) := by rw [hδ]; ring
  have hsq : Real.sqrt (((1 + 1 / N) / ρ) ^ 2 - 1) ≤ 2 * Real.sqrt δ := by
    rw [hy]
    calc Real.sqrt (δ * (δ + 2)) ≤ Real.sqrt (4 * δ) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt δ := by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsδ : Real.sqrt δ ≤ Real.sqrt (2 / N) + 2 * d / N := by
    have e0 : 2 / N + 2 * t = 2 * (1 / N + t) := by ring
    calc Real.sqrt δ ≤ Real.sqrt (2 / N + 2 * t) := Real.sqrt_le_sqrt (by rw [e0]; exact hδ1)
      _ ≤ Real.sqrt (2 / N) + Real.sqrt (2 * t) := sqrt_add_le' _ _ (by positivity) (by positivity)
      _ = Real.sqrt (2 / N) + 2 * d / N := by
        congr 1
        rw [ht, show 2 * (2 * d ^ 2 / N ^ 2) = (2 * d / N) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
  have hA : d * δ ≤ 1 + 2 * d ^ 2 / N := by
    have : d * δ ≤ d * (2 * (1 / N + t)) := mul_le_mul_of_nonneg_left hδ1 (by linarith)
    have e : d * (2 * (1 / N + t)) = 2 * (d / N) + (4 * d ^ 2 / N) * (d / N) := by rw [ht]; field_simp; ring
    have h2 : (4 * d ^ 2 / N) * (d / N) ≤ (4 * d ^ 2 / N) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hdN' (by positivity)
    calc d * δ ≤ d * (2 * (1 / N + t)) := this
      _ = 2 * (d / N) + (4 * d ^ 2 / N) * (d / N) := e
      _ ≤ 2 * (1 / 2) + (4 * d ^ 2 / N) * (1 / 2) := by linarith
      _ = 1 + 2 * d ^ 2 / N := by ring
  have hB : d * (2 * Real.sqrt δ) ≤ 1 + 6 * d ^ 2 / N := by
    have : d * (2 * Real.sqrt δ) ≤ d * (2 * (Real.sqrt (2 / N) + 2 * d / N)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e1 : d * (2 * Real.sqrt (2 / N)) = 2 * Real.sqrt (2 * d ^ 2 / N) := by
      rw [show 2 * d ^ 2 / N = d ^ 2 * (2 / N) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith)]; ring
    have e2 := two_sqrt_le (2 * d ^ 2 / N) (by positivity)
    have e3 : d * (2 * (Real.sqrt (2 / N) + 2 * d / N)) = d * (2 * Real.sqrt (2 / N)) + 4 * d ^ 2 / N := by ring
    calc d * (2 * Real.sqrt δ) ≤ d * (2 * (Real.sqrt (2 / N) + 2 * d / N)) := this
      _ = 2 * Real.sqrt (2 * d ^ 2 / N) + 4 * d ^ 2 / N := by rw [e3, e1]
      _ ≤ (1 + 2 * d ^ 2 / N) + 4 * d ^ 2 / N := by linarith
      _ = 1 + 6 * d ^ 2 / N := by ring
  calc d * (δ + Real.sqrt (((1 + 1 / N) / ρ) ^ 2 - 1))
      ≤ d * (δ + 2 * Real.sqrt δ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = d * δ + d * (2 * Real.sqrt δ) := by ring
    _ ≤ (1 + 2 * d ^ 2 / N) + (1 + 6 * d ^ 2 / N) := add_le_add hA hB
    _ = 2 + 8 * d ^ 2 / N := by ring

theorem bcdz : ∃ K : ℝ, ∀ (N d : ℕ) (r : Polynomial ℝ) (ε : ℝ), 1 ≤ d → 2 * d ≤ N →
    r.natDegree ≤ d → 0 < ε → r.eval 0 = 1 →
    (∀ j : ℕ, 1 ≤ j → j ≤ N → |r.eval (j : ℝ)| ≤ ε) →
    Real.log (1 / ε) ≤ K + 8 * (d : ℝ) ^ 2 / N := by
  obtain ⟨C₀, hC₀⟩ := MomentSearch.theorem_24
  refine ⟨Real.log (2 * |C₀| + 1) + 2, ?_⟩
  intro N d r ε hd hdN hr hε h0 hgrid
  set M := 2 * |C₀| + 1 with hMdef
  have hM : 0 < M := by positivity
  have hN2 : 2 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdNR : 2 * (d : ℝ) ≤ N := by exact_mod_cast hdN
  set Q : Polynomial ℝ := (C (1 / ε) * r).comp (C ((N : ℝ) / 2) * X + C (((N : ℝ) + 1) / 2)) with hQ
  have hQeval : ∀ ζ : ℝ, Q.eval ζ = r.eval ((N : ℝ) / 2 * ζ + ((N : ℝ) + 1) / 2) / ε := by
    intro ζ; simp only [hQ, eval_comp, eval_mul, eval_C, eval_add, eval_X]; ring
  have hQdeg : Q.natDegree ≤ d := by
    refine (natDegree_comp_le).trans ?_
    have h1 : (C ((N : ℝ) / 2) * X + C (((N : ℝ) + 1) / 2)).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_C_mul_le _ _).trans (by simp)
    calc (C (1 / ε) * r).natDegree * (C ((N : ℝ) / 2) * X + C (((N : ℝ) + 1) / 2)).natDegree
        ≤ d * 1 := Nat.mul_le_mul ((natDegree_C_mul_le _ _).trans hr) h1
      _ = d := mul_one d
  have hQgrid : ∀ j : ℕ, 1 ≤ j → j ≤ N → |Q.eval (-1 + (2 * (j : ℝ) - 1) / (N : ℝ))| ≤ 1 := by
    intro j hj1 hjN
    rw [hQeval]
    have : (N : ℝ) / 2 * (-1 + (2 * (j : ℝ) - 1) / (N : ℝ)) + ((N : ℝ) + 1) / 2 = j := by
      field_simp; ring
    rw [this, abs_div, abs_of_pos hε, div_le_one hε]
    exact hgrid j hj1 hjN
  set ρ := Real.sqrt (1 - 2 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2) with hρ
  set r₀ := Real.sqrt (1 - (d : ℝ) ^ 2 / (N : ℝ) ^ 2) with hr₀
  have hdN' : (d : ℝ) / N ≤ 1 / 2 := by rw [div_le_iff₀ hNp]; linarith
  have hq : (d : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 1 / 4 := by
    have : (d : ℝ) ^ 2 / (N : ℝ) ^ 2 = ((d : ℝ) / N) ^ 2 := by ring
    rw [this]; nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ d) hNp.le]
  have hq0 : 0 < (d : ℝ) ^ 2 / (N : ℝ) ^ 2 := by positivity
  have e2 : 2 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2 = 2 * ((d : ℝ) ^ 2 / (N : ℝ) ^ 2) := by ring
  have hρr : ρ < r₀ := by
    rw [hρ, hr₀]; apply Real.sqrt_lt_sqrt (by linarith [e2]); linarith [e2]
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : 1 / 2 ≤ ρ := by
    rw [hρ]; apply Real.le_sqrt_of_sq_le; linarith [e2]
  have hbound : ∀ ζ : ℝ, |ζ| ≤ ρ → |Q.eval ζ| ≤ M := by
    intro ζ hζ
    have hlt1 : -r₀ < ζ := by have := neg_abs_le ζ; linarith
    have hlt2 : ζ < r₀ := by have := le_abs_self ζ; linarith
    have hR := hC₀ N d hd (by omega) Q hQdeg hQgrid r₀ rfl ζ hlt1 hlt2
    set arg := (N : ℝ) / (d : ℝ) * Real.sqrt (r₀ ^ 2 - ζ ^ 2) with harg
    have hr0sq : r₀ ^ 2 = 1 - (d : ℝ) ^ 2 / (N : ℝ) ^ 2 := Real.sq_sqrt (by linarith)
    have hζsq : ζ ^ 2 ≤ 1 - 2 * (d : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
      have h1 : ζ ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hζ 2
      rwa [hρ, Real.sq_sqrt (by linarith [e2])] at h1
    have harg1 : 1 ≤ arg := by
      have h1 : (d : ℝ) / N ≤ Real.sqrt (r₀ ^ 2 - ζ ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        rw [hr0sq]
        have : ((d : ℝ) / N) ^ 2 = (d : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
        rw [this]; linarith [e2]
      have hdpos : (0 : ℝ) < d := by linarith
      calc (1 : ℝ) = (N : ℝ) / d * (d / N) := by field_simp
        _ ≤ (N : ℝ) / d * Real.sqrt (r₀ ^ 2 - ζ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    have hat1 : Real.pi / 4 ≤ Real.arctan arg := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone harg1
    have hat2 : Real.arctan arg < Real.pi / 2 := Real.arctan_lt_pi_div_two arg
    have hatp : 0 < Real.arctan arg := by linarith [Real.pi_pos]
    have hL1 : Real.pi / Real.arctan arg ≤ 4 := by
      rw [div_le_iff₀ hatp]; linarith
    have hL2 : 1 ≤ Real.pi / Real.arctan arg := by
      rw [le_div_iff₀ hatp]; linarith [Real.pi_pos]
    have hlog1 : Real.logb 2 (Real.pi / Real.arctan arg) ≤ 2 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
      norm_num; exact hL1
    have hlog0 : 0 ≤ Real.logb 2 (Real.pi / Real.arctan arg) :=
      Real.logb_nonneg (by norm_num) hL2
    calc |Q.eval ζ| ≤ C₀ * Real.logb 2 (Real.pi / Real.arctan arg) := hR
      _ ≤ |C₀| * Real.logb 2 (Real.pi / Real.arctan arg) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
      _ ≤ |C₀| * 2 := mul_le_mul_of_nonneg_left hlog1 (abs_nonneg _)
      _ ≤ M := by rw [hMdef]; linarith
  -- growth to the point ζ₀ = -(1 + 1/N)
  set R : Polynomial ℝ := Q.comp (C (-ρ) * X) with hRdef
  have hRdeg : R.natDegree ≤ d := by
    refine (natDegree_comp_le).trans ?_
    have : (C (-ρ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    calc Q.natDegree * (C (-ρ) * X).natDegree ≤ d * 1 := Nat.mul_le_mul hQdeg this
      _ = d := mul_one d
  have hRb : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → |R.eval y| ≤ M := by
    intro y hy1 hy2
    simp only [hRdef, eval_comp, eval_mul, eval_C, eval_X]
    apply hbound
    rw [abs_mul, abs_neg, abs_of_nonneg hρ0]
    calc ρ * |y| ≤ ρ * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hy1, hy2⟩) hρ0
      _ = ρ := mul_one ρ
  set y₀ := (1 + 1 / (N : ℝ)) / ρ with hy₀
  have hρp : 0 < ρ := by linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ, Real.sqrt_le_one]; linarith [e2]
  have hy₀1 : 1 ≤ y₀ := by
    rw [hy₀, le_div_iff₀ hρp]; have : 0 < 1 / (N : ℝ) := by positivity
    linarith
  have hRy : R.eval y₀ = 1 / ε := by
    simp only [hRdef, eval_comp, eval_mul, eval_C, eval_X]
    rw [hQeval]
    have : (N : ℝ) / 2 * (-ρ * y₀) + ((N : ℝ) + 1) / 2 = 0 := by
      rw [hy₀]; field_simp; ring
    rw [this, h0]
  have hg := growth R d hRdeg M hM hRb y₀ hy₀1
  rw [hRy] at hg
  set lam := y₀ + Real.sqrt (y₀ ^ 2 - 1) with hlam
  have hlam1 : 1 ≤ lam := by have := Real.sqrt_nonneg (y₀ ^ 2 - 1); linarith
  have hlog : Real.log (1 / ε) ≤ Real.log M + d * Real.log lam := by
    have h1 : Real.log (1 / ε) ≤ Real.log (M * lam ^ d) :=
      Real.log_le_log (by positivity) hg
    rw [Real.log_mul hM.ne' (by positivity), Real.log_pow] at h1
    exact h1
  have hll : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hin := ineq (N : ℝ) (d : ℝ) hdR hdNR ρ hρ
  have : (d : ℝ) * Real.log lam ≤ 2 + 8 * (d : ℝ) ^ 2 / N := by
    calc (d : ℝ) * Real.log lam ≤ d * (lam - 1) := mul_le_mul_of_nonneg_left hll (by linarith)
      _ = d * ((1 + 1 / N) / ρ - 1 + Real.sqrt (((1 + 1 / N) / ρ) ^ 2 - 1)) := by
          rw [hlam, hy₀]; ring
      _ ≤ 2 + 8 * (d : ℝ) ^ 2 / N := hin
  linarith

end T54

section V
open scoped ComplexOrder
namespace T54V
open QMA2QuantumSep

variable {Wit : Type} [Fintype Wit] [DecidableEq Wit] {D q : ℕ}

lemma acc_psd (A : QVerifier Wit D q) : A.acc.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A.acc
  have e : A.accᴴ * A.acc = A.acc := by rw [A.acc_proj.1.eq, A.acc_proj.2]
  rwa [e] at h

lemma acceptOp_psd (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (A.acceptOp P).PosSemidef := by
  have h := (acc_psd A).conjTranspose_mul_mul_same (A.evol P)
  have := h.submatrix (fun a : Wit => (a, A.init))
  exact this

lemma trace_kron_single {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Matrix (Wit × κ) (Wit × κ) ℂ) (ρ : Matrix Wit Wit ℂ) (i : κ) :
    (B * Matrix.kroneckerMap (· * ·) ρ (Matrix.single i i (1 : ℂ))).trace =
      ∑ a, ∑ b, B (a, i) (b, i) * ρ b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun w' _ => ?_))
    simp [Ne.symm hw]
  · simp

lemma acceptProb_eq (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (ρ : Matrix Wit Wit ℂ) : A.acceptProb P ρ = ((A.acceptOp P) * ρ).trace.re := by
  have h : ((A.acceptOp P) * ρ).trace = ∑ a, ∑ b, A.acceptOp P a b * ρ b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h]
  unfold QVerifier.acceptProb
  rw [Matrix.trace_mul_cycle, trace_kron_single, ← Matrix.mul_assoc]
  rfl

lemma quad_nonneg (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (v : Wit → ℂ) : 0 ≤ (star v ⬝ᵥ (A.acceptOp P).mulVec v).re :=
  (Complex.nonneg_iff.1 ((acceptOp_psd A P).dotProduct_mulVec_nonneg v)).1

lemma unit_entry_le (v : Wit → ℂ) (hv : IsUnitVec v) (a : Wit) : ‖v a‖ ≤ 1 := by
  have h1 : Complex.normSq (v a) ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun i => Complex.normSq (v i))
      (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (v a)]

lemma quad_le_bound (M : Matrix Wit Wit ℂ) (v : Wit → ℂ) (hv : IsUnitVec v) :
    (star v ⬝ᵥ M.mulVec v).re ≤ ∑ a, ∑ b, ‖M a b‖ := by
  refine (Complex.re_le_norm _).trans ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => ?_))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
  have h1 := unit_entry_le v hv a
  have h2 := unit_entry_le v hv b
  have h3 := norm_nonneg (M a b)
  calc ‖v a‖ * (‖M a b‖ * ‖v b‖) ≤ 1 * (‖M a b‖ * 1) := by
        apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (by norm_num)
    _ = ‖M a b‖ := by ring

lemma bdd (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    BddAbove {r : ℝ | ∃ v : Wit → ℂ, IsUnitVec v ∧ r = (star v ⬝ᵥ (A.acceptOp P).mulVec v).re} := by
  refine ⟨∑ a, ∑ b, ‖A.acceptOp P a b‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact quad_le_bound _ v hv

lemma quad_le_max (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (v : Wit → ℂ) (hv : IsUnitVec v) : (star v ⬝ᵥ (A.acceptOp P).mulVec v).re ≤ A.maxAccept P :=
  le_csSup (bdd A P) ⟨v, hv, rfl⟩

lemma exists_unit [Nonempty Wit] : ∃ v : Wit → ℂ, IsUnitVec v := by
  obtain ⟨a⟩ := ‹Nonempty Wit›
  refine ⟨Pi.single a 1, ?_⟩
  unfold IsUnitVec
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma maxAccept_nonneg [Nonempty Wit] (A : QVerifier Wit D q)
    (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : 0 ≤ A.maxAccept P := by
  obtain ⟨v, hv⟩ := exists_unit (Wit := Wit)
  exact (quad_nonneg A P v).trans (quad_le_max A P v hv)

lemma acceptProb_pure (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (v : Wit → ℂ) : A.acceptProb P (Matrix.vecMulVec v (star v)) =
      (star v ⬝ᵥ (A.acceptOp P).mulVec v).re := by
  rw [acceptProb_eq]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma pure_density (v : Wit → ℂ) (hv : IsUnitVec v) :
    WildeQIT.IsDensityOperator (Matrix.vecMulVec v (star v)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  have : ∀ a, v a * star (v a) = (Complex.normSq (v a) : ℂ) := fun a => by
    rw [show star (v a) = conj (v a) from rfl, Complex.mul_conj]
  simp_rw [this]
  exact_mod_cast hv

lemma max_le_of_sound [Nonempty Wit] (A : QVerifier Wit D q)
    (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (s : ℝ)
    (hs : ∀ ρ : Matrix Wit Wit ℂ, WildeQIT.IsDensityOperator ρ → A.acceptProb P ρ ≤ s) :
    A.maxAccept P ≤ s := by
  obtain ⟨v₀, hv₀⟩ := exists_unit (Wit := Wit)
  unfold QVerifier.maxAccept
  refine csSup_le ⟨_, v₀, hv₀, rfl⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  rw [← acceptProb_pure]
  exact hs _ (pure_density v hv)

lemma density_le_max (A : QVerifier Wit D q) (P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (ρ : Matrix Wit Wit ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    A.acceptProb P ρ ≤ A.maxAccept P := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  set U := hH.eigenvectorUnitary with hU
  set lam := hH.eigenvalues
  set u : Wit → Wit → ℂ := fun i => ⇑(hH.eigenvectorBasis i)
  have hspec : ρ = (U : Matrix Wit Wit ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) * star (U : Matrix Wit Wit ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hUapp : ∀ a i, (U : Matrix Wit Wit ℂ) a i = u i a := fun a i => rfl
  have hunit : ∀ i, IsUnitVec (u i) := by
    intro i
    have h1 := (hH.eigenvectorBasis).norm_eq_one i
    have h2 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
    rw [h1, one_pow] at h2
    unfold IsUnitVec
    rw [h2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Complex.normSq_eq_norm_sq]
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hρ.1.eigenvalues_nonneg i
  have hlam1 : ∑ i, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have : ((∑ i, lam i : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast this
  have htr : (A.acceptOp P * ρ).trace = ∑ i, (lam i : ℂ) * (star (u i) ⬝ᵥ (A.acceptOp P).mulVec (u i)) := by
    rw [hspec, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.star_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul, Pi.star_apply, hUapp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  rw [acceptProb_eq, htr, Complex.re_sum]
  calc ∑ i, ((lam i : ℂ) * (star (u i) ⬝ᵥ (A.acceptOp P).mulVec (u i))).re
      = ∑ i, lam i * (star (u i) ⬝ᵥ (A.acceptOp P).mulVec (u i)).re := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.re_ofReal_mul]
    _ ≤ ∑ i, lam i * A.maxAccept P :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (quad_le_max A P _ (hunit i)) (hlam0 i))
    _ = A.maxAccept P := by rw [← Finset.sum_mul, hlam1, one_mul]

end T54V
end V

/-! ## Haar average of a polynomial -/

namespace T54H
open QMA2QuantumSep MeasureTheory QAdvFew.PoQOracle.Supplement

variable {D : ℕ}

abbrev UG (D : ℕ) := Matrix.unitaryGroup (Fin D) ℂ

instance instSC (D : ℕ) : SecondCountableTopology (UG D) := by
  haveI : SecondCountableTopology (Matrix (Fin D) (Fin D) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin D → Fin D → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

def μ2 (D : ℕ) : Measure (UG D × UG D) := (haarU (Fin D)).prod (haarU (Fin D))

instance (D : ℕ) : IsProbabilityMeasure (μ2 D) := by unfold μ2; infer_instance

lemma int_of_cont {f : UG D × UG D → ℂ} (hf : Continuous f) : Integrable f (μ2 D) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- conjugation matrix `(U ⊗ V)†` -/
def Wm (p : UG D × UG D) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.kroneckerMap (· * ·) (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ))

lemma hval (D : ℕ) : Continuous (fun x : UG D => (x : Matrix (Fin D) (Fin D) ℂ)) := continuous_subtype_val

lemma Wm_cont (a b : Fin D × Fin D) : Continuous (fun p : UG D × UG D => Wm p a b) := by
  unfold Wm
  simp only [Matrix.kroneckerMap_apply, Matrix.star_apply]
  have h1 : Continuous (fun p : UG D × UG D => (p.1 : Matrix (Fin D) (Fin D) ℂ) b.1 a.1) :=
    (continuous_apply a.1).comp ((continuous_apply b.1).comp ((hval D).comp continuous_fst))
  have h2 : Continuous (fun p : UG D × UG D => (p.2 : Matrix (Fin D) (Fin D) ℂ) b.2 a.2) :=
    (continuous_apply a.2).comp ((continuous_apply b.2).comp ((hval D).comp continuous_snd))
  exact (continuous_star.comp h1).mul (continuous_star.comp h2)

lemma MW_cont {t : ℕ} (M : (Fin t → L43.ED D) → ℂ) (Z : Fin t → L43.ED D) :
    Continuous (fun p : UG D × UG D => L43.MW (Wm p) M Z) := by
  unfold L43.MW
  refine continuous_finset_sum _ (fun Y _ => continuous_const.mul ?_)
  refine continuous_finset_prod _ (fun i _ => ?_)
  exact (Wm_cont _ _).mul (Complex.continuous_conj.comp (Wm_cont _ _))

lemma conjE_Wm (p : UG D × UG D) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    L43.conjE (Wm p) (L43.ev X) =
      L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X) :=
  L43.conjE_ev _ _ X

/-- the averaged polynomial -/
theorem haar_avg (L : ℕ) (F : MvPolynomial (L43.ED D) ℂ) (hdeg : F.totalDegree ≤ L) :
    ∃ G : MvPolynomial (L43.ED D) ℂ, G.totalDegree ≤ L ∧
      ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
        MvPolynomial.eval (L43.ev X) G = ∫ p, MvPolynomial.eval
          (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F ∂(μ2 D) := by
  classical
  choose M hMs hM using fun t => L43.tensor_rep t (MvPolynomial.homogeneousComponent t F)
    (MvPolynomial.homogeneousComponent_isHomogeneous t F)
  let A : (t : ℕ) → (Fin t → L43.ED D) → ℂ := fun t Z => ∫ p, L43.MW (Wm p) (M t) Z ∂(μ2 D)
  refine ⟨∑ t ∈ Finset.range (L + 1), ∑ Z : Fin t → L43.ED D,
    MvPolynomial.C (A t Z) * ∏ i, MvPolynomial.X (Z i), ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le (fun t ht => ?_))
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le (fun Z _ => ?_))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    simp only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rw [Finset.mem_range] at ht; omega
  · intro X
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have hint : ∀ t (Z : Fin t → L43.ED D), Integrable (fun p : UG D × UG D =>
        L43.MW (Wm p) (M t) Z * ∏ i, L43.ev X (Z i)) (μ2 D) :=
      fun t Z => int_of_cont ((MW_cont _ _).mul continuous_const)
    have step : ∀ t ∈ Finset.range (L + 1), ∑ Z : Fin t → L43.ED D, A t Z * ∏ i, L43.ev X (Z i) =
        ∫ p, MvPolynomial.eval (L43.conjE (Wm p) (L43.ev X)) (MvPolynomial.homogeneousComponent t F) ∂(μ2 D) := by
      intro t _
      simp only [A]
      have e1 : ∀ Z : Fin t → L43.ED D, (∫ p, L43.MW (Wm p) (M t) Z ∂(μ2 D)) * ∏ i, L43.ev X (Z i) =
          ∫ p, L43.MW (Wm p) (M t) Z * ∏ i, L43.ev X (Z i) ∂(μ2 D) :=
        fun Z => (integral_mul_const _ _).symm
      simp_rw [e1]
      rw [← integral_finset_sum _ (fun Z _ => hint t Z)]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      simp only
      rw [hM t, L43.eval_conjE]
    rw [Finset.sum_congr rfl step]
    rw [← integral_finset_sum _ (fun t _ => ?_)]
    · refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      simp only
      rw [← conjE_Wm, ← map_sum]
      congr 1
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F]
      symm
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega : F.totalDegree + 1 ≤ L + 1))
      intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      exact MvPolynomial.homogeneousComponent_eq_zero i F (by omega)
    · apply int_of_cont
      refine (MvPolynomial.continuous_eval _).comp (continuous_pi (fun e => ?_))
      unfold L43.conjE
      exact continuous_finset_sum _ (fun z _ =>
        ((Wm_cont _ _).mul continuous_const).mul (Complex.continuous_conj.comp (Wm_cont _ _)))

lemma luConj_luConj (A B C E : Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    luConj A B (luConj C E X) = luConj (A * C) (B * E) X := by
  unfold luConj
  rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

instance instHaarLeft (D : ℕ) : (haarU (Fin D)).IsMulLeftInvariant := by unfold haarU; infer_instance

instance (D : ℕ) : (μ2 D).IsMulLeftInvariant := by unfold μ2; infer_instance

lemma avg_inv (F : MvPolynomial (L43.ED D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (U₀ V₀ : UG D) :
    ∫ p, MvPolynomial.eval (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
      (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) (luConj U₀ V₀ X))) F ∂(μ2 D) =
    ∫ p, MvPolynomial.eval (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
      (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F ∂(μ2 D) := by
  have := MeasureTheory.integral_mul_left_eq_self (μ := μ2 D)
    (fun p : UG D × UG D => MvPolynomial.eval (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
      (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F) (star U₀, star V₀)
  rw [← this]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  have e1 : star (((star U₀, star V₀) * p).1 : Matrix (Fin D) (Fin D) ℂ) =
      star (p.1 : Matrix (Fin D) (Fin D) ℂ) * (U₀ : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Prod.fst_mul, Submonoid.coe_mul, star_mul]
    congr 1
    show star (star (U₀ : Matrix (Fin D) (Fin D) ℂ)) = _
    rw [star_star]
  have e2 : star (((star U₀, star V₀) * p).2 : Matrix (Fin D) (Fin D) ℂ) =
      star (p.2 : Matrix (Fin D) (Fin D) ℂ) * (V₀ : Matrix (Fin D) (Fin D) ℂ) := by
    rw [Prod.snd_mul, Submonoid.coe_mul, star_mul]
    congr 1
    show star (star (V₀ : Matrix (Fin D) (Fin D) ℂ)) = _
    rw [star_star]
  simp only
  rw [e1, e2, luConj_luConj]

lemma kron_unitary' (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    (Matrix.kroneckerMap (· * ·) U V)ᴴ * Matrix.kroneckerMap (· * ·) U V = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.1 hU,
    show Vᴴ * V = 1 from Matrix.mem_unitaryGroup_iff'.1 hV, Matrix.one_kronecker_one]

lemma luConj_herm (U V : Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hX : Xᴴ = X) : (luConj U V X)ᴴ = luConj U V X := by
  unfold luConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX,
    Matrix.mul_assoc]

lemma luConj_idem (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hX : X * X = X) : luConj U V X * luConj U V X = luConj U V X := by
  unfold luConj
  have h := kron_unitary' U V hU hV
  calc Matrix.kroneckerMap (· * ·) U V * X * (Matrix.kroneckerMap (· * ·) U V)ᴴ *
        (Matrix.kroneckerMap (· * ·) U V * X * (Matrix.kroneckerMap (· * ·) U V)ᴴ)
      = Matrix.kroneckerMap (· * ·) U V * X * ((Matrix.kroneckerMap (· * ·) U V)ᴴ *
          Matrix.kroneckerMap (· * ·) U V) * X * (Matrix.kroneckerMap (· * ·) U V)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, Matrix.mul_assoc _ X X, hX]

lemma prodProj_herm (ψ ϕ : Fin D → ℂ) : (prodProj ψ ϕ)ᴴ = prodProj ψ ϕ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold prodProj
  simp only [star_mul, star_star]
  ring

lemma prodProj_idem (ψ ϕ : Fin D → ℂ) (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) :
    prodProj ψ ϕ * prodProj ψ ϕ = prodProj ψ ϕ := by
  have h1 : ∑ a, star (ψ a) * ψ a = 1 := by
    have : ∀ a, star (ψ a) * ψ a = (Complex.normSq (ψ a) : ℂ) := fun a => by
      rw [mul_comm, show star (ψ a) = conj (ψ a) from rfl, Complex.mul_conj]
    simp_rw [this]; exact_mod_cast hψ
  have h2 : ∑ a, star (ϕ a) * ϕ a = 1 := by
    have : ∀ a, star (ϕ a) * ϕ a = (Complex.normSq (ϕ a) : ℂ) := fun a => by
      rw [mul_comm, show star (ϕ a) = conj (ϕ a) from rfl, Complex.mul_conj]
    simp_rw [this]; exact_mod_cast hϕ
  ext x y
  simp only [Matrix.mul_apply, prodProj, Fintype.sum_prod_type]
  have : ∀ a b, ψ x.1 * star (ψ a) * (ϕ x.2 * star (ϕ b)) * (ψ a * star (ψ y.1) * (ϕ b * star (ϕ y.2))) =
      (ψ x.1 * star (ψ y.1) * (ϕ x.2 * star (ϕ y.2))) * ((star (ψ a) * ψ a) * (star (ϕ b) * ϕ b)) :=
    fun a b => by ring
  simp_rw [this]
  set K := ψ x.1 * star (ψ y.1) * (ϕ x.2 * star (ϕ y.2))
  rw [show (∑ a, ∑ b, K * ((star (ψ a) * ψ a) * (star (ϕ b) * ϕ b))) =
      K * ((∑ a, star (ψ a) * ψ a) * (∑ b, star (ϕ b) * ϕ b)) from by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum], h1, h2, mul_one, mul_one]

end T54H

/-! ## Main argument -/

namespace T54M
open QMA2QuantumSep MeasureTheory QAdvFew.PoQOracle.Supplement

lemma NAES_spec (D j : ℕ) (hj : j ≤ NAES D) : dAES j * dAES j ≤ D := by
  have hP : (5 * NAES D - 1) ^ 2 ≤ D :=
    Nat.findGreatest_spec (P := fun j => (5 * j - 1) ^ 2 ≤ D) (Nat.zero_le D) (by simp)
  have : dAES j ≤ 5 * NAES D - 1 := by unfold dAES; omega
  calc dAES j * dAES j ≤ (5 * NAES D - 1) * (5 * NAES D - 1) := Nat.mul_le_mul this this
    _ = (5 * NAES D - 1) ^ 2 := by ring
    _ ≤ D := hP

lemma NAES_lower (D : ℕ) (hD : 400 ≤ D) : Real.sqrt D / 10 ≤ (NAES D : ℝ) := by
  set j₀ := Nat.sqrt D / 5
  have hj₀ : j₀ ≤ NAES D := by
    apply Nat.le_findGreatest (P := fun j => (5 * j - 1) ^ 2 ≤ D)
    · exact (Nat.div_le_self _ _).trans (Nat.sqrt_le_self D)
    · show (5 * j₀ - 1) ^ 2 ≤ D
      have h1 : 5 * j₀ ≤ Nat.sqrt D := Nat.mul_div_le (Nat.sqrt D) 5
      calc (5 * j₀ - 1) ^ 2 ≤ (Nat.sqrt D) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ D := Nat.sqrt_le' D
  have h2 : (Nat.sqrt D : ℝ) ≤ 5 * (j₀ : ℝ) + 4 := by
    have : Nat.sqrt D ≤ 5 * j₀ + 4 := by omega
    exact_mod_cast this
  have h3 := Real.real_sqrt_le_nat_sqrt_succ (a := D)
  have h4 : (20 : ℝ) ≤ Real.sqrt D := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have h5 : (j₀ : ℝ) ≤ NAES D := by exact_mod_cast hj₀
  linarith

/-- every value of the averaged trace polynomial on a family of projectors -/
lemma eval_avg_re {D m q : ℕ} (A : QMAQueryVerifier D m q) (ℓ : ℕ)
    (F G : MvPolynomial (L43.ED D) ℂ)
    (hG : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      MvPolynomial.eval (L43.ev X) G = ∫ p, MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F ∂(T54H.μ2 D))
    (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (MvPolynomial.eval (L43.ev X) G).re = ∫ p, (MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F).re ∂(T54H.μ2 D) := by
  rw [hG]
  have hc : Continuous (fun p : T54H.UG D × T54H.UG D => MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F) := by
    have : (fun p : T54H.UG D × T54H.UG D => MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F) =
        fun p => MvPolynomial.eval (L43.conjE (T54H.Wm p) (L43.ev X)) F := by
      funext p; rw [T54H.conjE_Wm]
    rw [this]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi (fun e => ?_))
    unfold L43.conjE
    exact continuous_finset_sum _ (fun z _ =>
      ((T54H.Wm_cont _ _).mul continuous_const).mul (Complex.continuous_conj.comp (T54H.Wm_cont _ _)))
  exact (integral_re (T54H.int_of_cont hc)).symm

lemma avg_cont {D : ℕ} (F : MvPolynomial (L43.ED D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Continuous (fun p : T54H.UG D × T54H.UG D => MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F) := by
  have : (fun p : T54H.UG D × T54H.UG D => MvPolynomial.eval
      (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F) =
      fun p => MvPolynomial.eval (L43.conjE (T54H.Wm p) (L43.ev X)) F := by
    funext p; rw [T54H.conjE_Wm]
  rw [this]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi (fun e => ?_))
  unfold L43.conjE
  exact continuous_finset_sum _ (fun z _ =>
    ((T54H.Wm_cont _ _).mul continuous_const).mul (Complex.continuous_conj.comp (T54H.Wm_cont _ _)))

lemma key_ineq (s c : ℝ) (hs : 0 ≤ s) (hc0 : 0 < c) (hsc1 : s / c < 1) (R L₀ m : ℕ)
    (hL₀ : (s / c) ^ L₀ < (1 / 2) ^ (R + 1)) :
    (2 : ℝ) ^ m * s ^ (2 * (L₀ + 1) * (m + 1)) ≤ (1 / 2) ^ (R * (m + 1)) * c ^ (2 * (L₀ + 1) * (m + 1)) := by
  set ℓ := 2 * (L₀ + 1) * (m + 1)
  have hsc0 : 0 ≤ s / c := div_nonneg hs hc0.le
  have hs_eq : s ^ ℓ = (s / c) ^ ℓ * c ^ ℓ := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc0.ne')]
  have h1 : (s / c) ^ ℓ ≤ (s / c) ^ (L₀ * (m + 1)) :=
    pow_le_pow_of_le_one hsc0 hsc1.le (by simp only [ℓ]; nlinarith)
  have h2 : (s / c) ^ (L₀ * (m + 1)) ≤ ((1 / 2 : ℝ) ^ (R + 1)) ^ (m + 1) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hsc0 _) hL₀.le _
  have h3 : (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ (R + 1)) ^ (m + 1) ≤ (1 / 2) ^ (R * (m + 1)) := by
    rw [← pow_mul, show (R + 1) * (m + 1) = R * (m + 1) + (m + 1) by ring, pow_add]
    have : (2 : ℝ) ^ m * (1 / 2) ^ (m + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    calc (2 : ℝ) ^ m * ((1 / 2) ^ (R * (m + 1)) * (1 / 2) ^ (m + 1))
        = (1 / 2) ^ (R * (m + 1)) * ((2 : ℝ) ^ m * (1 / 2) ^ (m + 1)) := by ring
      _ = (1 / 2) ^ (R * (m + 1)) * (1 / 2) := by rw [this]
      _ ≤ (1 / 2) ^ (R * (m + 1)) := by
        have : (0 : ℝ) ≤ (1 / 2) ^ (R * (m + 1)) := by positivity
        linarith
  rw [hs_eq]
  have hcl : 0 < c ^ ℓ := pow_pos hc0 _
  calc (2 : ℝ) ^ m * ((s / c) ^ ℓ * c ^ ℓ) = (2 ^ m * (s / c) ^ ℓ) * c ^ ℓ := by ring
    _ ≤ (1 / 2) ^ (R * (m + 1)) * c ^ ℓ := by
        apply mul_le_mul_of_nonneg_right _ hcl.le
        calc (2 : ℝ) ^ m * (s / c) ^ ℓ ≤ 2 ^ m * ((1 / 2 : ℝ) ^ (R + 1)) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ ≤ _ := h3

end T54M

open QMA2QuantumSep

theorem solution (c s : ℝ) (hs : 0 ≤ s) (hsc : s < c) (hc : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ m q : ℕ, ∀ ψ ϕ : Fin D → ℂ,
      IsUnitVec ψ → IsUnitVec ϕ → ∀ A : QMAQueryVerifier D m q, DecidesAES A ψ ϕ c s →
        C * Real.sqrt D ≤ (q : ℝ) ^ 2 * ((m : ℝ) + 1) := by
  classical
  obtain ⟨K₀, hK₀⟩ := T54.bcdz
  set K := max K₀ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKK : K₀ ≤ K := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ((K + 1) / Real.log 2)
  set R := R₀ + 1 with hRdef
  have hR : K + 1 ≤ (R : ℝ) * Real.log 2 := by
    have h1 := (div_le_iff₀ hlog2).1 hR₀
    have h2 : (R₀ : ℝ) ≤ R := by simp [hRdef]
    nlinarith
  have hsc1 : s / c < 1 := by rw [div_lt_one hc0]; exact hsc
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (1 / 2) ^ (R + 1) by positivity) hsc1
  refine ⟨1 / (20480 * ((L₀ : ℝ) + 1) ^ 2), by positivity, 400, ?_⟩
  intro D hD m q ψ ϕ hψ hϕ A hA
  set ℓ := 2 * (L₀ + 1) * (m + 1) with hℓdef
  have hℓ : 1 ≤ ℓ := by rw [hℓdef]; nlinarith
  obtain ⟨F, hFdeg, hF⟩ := QMA2QuantumSep.lemma_5_5 A ℓ hℓ
  have hF' : ∀ P : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, P.IsHermitian → P * P = P →
      MvPolynomial.eval (L43.ev P) F = ((A.acceptOp P) ^ ℓ).trace ∧
      ((A.acceptOp P) ^ ℓ).trace.im = 0 ∧
      A.maxAccept P ^ ℓ ≤ ((A.acceptOp P) ^ ℓ).trace.re ∧
      ((A.acceptOp P) ^ ℓ).trace.re ≤ 2 ^ m * A.maxAccept P ^ ℓ := fun P h1 h2 => hF P h1 h2
  obtain ⟨G, hGdeg, hG⟩ := T54H.haar_avg (2 * q * ℓ) F hFdeg
  have hinvG : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (fun e => luConj U V X e.1 e.2) G = MvPolynomial.eval (fun e => X e.1 e.2) G := by
    intro X U hU V hV
    show MvPolynomial.eval (L43.ev (luConj U V X)) G = MvPolynomial.eval (L43.ev X) G
    rw [hG, hG]
    exact T54H.avg_inv F X ⟨U, hU⟩ ⟨V, hV⟩
  have hproj : ∀ (p : T54H.UG D × T54H.UG D) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      Xᴴ = X → X * X = X →
      (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X).IsHermitian ∧
      luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X *
        luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X =
      luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X := by
    intro p X hH hI
    exact ⟨T54H.luConj_herm _ _ X hH,
      T54H.luConj_idem _ _ (Unitary.star_mem p.1.2) (Unitary.star_mem p.2.2) X hI⟩
  have hrealG : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, X.IsHermitian → X * X = X →
      (∀ i j, (X i j).im = 0) → (MvPolynomial.eval (fun e => X e.1 e.2) G).im = 0 := by
    intro X hH hI _
    show (MvPolynomial.eval (L43.ev X) G).im = 0
    have h := Complex.imCLM.integral_comp_comm (T54H.int_of_cont (T54M.avg_cont F X))
    simp only [Complex.imCLM_apply] at h
    rw [hG, ← h]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun p => ?_))
    obtain ⟨h1, h2⟩ := hproj p X hH hI
    show (MvPolynomial.eval _ F).im = 0
    rw [(hF' _ h1 h2).1]
    exact (hF' _ h1 h2).2.1
  obtain ⟨g, hgdeg, hgm, -, hgprod⟩ := QMA2QuantumSep.lemma_4_3 D (2 * q * ℓ) G hGdeg hinvG hrealG
  have hreint : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      MeasureTheory.Integrable (fun p : T54H.UG D × T54H.UG D => (MvPolynomial.eval
        (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) X)) F).re)
        (T54H.μ2 D) :=
    fun X => (Complex.continuous_re.comp (T54M.avg_cont F X)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- the YES value
  have hYre : c ^ ℓ ≤ g.eval (-1) := by
    have h := hgprod ψ ϕ hψ hϕ
    have hre : g.eval (-1) = (MvPolynomial.eval (L43.ev (prodProj ψ ϕ)) G).re := by
      rw [← Complex.ofReal_re (g.eval (-1)), h]; rfl
    rw [hre, T54M.eval_avg_re A ℓ F G hG]
    have hconst : (∫ _p : T54H.UG D × T54H.UG D, c ^ ℓ ∂(T54H.μ2 D)) = c ^ ℓ := by
      simp [MeasureTheory.integral_const]
    rw [← hconst]
    refine MeasureTheory.integral_mono (MeasureTheory.integrable_const _) (hreint _) (fun p => ?_)
    obtain ⟨h1, h2⟩ := hproj p (prodProj ψ ϕ) (T54H.prodProj_herm ψ ϕ) (T54H.prodProj_idem ψ ϕ hψ hϕ)
    have hyes : luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ))
        (prodProj ψ ϕ) ∈ yesAES ψ ϕ :=
      ⟨_, Unitary.star_mem p.1.2, _, Unitary.star_mem p.2.2, rfl⟩
    obtain ⟨ρ, hρ, hcρ⟩ := hA.1 _ hyes
    have hmax := hcρ.trans (T54V.density_le_max A _ ρ hρ)
    show c ^ ℓ ≤ (MvPolynomial.eval _ F).re
    rw [(hF' _ h1 h2).1]
    exact (pow_le_pow_left₀ hc0.le hmax ℓ).trans (hF' _ h1 h2).2.2.1
  -- the NO values
  have hNO : ∀ j : ℕ, 1 ≤ j → j ≤ NAES D →
      0 ≤ g.eval ((dAES j : ℕ) : ℝ) ∧ g.eval ((dAES j : ℕ) : ℝ) ≤ 2 ^ m * s ^ ℓ := by
    intro j hj1 hjN
    have hd4 : 4 ≤ dAES j := by unfold dAES; omega
    have hdD := T54M.NAES_spec D j hjN
    have h := hgm (dAES j) hd4 hdD
    have hre : g.eval ((dAES j : ℕ) : ℝ) =
        (MvPolynomial.eval (L43.ev (padOp (dAES j) D (piMinus (dAES j)))) G).re := by
      rw [← Complex.ofReal_re (g.eval _), h]; rfl
    rw [hre, T54M.eval_avg_re A ℓ F G hG]
    have hXH : (padOp (dAES j) D (piMinus (dAES j)))ᴴ = padOp (dAES j) D (piMinus (dAES j)) := by
      rw [L43.padOp_conjTranspose, L43.piMinus_herm]
    have hXI : padOp (dAES j) D (piMinus (dAES j)) * padOp (dAES j) D (piMinus (dAES j)) =
        padOp (dAES j) D (piMinus (dAES j)) := by
      rw [L43.padOp_mul hdD, L43.piMinus_idem]
    have hpt : ∀ p : T54H.UG D × T54H.UG D,
        0 ≤ (MvPolynomial.eval (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
          (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) (padOp (dAES j) D (piMinus (dAES j))))) F).re ∧
        (MvPolynomial.eval (L43.ev (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
          (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) (padOp (dAES j) D (piMinus (dAES j))))) F).re ≤
          2 ^ m * s ^ ℓ := by
      intro p
      obtain ⟨h1, h2⟩ := hproj p _ hXH hXI
      have hno : luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ)) (star (p.2 : Matrix (Fin D) (Fin D) ℂ))
          (padOp (dAES j) D (piMinus (dAES j))) ∈ noAES D :=
        ⟨j, hj1, hjN, _, Unitary.star_mem p.1.2, _, Unitary.star_mem p.2.2, rfl⟩
      have hmax := T54V.max_le_of_sound A _ s (fun ρ hρ => hA.2 _ hno ρ hρ)
      have hmax0 := T54V.maxAccept_nonneg A (luConj (star (p.1 : Matrix (Fin D) (Fin D) ℂ))
          (star (p.2 : Matrix (Fin D) (Fin D) ℂ)) (padOp (dAES j) D (piMinus (dAES j))))
      rw [(hF' _ h1 h2).1]
      refine ⟨(pow_nonneg hmax0 ℓ).trans (hF' _ h1 h2).2.2.1, (hF' _ h1 h2).2.2.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax0 hmax ℓ) (by positivity)
    refine ⟨MeasureTheory.integral_nonneg (fun p => (hpt p).1), ?_⟩
    have hconst : (∫ _p : T54H.UG D × T54H.UG D, (2 : ℝ) ^ m * s ^ ℓ ∂(T54H.μ2 D)) = 2 ^ m * s ^ ℓ := by
      simp [MeasureTheory.integral_const]
    rw [← hconst]
    exact MeasureTheory.integral_mono (hreint _) (MeasureTheory.integrable_const _) (fun p => (hpt p).2)
  -- the normalized polynomial
  set y := g.eval (-1) with hydef
  have hy : 0 < y := lt_of_lt_of_le (pow_pos hc0 ℓ) hYre
  set r : Polynomial ℝ := Polynomial.C (1 / y) * g.comp (Polynomial.C 5 * Polynomial.X - Polynomial.C 1) with hrdef
  have hreval : ∀ x : ℝ, r.eval x = g.eval (5 * x - 1) / y := by
    intro x; simp only [hrdef, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X]; ring
  have hrdeg : r.natDegree ≤ 8 * q * ℓ := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C (5 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc g.natDegree * (Polynomial.C (5 : ℝ) * Polynomial.X - Polynomial.C 1).natDegree
        ≤ (4 * (2 * q * ℓ)) * 1 := Nat.mul_le_mul hgdeg h1
      _ = 8 * q * ℓ := by ring
  have hr0 : r.eval 0 = 1 := by
    rw [hreval]; norm_num; rw [← hydef]; exact div_self hy.ne'
  set ε₁ : ℝ := (1 / 2) ^ (R * (m + 1)) with hε₁def
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁h : ε₁ ≤ 1 / 2 := by
    rw [hε₁def]
    have : 1 ≤ R * (m + 1) := by rw [hRdef]; nlinarith
    calc (1 / 2 : ℝ) ^ (R * (m + 1)) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hkey := T54M.key_ineq s c hs hc0 hsc1 R L₀ m hL₀
  have hgrid : ∀ j : ℕ, 1 ≤ j → j ≤ NAES D → |r.eval (j : ℝ)| ≤ ε₁ := by
    intro j hj1 hjN
    rw [hreval]
    have hcast : 5 * (j : ℝ) - 1 = ((dAES j : ℕ) : ℝ) := by
      unfold dAES; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    obtain ⟨h0, h1⟩ := hNO j hj1 hjN
    rw [abs_of_nonneg (div_nonneg h0 hy.le), div_le_iff₀ hy]
    calc g.eval ((dAES j : ℕ) : ℝ) ≤ 2 ^ m * s ^ ℓ := h1
      _ ≤ ε₁ * c ^ ℓ := hkey
      _ ≤ ε₁ * y := mul_le_mul_of_nonneg_left hYre hε₁0.le
  -- size of the grid
  set N := NAES D with hNdef
  have hNl := T54M.NAES_lower D hD
  have hsq20 : (20 : ℝ) ≤ Real.sqrt D := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hN2 : (2 : ℝ) ≤ N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  -- q ≥ 1
  have hq : 1 ≤ q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    have hdeg0 : r.natDegree ≤ 0 := by rw [hq0'] at hrdeg; simpa using hrdeg
    have hrc := Polynomial.eq_C_of_natDegree_le_zero hdeg0
    have h1 := hgrid 1 le_rfl hN1
    have h2 : r.eval ((1 : ℕ) : ℝ) = r.eval 0 := by rw [hrc]; simp
    rw [h2, hr0] at h1
    norm_num at h1; linarith
  have hL1 : (1 : ℝ) ≤ (L₀ : ℝ) + 1 := by have : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _; linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hmR : (1 : ℝ) ≤ (m : ℝ) + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith
  have hℓR : (ℓ : ℝ) = 2 * ((L₀ : ℝ) + 1) * ((m : ℝ) + 1) := by rw [hℓdef]; push_cast; ring
  -- main bound: √D ≤ 20480 L₁² q² (m+1)
  suffices hmain : Real.sqrt D ≤ 20480 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  set d := 8 * q * ℓ with hddef
  have hdR : (d : ℝ) = 16 * (q : ℝ) * ((L₀ : ℝ) + 1) * ((m : ℝ) + 1) := by
    rw [hddef]; push_cast; rw [hℓR]; ring
  rcases le_or_gt (2 * d) N with h2d | h2d
  · have hd1 : 1 ≤ d := by rw [hddef]; nlinarith
    have hb := hK₀ N d r ε₁ hd1 h2d hrdeg hε₁0 hr0 hgrid
    have hlogε : Real.log (1 / ε₁) = (R * (m + 1) : ℕ) * Real.log 2 := by
      rw [hε₁def, one_div, ← inv_pow, inv_div, div_one, Real.log_pow]
    rw [hlogε] at hb
    have hNpos : (0 : ℝ) < N := by linarith
    have h3 : ((m : ℝ) + 1) ≤ 8 * (d : ℝ) ^ 2 / N := by
      have e1 : ((R * (m + 1) : ℕ) : ℝ) * Real.log 2 = ((m : ℝ) + 1) * ((R : ℝ) * Real.log 2) := by
        push_cast; ring
      rw [e1] at hb
      have e2 : ((m : ℝ) + 1) * (K + 1) ≤ ((m : ℝ) + 1) * ((R : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hR (by linarith)
      have e3 : K ≤ ((m : ℝ) + 1) * K := le_mul_of_one_le_left hK0 hmR
      have e4 : ((m : ℝ) + 1) * (K + 1) = ((m : ℝ) + 1) * K + ((m : ℝ) + 1) := by ring
      linarith
    rw [le_div_iff₀ hNpos] at h3
    rw [hdR] at h3
    have h4 : (N : ℝ) ≤ 2048 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
      have e : 8 * (16 * (q : ℝ) * ((L₀ : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 =
          ((m : ℝ) + 1) * (2048 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1))) := by ring
      rw [e] at h3
      exact le_of_mul_le_mul_left h3 (by linarith)
    linarith
  · have h2dR : (N : ℝ) < 2 * (d : ℝ) := by exact_mod_cast h2d
    rw [hdR] at h2dR
    have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_self_pow₀ hqR (by norm_num)
    have hL2 : (L₀ : ℝ) + 1 ≤ ((L₀ : ℝ) + 1) ^ 2 := le_self_pow₀ hL1 (by norm_num)
    have hqL : (q : ℝ) * ((L₀ : ℝ) + 1) ≤ (q : ℝ) ^ 2 * ((L₀ : ℝ) + 1) ^ 2 :=
      mul_le_mul hq2 hL2 (by linarith) (by positivity)
    have h5 : 2 * (16 * (q : ℝ) * ((L₀ : ℝ) + 1) * ((m : ℝ) + 1)) ≤
        32 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
      calc 2 * (16 * (q : ℝ) * ((L₀ : ℝ) + 1) * ((m : ℝ) + 1))
          = 32 * ((m : ℝ) + 1) * ((q : ℝ) * ((L₀ : ℝ) + 1)) := by ring
        _ ≤ 32 * ((m : ℝ) + 1) * ((q : ℝ) ^ 2 * ((L₀ : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hqL (by positivity)
        _ = 32 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) := by ring
    have hX : 0 ≤ ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) := by positivity
    have e6 : 20480 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) =
        640 * (32 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1))) := by ring
    rw [e6]
    have h7 : 0 ≤ 32 * ((L₀ : ℝ) + 1) ^ 2 * ((q : ℝ) ^ 2 * ((m : ℝ) + 1)) := by positivity
    linarith
