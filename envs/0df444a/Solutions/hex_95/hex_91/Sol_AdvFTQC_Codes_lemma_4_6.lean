-- Prove2me | solution 1 for AdvFTQC.Codes.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:55:36.501186+00:00
-- url     : https://prove2.me/submissions/95c1de90-c4fc-4758-8f08-46184e747657

import Mathlib
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

open AdvFTQC.Codes

namespace P2M_95912349

open MvPolynomial

section basic

variable {F : Type*} [Field F]

lemma hadamardMul_apply {P : Type*} (β : P → F) (y : P → F) (p : P) :
    hadamardMul β y p = β p * y p := rfl

lemma evalAt_apply {ι P : Type*} (pt : P → ι → F) (f : MvPolynomial ι F) (p : P) :
    evalAt F pt f p = MvPolynomial.eval (pt p) f := rfl

lemma evalOn1_apply (E : Finset F) (f : Polynomial F) (x : E) :
    evalOn1 F E f x = f.eval (x : F) := rfl

lemma tensorVec_apply {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (c : ∀ i, Nᵢ i → F)
    (x : ∀ i, Nᵢ i) : tensorVec c x = ∏ i, c i (x i) := rfl

lemma polySpace1_Ico_eq (ℓ : ℕ) :
    polySpace1 F (Set.Ico (0 : ℝ) ℓ) = Polynomial.degreeLT F ℓ := by
  classical
  rw [Polynomial.degreeLT_eq_span_X_pow, polySpace1, Finset.coe_image]
  congr 2
  ext e
  simp [Set.mem_Ico]

lemma box_eq {ι : Type*} (ℓ : ι → ℕ) :
    polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (ℓ i)) =
      restrictSupport F {e : ι →₀ ℕ | ∀ i, e i < ℓ i} := by
  unfold polySpace
  congr 1
  ext e
  simp [Set.mem_pi, Set.mem_Ico]

lemma eval_monomial_one {ι : Type*} [Fintype ι] (k : ι →₀ ℕ) (x : ι → F) :
    eval x (monomial k (1 : F)) = ∏ i, x i ^ k i := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype]
  intro i
  simp

/-- Dot product with a fixed vector, as a linear map. -/
def dotL {N : Type*} [Fintype N] (w : N → F) : (N → F) →ₗ[F] F where
  toFun v := v ⬝ᵥ w
  map_add' a b := add_dotProduct a b w
  map_smul' r a := by simp [smul_dotProduct]

lemma dotL_apply {N : Type*} [Fintype N] (w v : N → F) : dotL w v = v ⬝ᵥ w := rfl

/-- The per-factor functional `g ↦ ∑_e c(e) β(e) g(e)`. -/
noncomputable def phi (s : Finset F) (β : s → F) (c : s → F) : Polynomial F →ₗ[F] F :=
  dotL c ∘ₗ hadamardMul β ∘ₗ evalOn1 F s

lemma phi_apply (s : Finset F) (β : s → F) (c : s → F) (g : Polynomial F) :
    phi s β c g = ∑ e : s, c e * (β e * g.eval (e : F)) := by
  simp only [phi, LinearMap.comp_apply, dotL_apply, dotProduct, hadamardMul_apply,
    evalOn1_apply]
  exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)

/-- Lagrange: a polynomial of degree `< |s|` is determined by its values on `s`. -/
lemma eval_eq_sum_basis [DecidableEq F] (s : Finset F) (g : Polynomial F)
    (hg : g.degree < s.card) (t : F) :
    g.eval t = ∑ e : s, (Lagrange.basis s id (e : F)).eval t * g.eval (e : F) := by
  conv_lhs => rw [Lagrange.eq_interpolate (v := id) (s := s) (Set.injOn_id _) hg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [mul_comm]

/-- With weights `c(e) = L_e(t)/β(e)`, the functional `phi` is evaluation at `t`
on polynomials of degree `< |s|`. -/
lemma phi_lagrange [DecidableEq F] (s : Finset F) (β : s → F) (hβ : ∀ e, β e ≠ 0) (t : F)
    (g : Polynomial F) (hg : g.degree < s.card) :
    phi s β (fun e => (Lagrange.basis s id (e : F)).eval t / β e) g = g.eval t := by
  rw [phi_apply, eval_eq_sum_basis s g hg t]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have := hβ e
  field_simp

/-- A functional vanishing on the polynomials of degree `< ℓ` that vanish on `A` (`|A| ≤ ℓ`)
is, on polynomials of degree `< ℓ`, a combination of evaluations at the points of `A`. -/
lemma phi_eq_sum_A [DecidableEq F] (A : Finset F) (ℓ : ℕ) (hA : A.card ≤ ℓ)
    (φ : Polynomial F →ₗ[F] F)
    (hφ : ∀ g : Polynomial F, g.degree < ℓ → (∀ a ∈ A, g.eval a = 0) → φ g = 0)
    (g : Polynomial F) (hg : g.degree < ℓ) :
    φ g = ∑ a ∈ A, φ (Lagrange.basis A id a) * g.eval a := by
  set r := Lagrange.interpolate A id (fun a => g.eval a) with hr
  have hr_deg : r.degree < A.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have h1 : φ (g - r) = 0 := by
    apply hφ
    · calc (g - r).degree ≤ max g.degree r.degree := Polynomial.degree_sub_le _ _
        _ < ℓ := max_lt hg (lt_of_lt_of_le hr_deg (by exact_mod_cast hA))
    · intro a ha
      rw [Polynomial.eval_sub, hr]
      have := Lagrange.eval_interpolate_at_node (fun a => g.eval a) (Set.injOn_id (A : Set F)) ha
      simp only [id] at this
      rw [this, sub_self]
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, hr, Lagrange.interpolate_apply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

lemma eq_on_box {u : ℕ} (ℓ : Fin u → ℕ) (Φ Ψ : MvPolynomial (Fin u) F →ₗ[F] F)
    (h : ∀ k : Fin u →₀ ℕ, (∀ i, k i < ℓ i) → Φ (monomial k 1) = Ψ (monomial k 1))
    (f : MvPolynomial (Fin u) F)
    (hf : f ∈ restrictSupport F {e : Fin u →₀ ℕ | ∀ i, e i < ℓ i}) :
    Φ f = Ψ f := by
  rw [restrictSupport_eq_span] at hf
  refine LinearMap.eqOn_span' ?_ hf
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

lemma eval_monomial_equiv {u : ℕ} (k : Fin u → ℕ) (a : F) (x : Fin u → F) :
    eval x (monomial (Finsupp.equivFunOnFinite.symm k) a) = a * ∏ i, x i ^ k i := by
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i
    simp

end basic

section code

variable {F : Type*} [Field F] [Fintype F] {u : ℕ} (D : PolyEvalData F (Fin u))

lemma tensorWeight_apply (x : ∀ i, D.E i) : D.tensorWeight x = ∏ i, D.β i (x i) := rfl

lemma point_apply (x : ∀ i, D.E i) (i : Fin u) : D.point x i = (x i : F) := rfl

/-- The functional `f ↦ (β ∗ ev(f)) · (⊗ cᵢ)`. -/
noncomputable def bigPhi (c : ∀ i, D.E i → F) : MvPolynomial (Fin u) F →ₗ[F] F :=
  dotL (tensorVec c) ∘ₗ hadamardMul D.tensorWeight ∘ₗ evalAt F D.point

lemma bigPhi_apply (c : ∀ i, D.E i → F) (f : MvPolynomial (Fin u) F) :
    bigPhi D c f = (hadamardMul D.tensorWeight (evalAt F D.point f)) ⬝ᵥ tensorVec c := rfl

lemma bigPhi_monomial (c : ∀ i, D.E i → F) (k : Fin u →₀ ℕ) :
    bigPhi D c (monomial k 1) = ∏ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) := by
  rw [bigPhi_apply]
  simp only [phi_apply, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Fintype.prod_sum]
  simp only [dotProduct, hadamardMul_apply, evalAt_apply, eval_monomial_one, tensorVec_apply,
    tensorWeight_apply, point_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  ring

lemma natDegree_lt_of_mem {ℓ : ℕ} (hℓ : 0 < ℓ) {g : Polynomial F}
    (hg : g ∈ polySpace1 F (Set.Ico (0 : ℝ) ℓ)) : g.natDegree < ℓ := by
  rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT] at hg
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hℓ
  · exact (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg

lemma CZ_eq (hD : D.WellDefined) :
    D.code.CZ = weightCode D.tensorWeight
      ((polySpace F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i))).map (evalAt F D.point)) := by
  classical
  apply le_antisymm
  · show tensorCode (fun i => D.factorZ i) ≤ _
    unfold tensorCode
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    have hc' : ∀ i, ∃ g : Polynomial F, g.natDegree < D.ℓ i ∧
        c i = hadamardMul (D.β i) (evalOn1 F (D.E i) g) := by
      intro i
      have h1 := hc i
      unfold PolyEvalData.factorZ weightCode at h1
      obtain ⟨y, hy, hyc⟩ := Submodule.mem_map.mp h1
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨g, natDegree_lt_of_mem (hD i).1 hg, hyc.symm⟩
    choose g hg hcg using hc'
    let G : MvPolynomial (Fin u) F := ∑ k ∈ Fintype.piFinset (fun i => Finset.range (D.ℓ i)),
      monomial (Finsupp.equivFunOnFinite.symm k) (∏ i, (g i).coeff (k i))
    refine ⟨evalAt F D.point G, Submodule.mem_map_of_mem ?_, ?_⟩
    · rw [box_eq]
      refine Submodule.sum_mem _ (fun k hk => ?_)
      rw [mem_restrictSupport_iff]
      intro e he
      have he' := support_monomial_subset he
      rw [Finset.mem_singleton] at he'
      subst he'
      rw [Fintype.mem_piFinset] at hk
      intro i
      simpa using hk i
    · funext x
      rw [hadamardMul_apply, tensorWeight_apply, tensorVec_apply, evalAt_apply]
      simp only [hcg, hadamardMul_apply, evalOn1_apply]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [G, map_sum, eval_monomial_equiv, point_apply]
      simp only [fun i => Polynomial.eval_eq_sum_range' (hg i)]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.prod_mul_distrib]
  · unfold weightCode
    rw [box_eq, restrictSupport_eq_span, Submodule.map_span, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun i => hadamardMul (D.β i) (evalOn1 F (D.E i) (Polynomial.X ^ (k i))),
      fun i => ?_, ?_⟩
    · unfold PolyEvalData.factor PolyEvalData.factorZ weightCode
      refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
      rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact_mod_cast hk i
    · funext x
      simp only [hadamardMul_apply, evalAt_apply, eval_monomial_one, tensorVec_apply,
        tensorWeight_apply, point_apply, evalOn1_apply, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.prod_mul_distrib]

lemma aeval_monomial_one' (k : Fin u →₀ ℕ) (a : Fin u → F) :
    MvPolynomial.aeval a (monomial k (1 : F)) = ∏ i, a i ^ k i := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype]
  intro i
  simp

omit [Fintype F] in
lemma mem_dual_span {N : Type*} [Fintype N] (S : Set (N → F)) (y : N → F) :
    y ∈ dual (Submodule.span F S) ↔ ∀ w ∈ S, y ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw
    exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact h w hw
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul r a _ ha => rw [dotProduct_smul, ha, smul_zero]

lemma CZ_inf_dual_CX (hD : D.WellDefined) :
    D.code.CZ ⊓ dual D.code.CX = weightCode D.tensorWeight
      ((polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA).map
        (evalAt F D.point)) := by
  classical
  have hCZ := CZ_eq D hD
  have hCX : D.code.CX = Submodule.span F {v | ∃ c : ∀ i, D.E i → F,
      (∀ i, c i ∈ dual (D.factorXDual i)) ∧ v = tensorVec c} := rfl
  apply le_antisymm
  · rintro y ⟨hyZ, hyX⟩
    rw [hCZ] at hyZ
    unfold weightCode at hyZ
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hyZ
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    unfold weightCode
    refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
    unfold polySpaceVanishing
    refine Submodule.mem_inf.mpr ⟨hf, ?_⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
    intro a ha
    rw [PolyEvalData.setA, Set.mem_univ_pi] at ha
    let c : ∀ i, D.E i → F := fun i e =>
      (Lagrange.basis (D.E i) id (e : F)).eval (a i) / D.β i e
    have hcX : tensorVec c ∈ D.code.CX := by
      rw [hCX]
      apply Submodule.subset_span
      refine ⟨c, fun i => ?_, rfl⟩
      intro b hb
      unfold PolyEvalData.factorXDual weightCode at hb
      obtain ⟨z', hz', rfl⟩ := Submodule.mem_map.mp hb
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hz'
      unfold polySpace1Vanishing at hg
      obtain ⟨hg1, hg2⟩ := Submodule.mem_inf.mp hg
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Polynomial.leval_apply] at hg2
      rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT] at hg1
      have hgE : g.degree < (D.E i).card :=
        lt_of_lt_of_le hg1 (by exact_mod_cast (hD i).2.2.2.1)
      have h3 := phi_lagrange (D.E i) (D.β i) (hD i).2.2.2.2 (a i) g hgE
      rw [dotProduct_comm]
      have h2 : hadamardMul (D.β i) (evalOn1 F (D.E i) g) ⬝ᵥ c i =
          phi (D.E i) (D.β i) (c i) g := rfl
      rw [h2]
      exact h3.trans (hg2 (a i) (ha i))
    have h0 : bigPhi D c f = 0 := hyX _ hcX
    have heq : bigPhi D c f = (MvPolynomial.aeval a).toLinearMap f := by
      rw [box_eq] at hf
      refine eq_on_box D.ℓ (bigPhi D c) (MvPolynomial.aeval a).toLinearMap ?_ f hf
      intro k hk
      rw [bigPhi_monomial]
      have h4 : ∀ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) = (a i) ^ (k i) := by
        intro i
        rw [phi_lagrange (D.E i) (D.β i) (hD i).2.2.2.2 (a i) _ ?_]
        · simp
        · rw [Polynomial.degree_X_pow]
          exact_mod_cast lt_of_lt_of_le (hk i) (hD i).2.2.2.1
      simp only [h4, AlgHom.toLinearMap_apply, aeval_monomial_one']
    rw [AlgHom.toLinearMap_apply] at heq
    rw [← heq]
    exact h0
  · intro y hy
    unfold weightCode at hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz
    unfold polySpaceVanishing at hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.mp hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hf2
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [hCZ]
      exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hf1)
    · rw [hCX, mem_dual_span]
      rintro _ ⟨c, hc, rfl⟩
      show bigPhi D c f = 0
      let lam : ∀ i, F → F := fun i t =>
        phi (D.E i) (D.β i) (c i) (Lagrange.basis (D.A i) id t)
      let Ψ : MvPolynomial (Fin u) F →ₗ[F] F :=
        ∑ a ∈ Fintype.piFinset (fun i => D.A i),
          (∏ i, lam i (a i)) • (MvPolynomial.aeval a).toLinearMap
      have hΨ : ∀ p, Ψ p = ∑ a ∈ Fintype.piFinset (fun i => D.A i),
          (∏ i, lam i (a i)) * MvPolynomial.aeval a p := by
        intro p
        simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
          smul_eq_mul]
      have hφ : ∀ i (g : Polynomial F), g.degree < D.ℓ i → (∀ t ∈ D.A i, g.eval t = 0) →
          phi (D.E i) (D.β i) (c i) g = 0 := by
        intro i g hg hgA
        have hb : hadamardMul (D.β i) (evalOn1 F (D.E i) g) ∈ D.factorXDual i := by
          unfold PolyEvalData.factorXDual weightCode
          refine Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ?_)
          unfold polySpace1Vanishing
          refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · rw [polySpace1_Ico_eq, Polynomial.mem_degreeLT]
            exact hg
          · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Polynomial.leval_apply]
            intro t ht
            exact hgA t ht
        have h5 := hc i _ hb
        rw [dotProduct_comm] at h5
        exact h5
      have heq : bigPhi D c f = Ψ f := by
        rw [box_eq] at hf1
        refine eq_on_box D.ℓ (bigPhi D c) Ψ ?_ f hf1
        intro k hk
        rw [bigPhi_monomial, hΨ]
        have h6 : ∀ i, phi (D.E i) (D.β i) (c i) (Polynomial.X ^ (k i)) =
            ∑ t ∈ D.A i, lam i t * t ^ (k i) := by
          intro i
          rw [phi_eq_sum_A (D.A i) (D.ℓ i) (hD i).2.2.1 _ (hφ i) _ ?_]
          · simp [lam]
          · rw [Polynomial.degree_X_pow]
            exact_mod_cast hk i
        simp only [h6]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.prod_mul_distrib, aeval_monomial_one']
      rw [heq, hΨ]
      refine Finset.sum_eq_zero (fun a ha => ?_)
      rw [Fintype.mem_piFinset] at ha
      have ha' : a ∈ D.setA := by
        rw [PolyEvalData.setA, Set.mem_univ_pi]
        intro i
        exact ha i
      rw [hf2 a ha', mul_zero]

end code


section extra

variable {F : Type*} [Field F]

/-- Tensor product of univariate polynomials as a multivariate polynomial, truncated to a box. -/
noncomputable def tensorPoly {u : ℕ} (g : Fin u → Polynomial F) (bd : Fin u → ℕ) :
    MvPolynomial (Fin u) F :=
  ∑ k ∈ Fintype.piFinset (fun i => Finset.range (bd i)),
    monomial (Finsupp.equivFunOnFinite.symm k) (∏ i, (g i).coeff (k i))

lemma tensorPoly_mem {u : ℕ} (g : Fin u → Polynomial F) (bd : Fin u → ℕ) :
    tensorPoly g bd ∈ restrictSupport F {e : Fin u →₀ ℕ | ∀ i, e i < bd i} := by
  classical
  refine Submodule.sum_mem _ (fun k hk => ?_)
  rw [mem_restrictSupport_iff]
  intro e he
  have he' := support_monomial_subset he
  rw [Finset.mem_singleton] at he'
  subst he'
  rw [Fintype.mem_piFinset] at hk
  intro i
  simpa using hk i

lemma eval_tensorPoly {u : ℕ} (g : Fin u → Polynomial F) (bd : Fin u → ℕ)
    (hg : ∀ i, (g i).natDegree < bd i) (x : Fin u → F) :
    eval x (tensorPoly g bd) = ∏ i, (g i).eval (x i) := by
  simp only [tensorPoly, map_sum, eval_monomial_equiv]
  simp only [fun i => Polynomial.eval_eq_sum_range' (hg i)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.prod_mul_distrib]

/-- Interpolation on a grid `∏ Aᵢ` by polynomials of individual degrees `< |Aᵢ|`. -/
lemma exists_interp [DecidableEq F] {u : ℕ} (A : Fin u → Finset F) (φv : (Fin u → F) → F) :
    ∃ h : MvPolynomial (Fin u) F,
      h ∈ restrictSupport F {e : Fin u →₀ ℕ | ∀ i, e i < (A i).card} ∧
      ∀ a : Fin u → F, (∀ i, a i ∈ A i) → eval a h = φv a := by
  classical
  refine ⟨∑ a ∈ Fintype.piFinset A,
    φv a • tensorPoly (fun i => Lagrange.basis (A i) id (a i)) (fun i => (A i).card), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (tensorPoly_mem _ _))
  · intro b hb
    rw [map_sum]
    have hdeg : ∀ a ∈ Fintype.piFinset A, ∀ i,
        (Lagrange.basis (A i) id (a i)).natDegree < (A i).card := by
      intro a ha i
      rw [Fintype.mem_piFinset] at ha
      rw [Lagrange.natDegree_basis (Set.injOn_id _) (ha i)]
      have : 0 < (A i).card := Finset.card_pos.mpr ⟨a i, ha i⟩
      omega
    rw [Finset.sum_eq_single b]
    · rw [MvPolynomial.smul_eval, eval_tensorPoly _ _ (hdeg b (Fintype.mem_piFinset.mpr hb))]
      rw [Finset.prod_eq_one (fun i _ => ?_), mul_one]
      have := Lagrange.eval_basis_self (v := id) (Set.injOn_id (A i : Set F)) (hb i)
      simpa using this
    · intro a ha hab
      rw [MvPolynomial.smul_eval, eval_tensorPoly _ _ (hdeg a ha)]
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra hcon
        push_neg at hcon
        exact hab (funext hcon)
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      have := Lagrange.eval_basis_of_ne (v := id) (s := A i) hi (hb i)
      simpa using this
    · intro hb'
      exact absurd (Fintype.mem_piFinset.mpr hb) hb'

/-- A nonzero polynomial with coefficients in `K0` and individual degrees `≤ bᵢ` vanishing on a
set of fewer than `∏ (bᵢ + 1)` points with coordinates in `K0`. -/
lemma exists_g {u : ℕ} (K0 : Subfield F) (b : Fin u → ℕ) (P : Finset (Fin u → F))
    (hP : ∀ x ∈ P, ∀ i, x i ∈ K0) (hcard : P.card < ∏ i, (b i + 1)) :
    ∃ g : MvPolynomial (Fin u) F, g ≠ 0 ∧ (∀ e, g.coeff e ∈ K0) ∧
      (∀ e ∈ g.support, ∀ i, e i ≤ b i) ∧ (∀ x ∈ P, eval x g = 0) := by
  classical
  let B := ∀ i, Fin (b i + 1)
  let Φ : (B → K0) →ₗ[K0] (P → K0) :=
    { toFun := fun coef x => ∑ e : B, coef e *
        ∏ i, (⟨(x : Fin u → F) i, hP x x.2 i⟩ : K0) ^ ((e i : ℕ))
      map_add' := by
        intro p q; funext x
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r p; funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hrank : Module.finrank K0 (P → K0) < Module.finrank K0 (B → K0) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe]
    simp only [B, Fintype.card_pi, Fintype.card_fin]
    exact hcard
  have hker := LinearMap.ker_ne_bot_of_finrank_lt hrank (f := Φ)
  obtain ⟨coef, hcoef_ker, hcoef_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  obtain ⟨e0, he0⟩ : ∃ e0, coef e0 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hcoef_ne (funext hcon)
  let mono : B → (Fin u →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
  have hmono_inj : Function.Injective mono := by
    intro e e' h
    funext i
    have := congrArg (fun m => m i) h
    simp only [mono, Finsupp.coe_equivFunOnFinite_symm] at this
    exact Fin.ext this
  refine ⟨∑ e : B, monomial (mono e) ((coef e : K0) : F), ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.coeff (mono e0)) h0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
      Finset.sum_eq_single e0 (fun e _ he => by
        rw [MvPolynomial.coeff_monomial, if_neg (fun h => he (hmono_inj h))])
        (fun h => absurd (Finset.mem_univ e0) h),
      MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact he0 (Subtype.ext this)
  · intro e
    rw [MvPolynomial.coeff_sum]
    refine Subfield.sum_mem _ (fun e' _ => ?_)
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact (coef e').2
    · exact Subfield.zero_mem _
  · intro e he i
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
    obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [MvPolynomial.coeff_monomial] at he'
    split_ifs at he' with hm
    · rw [← hm]
      simp only [mono, Finsupp.coe_equivFunOnFinite_symm]
      exact Nat.lt_succ_iff.mp (e' i).2
    · exact absurd rfl he'
  · intro x hx
    simp only [LinearMap.mem_ker] at hcoef_ker
    have h2 : (Φ coef ⟨x, hx⟩ : K0) = 0 := by rw [hcoef_ker]; rfl
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h2
    have h3 := congrArg (fun t : K0 => (t : F)) h2
    simp only [AddSubmonoidClass.coe_finsetSum, Subfield.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow, Subfield.coe_zero] at h3
    rw [map_sum, ← h3]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [eval_monomial_equiv]

end extra

section tower

variable {F : Type*} [Field F]

lemma eval_const_fin0 (G : MvPolynomial (Fin 0) F) (a : Fin 0 → F) :
    eval a G = G.coeff 0 := by
  have hG : G = C (G.coeff 0) := by
    ext e
    have : e = 0 := Subsingleton.elim _ _
    subst this
    simp
  conv_lhs => rw [hG]
  rw [eval_C]

/-- Field tower argument: successive evaluation keeps a nonzero polynomial nonzero. -/
lemma tower (n : ℕ) : ∀ (K : Fin (n + 1) → Subfield F) (_ : Monotone K) (b : Fin n → ℕ)
    (a : Fin n → F) (_ : ∀ i, a i ∈ K i.succ)
    (_ : ∀ i, b i < (minpoly (K i.castSucc) (a i)).natDegree)
    (G : MvPolynomial (Fin n) F) (_ : G ≠ 0) (_ : ∀ e, G.coeff e ∈ K 0)
    (_ : ∀ e ∈ G.support, ∀ i, e i ≤ b i), eval a G ≠ 0 := by
  induction n with
  | zero =>
    intro K hK b a ha hdeg G hG hcoef hsupp
    rw [eval_const_fin0]
    intro h0
    apply hG
    ext e
    have : e = 0 := Subsingleton.elim _ _
    subst this
    simpa using h0
  | succ n ih =>
    intro K hK b a ha hdeg G hG hcoef hsupp
    obtain ⟨G', hG'⟩ : ∃ G' : MvPolynomial (Fin n) F,
        G' = Polynomial.eval (C (a 0)) (finSuccEquiv F n G) := ⟨_, rfl⟩
    have heval : eval a G = eval (Fin.tail a) G' := by
      have h1 := eval_eq_eval_mv_eval' (Fin.tail a) (a 0) G
      rw [Fin.cons_self_tail] at h1
      rw [h1, Polynomial.eval_map, hG', ← Polynomial.eval₂_at_apply, eval_C]
    have hcoeffG' : ∀ ν : Fin n →₀ ℕ, G'.coeff ν =
        ∑ d ∈ (finSuccEquiv F n G).support, G.coeff (Finsupp.cons d ν) * a 0 ^ d := by
      intro ν
      rw [hG', Polynomial.eval_eq_sum, Polynomial.sum_def, coeff_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← C_pow, mul_comm (Polynomial.coeff _ d) _, coeff_C_mul, finSuccEquiv_coeff_coeff]
      exact mul_comm _ _
    have hcoef' : ∀ ν, G'.coeff ν ∈ K (0 : Fin (n + 1)).succ := by
      intro ν
      rw [hcoeffG' ν]
      refine Subfield.sum_mem _ (fun d _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ (ha 0) _))
      exact hK (Fin.zero_le _) (hcoef _)
    have hsupp' : ∀ ν ∈ G'.support, ∀ i, ν i ≤ Fin.tail b i := by
      intro ν hν i
      rw [MvPolynomial.mem_support_iff, hcoeffG' ν] at hν
      obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
      have hmem : Finsupp.cons d ν ∈ G.support := by
        rw [MvPolynomial.mem_support_iff]
        exact left_ne_zero_of_mul hd
      have h2 := hsupp _ hmem i.succ
      rw [Finsupp.cons_succ] at h2
      exact h2
    have hG'ne : G' ≠ 0 := by
      obtain ⟨e, he⟩ : ∃ e, G.coeff e ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hG (MvPolynomial.ext _ _ (fun m => by rw [hcon m, coeff_zero]))
      intro h0
      have hc := congrArg (MvPolynomial.coeff e.tail) h0
      rw [hcoeffG' e.tail, coeff_zero] at hc
      have he0mem : e 0 ∈ (finSuccEquiv F n G).support := by
        rw [Polynomial.mem_support_iff]
        intro h
        have h3 := congrArg (MvPolynomial.coeff e.tail) h
        rw [finSuccEquiv_coeff_coeff, coeff_zero, Finsupp.cons_tail] at h3
        exact he h3
      let fK : Polynomial (K 0) := ∑ d ∈ (finSuccEquiv F n G).support,
        Polynomial.monomial d (⟨G.coeff (Finsupp.cons d e.tail), hcoef _⟩ : K 0)
      have hfK_eval : Polynomial.aeval (a 0) fK = 0 := by
        refine Eq.trans ?_ hc
        simp only [fK, map_sum, Polynomial.aeval_monomial]
        rfl
      have hfK_ne : fK ≠ 0 := by
        intro h
        have h2 := congrArg (fun p => Polynomial.coeff p (e 0)) h
        simp only [fK, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Polynomial.coeff_zero] at h2
        rw [Finset.sum_eq_single_of_mem (e 0) he0mem (fun d _ hd => if_neg hd), if_pos rfl] at h2
        have h3 : G.coeff (Finsupp.cons (e 0) e.tail) = 0 := congrArg Subtype.val h2
        rw [Finsupp.cons_tail] at h3
        exact he h3
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (K 0) (a 0) hfK_eval) hfK_ne
      have hfK_deg : fK.natDegree ≤ b 0 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro d _
        by_cases hz : G.coeff (Finsupp.cons d e.tail) = 0
        · have h4 : (⟨G.coeff (Finsupp.cons d e.tail), hcoef _⟩ : K 0) = 0 := Subtype.ext hz
          rw [h4, Polynomial.monomial_zero_right, Polynomial.natDegree_zero]
          exact Nat.zero_le _
        · have hmem : Finsupp.cons d e.tail ∈ G.support := (MvPolynomial.mem_support_iff).mpr hz
          have h5 := hsupp _ hmem 0
          rw [Finsupp.cons_zero] at h5
          exact (Polynomial.natDegree_monomial_le _).trans h5
      have hdeg0 := hdeg 0
      rw [Fin.castSucc_zero] at hdeg0
      omega
    rw [heval]
    exact ih (fun j => K j.succ) (hK.comp Fin.strictMono_succ.monotone) (Fin.tail b) (Fin.tail a)
      (fun i => ha i.succ) (fun i => hdeg i.succ) G' hG'ne hcoef' hsupp'

end tower

end P2M_95912349

theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (D : PolyEvalData F (Fin u)) (hD : D.WellDefined)
    (K : Fin (u + 1) → Subfield F) (hK : Monotone K) (hKtop : K (Fin.last u) = ⊤)
    (hE : ∀ i, ∀ x ∈ D.E i, x ∈ K 0)
    (hA : ∀ i : Fin u, ∀ a ∈ D.A i, a ∈ K i.succ ∧
      D.ℓ i - (D.A i).card + 1 ≤ (minpoly (K i.castSucc) a).natDegree) :
    ((∏ i, (D.ℓ i - (D.A i).card + 1) : ℕ) : ℕ∞) ≤ D.code.xDistance := by
  unfold CSSCode.xDistance
  refine le_iInf₂ (fun c hc => le_iInf (fun hnc => ?_))
  suffices H : ∏ i, (D.ℓ i - (D.A i).card + 1) ≤ hammingNorm c by exact_mod_cast H
  by_contra hlt
  push_neg at hlt
  apply hnc
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (Fin u → F),
      P = (Finset.univ.filter (fun x => c x ≠ 0)).image D.point := ⟨_, rfl⟩
  have hPcard : P.card < ∏ i, (D.ℓ i - (D.A i).card + 1) := by
    rw [hPdef]
    exact lt_of_le_of_lt Finset.card_image_le hlt
  have hPK : ∀ x ∈ P, ∀ i, x i ∈ K 0 := by
    intro x hx i
    rw [hPdef] at hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hE i _ (y i).2
  obtain ⟨g, hg0, hgK, hgdeg, hgP⟩ :=
    P2M_95912349.exists_g (K 0) (fun i => D.ℓ i - (D.A i).card) P hPK hPcard
  have hgA : ∀ a ∈ D.setA, MvPolynomial.eval a g ≠ 0 := by
    intro a ha
    rw [PolyEvalData.setA, Set.mem_univ_pi] at ha
    exact P2M_95912349.tower u K hK (fun i => D.ℓ i - (D.A i).card) a
      (fun i => (hA i (a i) (ha i)).1)
      (fun i => Nat.lt_of_succ_le (hA i (a i) (ha i)).2) g hg0 hgK hgdeg
  show ∀ z ∈ D.code.CZ, c ⬝ᵥ z = 0
  intro z hz
  rw [P2M_95912349.CZ_eq D hD] at hz
  unfold weightCode at hz
  obtain ⟨z1, hz1, rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hz1
  rw [P2M_95912349.box_eq] at hf
  obtain ⟨h, hh, hhA⟩ := P2M_95912349.exists_interp D.A
    (fun a => MvPolynomial.eval a f / MvPolynomial.eval a g)
  have hhA' : ∀ a : Fin u → F, (∀ i, a i ∈ D.A i) →
      MvPolynomial.eval a h = MvPolynomial.eval a f / MvPolynomial.eval a g := hhA
  have hgh : g * h ∈ MvPolynomial.restrictSupport F {e : Fin u →₀ ℕ | ∀ i, e i < D.ℓ i} := by
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro e he
    obtain ⟨e1, he1, e2, he2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul g h he)
    rw [MvPolynomial.mem_restrictSupport_iff] at hh
    intro i
    have h1 : e1 i ≤ D.ℓ i - (D.A i).card := hgdeg e1 he1 i
    have h2 : e2 i < (D.A i).card := hh he2 i
    have h3 := (hD i).2.2.1
    simp only [Finsupp.add_apply]
    omega
  have hfgh : f - g * h ∈
      polySpaceVanishing F (Set.univ.pi fun i => Set.Ico (0 : ℝ) (D.ℓ i)) D.setA := by
    unfold polySpaceVanishing
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [P2M_95912349.box_eq]
      exact Submodule.sub_mem _ hf hgh
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      intro a ha
      show MvPolynomial.eval a (f - g * h) = 0
      have ha' := ha
      rw [PolyEvalData.setA, Set.mem_univ_pi] at ha'
      rw [map_sub, map_mul, hhA' a ha', mul_div_cancel₀ _ (hgA a ha), sub_self]
  have hz'mem : hadamardMul D.tensorWeight (evalAt F D.point (f - g * h)) ∈
      D.code.CZ ⊓ dual D.code.CX := by
    rw [P2M_95912349.CZ_inf_dual_CX D hD]
    unfold weightCode
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hfgh)
  obtain ⟨hz'Z, hz'X⟩ := Submodule.mem_inf.mp hz'mem
  obtain ⟨x1, hx1, y1, hy1, hxy⟩ := Submodule.mem_sup.mp hc
  have hc1 : c ⬝ᵥ hadamardMul D.tensorWeight (evalAt F D.point (f - g * h)) = 0 := by
    rw [← hxy, add_dotProduct]
    have e1 : hadamardMul D.tensorWeight (evalAt F D.point (f - g * h)) ⬝ᵥ x1 = 0 :=
      hz'X x1 hx1
    have e2 : y1 ⬝ᵥ hadamardMul D.tensorWeight (evalAt F D.point (f - g * h)) = 0 :=
      hy1 _ hz'Z
    rw [dotProduct_comm] at e1
    rw [e1, e2, add_zero]
  have hc2 : c ⬝ᵥ hadamardMul D.tensorWeight (evalAt F D.point (g * h)) = 0 := by
    unfold dotProduct
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hcx : c x = 0
    · rw [hcx, zero_mul]
    · have hxP : D.point x ∈ P := by
        rw [hPdef]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩)
      have h0 : MvPolynomial.eval (D.point x) g = 0 := hgP _ hxP
      rw [P2M_95912349.hadamardMul_apply, P2M_95912349.evalAt_apply, map_mul, h0, zero_mul,
        mul_zero, mul_zero]
  have hsplit : hadamardMul D.tensorWeight (evalAt F D.point f) =
      hadamardMul D.tensorWeight (evalAt F D.point (f - g * h)) +
        hadamardMul D.tensorWeight (evalAt F D.point (g * h)) := by
    rw [← map_add, ← map_add, sub_add_cancel]
  rw [hsplit, dotProduct_add, hc1, hc2, add_zero]
