-- Prove2me | solution 1 for ClassNumberFormula.dirichlet_class_number_formula_pos
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T20:02:05.594455+00:00
-- url     : https://prove2.me/submissions/9b311261-607f-4a7e-aa8d-55193b1f9cfd

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_7b.hex_e6.Thm_ClassNumberFormula_quadratic_integral_basis
import Theorems.hex_a3.hex_4e.Thm_ClassNumberFormula_exists_oriented_basis
import Theorems.hex_d8.hex_8e.Thm_ClassNumberFormula_BinaryQuadForm_ofIdealBasis_coeffs
import Theorems.hex_cc.hex_9e.Thm_ClassNumberFormula_BinaryQuadForm_beta_eq
import Theorems.hex_dd.hex_e8.Thm_ClassNumberFormula_BinaryQuadForm_norm_formIdeal
import Theorems.hex_78.hex_90.Thm_ClassNumberFormula_BinaryQuadForm_properlyEquivalent_formsOfDisc_equivalence
import Theorems.hex_b0.hex_b3.Thm_ClassNumberFormula_pellEpsilon_fundamental_unit_or_square
import Theorems.hex_7b.hex_c7.Thm_ClassNumberFormula_pell_four_solvable
import Theorems.hex_69.hex_bf.Thm_ClassNumberFormula_class_number_formula
import Theorems.hex_b3.hex_13.Thm_ClassNumberFormula_quadratic_dedekindZeta_eq_zeta_mul_L
import Theorems.hex_f7.hex_67.Thm_ClassNumberFormula_quadratic_adjoinRoot_discr
import Theorems.hex_c4.hex_24.Thm_ClassNumberFormula_irreducible_X_sq_sub_C_of_squarefree
import Theorems.hex_a5.hex_1c.Thm_ClassNumberFormula_fundamental_kernel
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula.AuxP

open Polynomial ClassNumberFormula ClassNumberFormula.BinaryQuadForm

/-- The classes of forms of discriminant `d`. -/
abbrev FQ (d : ℤ) : Type :=
  Quot (fun f g : FormsOfDisc d => BinaryQuadForm.ProperlyEquivalent f.1 g.1)

theorem mk_eq_iff (d : ℤ) (F G : FormsOfDisc d) :
    (Quot.mk _ F : FQ d) = Quot.mk _ G ↔ BinaryQuadForm.ProperlyEquivalent F.1 G.1 :=
  Quot.eq.trans (BinaryQuadForm.properlyEquivalent_formsOfDisc_equivalence d).eqvGen_iff

/-- The form `(-a, b, -c)`. -/
def tilde (f : BinaryQuadForm) : BinaryQuadForm := ⟨-f.a, f.b, -f.c⟩

theorem tilde_disc (f : BinaryQuadForm) : (tilde f).disc = f.disc := by
  show f.b ^ 2 - 4 * (-f.a) * (-f.c) = f.b ^ 2 - 4 * f.a * f.c
  ring

section
variable (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]

local notation "𝓚" => AdjoinRoot (X ^ 2 - C (m : ℚ))

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) ^ 2 = (m : 𝓚) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C (m : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  have h2 := sub_eq_zero.mp h
  rw [h2]
  rfl

/-- The quadratic relation `ω² = sω - n` of the integral basis, with `d = s² - 4n`
and `√d = 2ω - s`. -/
theorem omega_rel (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚))
    (hb0 : (b 0 : 𝓚) = 1)
    (hb1 : (b 1 : 𝓚) = (if m % 4 = 1 then (1 + AdjoinRoot.root (X ^ 2 - C (m : ℚ))) / 2
      else AdjoinRoot.root (X ^ 2 - C (m : ℚ)))) :
    ∃ s n : ℤ, b 0 = 1 ∧ b 1 * b 1 = (s : 𝓞 𝓚) * b 1 - (n : 𝓞 𝓚) ∧
      quadDisc m = s ^ 2 - 4 * n ∧ quadSqrtD m = 2 * (b 1 : 𝓚) - (s : 𝓚) := by
  have hb0' : b 0 = 1 := by
    apply RingOfIntegers.ext
    rw [hb0]; simp
  have hr := root_sq m
  by_cases h : m % 4 = 1
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, 4 * n = 1 - m := ⟨(1 - m) / 4, by omega⟩
    have hnK : (4 : 𝓚) * (n : 𝓚) = 1 - (m : 𝓚) := by exact_mod_cast congrArg (fun z : ℤ => (z : 𝓚)) hn
    refine ⟨1, n, hb0', ?_, ?_, ?_⟩
    · apply RingOfIntegers.ext
      simp only [map_mul, map_sub, map_intCast, hb1, if_pos h]
      push_cast
      linear_combination (1 / 4 : 𝓚) * hr + (1 / 4 : 𝓚) * hnK
    · unfold quadDisc
      rw [if_pos h]
      omega
    · simp only [quadSqrtD, if_pos h, hb1]
      push_cast
      ring
  · refine ⟨0, -m, hb0', ?_, ?_, ?_⟩
    · apply RingOfIntegers.ext
      simp only [map_mul, map_sub, map_intCast, hb1, if_neg h]
      push_cast
      linear_combination hr
    · unfold quadDisc
      rw [if_neg h]
      ring
    · simp only [quadSqrtD, if_neg h, hb1]
      push_cast
      ring

/-- The norm in coordinates relative to an integral basis `(1, ω)`. -/
theorem norm_coord (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (hb0 : b 0 = 1) (s n : ℤ)
    (hω : b 1 * b 1 = (s : 𝓞 𝓚) * b 1 - (n : 𝓞 𝓚)) (x y : ℤ) :
    Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y + n * y ^ 2 := by
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  have e0 : (x • b 0 + y • b 1) * b 0 = x • b 0 + y • b 1 := by rw [hb0]; ring
  have e1 : (x • b 0 + y • b 1) * b 1 = (-(n * y)) • b 0 + (x + s * y) • b 1 := by
    rw [hb0]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (y : 𝓞 𝓚) * hω
  rw [e0, e1]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply]
  simp
  ring

theorem formIdeal_ne_zero' (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : f.a ≠ 0) :
    f.formIdeal m hf ≠ 0 := by
  intro h
  have hmem : (f.a : 𝓞 𝓚) ∈ f.formIdeal m hf := Ideal.subset_span (by simp)
  rw [h] at hmem
  have h0 : (f.a : 𝓞 𝓚) = 0 := by simpa using hmem
  exact ha (by exact_mod_cast h0)

/-- An ideal is generated by any of its `ℤ`-bases. -/
theorem ideal_eq_span_basis {I : Ideal (𝓞 𝓚)} (e : Module.Basis (Fin 2) ℤ I) :
    I = Ideal.span {(e 0 : 𝓞 𝓚), (e 1 : 𝓞 𝓚)} := by
  apply le_antisymm
  · intro z hz
    have h1 : (⟨z, hz⟩ : I) ∈ AddSubgroup.closure (Set.range e) := by
      rw [← Submodule.span_int_eq_addSubgroupClosure]
      show (⟨z, hz⟩ : I) ∈ Submodule.span ℤ (Set.range e)
      rw [e.span_eq]
      trivial
    have key : ∀ w : I, w ∈ AddSubgroup.closure (Set.range e) →
        (w : 𝓞 𝓚) ∈ Ideal.span {(e 0 : 𝓞 𝓚), (e 1 : 𝓞 𝓚)} := by
      intro w hw
      induction hw using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      | zero => exact Ideal.zero_mem _
      | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
      | neg x _ hx => exact neg_mem hx
    exact key _ h1
  · rw [Ideal.span_le]
    rintro w (rfl | rfl)
    · exact (e 0).2
    · exact (e 1).2

/-- Multiplying a `ℤ`-basis of an ideal by `x ≠ 0` gives a basis of `(x) * I`. -/
theorem exists_scaled_basis {I J : Ideal (𝓞 𝓚)} (x : 𝓞 𝓚) (hx : x ≠ 0)
    (hJ : J = Ideal.span {x} * I) (e : Module.Basis (Fin 2) ℤ I) :
    ∃ E : Module.Basis (Fin 2) ℤ J, ∀ i, (E i : 𝓞 𝓚) = x * (e i : 𝓞 𝓚) := by
  subst hJ
  let φ : I →ₗ[ℤ] (Ideal.span {x} * I : Ideal (𝓞 𝓚)) :=
    { toFun := fun z => ⟨x * z, Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) z.2⟩
      map_add' := fun z w => Subtype.ext (by simp [mul_add])
      map_smul' := fun c z => Subtype.ext (by simp; ring) }
  have hinj : Function.Injective φ := by
    intro z w hzw
    have h1 : x * (z : 𝓞 𝓚) = x * (w : 𝓞 𝓚) := congrArg Subtype.val hzw
    exact Subtype.ext (mul_left_cancel₀ hx h1)
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hw
    exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨e.map (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩), fun i => by rw [Module.Basis.map_apply]; rfl⟩

/-- Coordinates of a scaled family: the determinant is multiplied by the norm. -/
theorem det_scaled (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (x : 𝓞 𝓚) (v w : Fin 2 → 𝓞 𝓚)
    (h : ∀ i, w i = x * v i) :
    Matrix.det (Matrix.of fun i j => b.repr (w j) i)
      = Algebra.norm ℤ x * Matrix.det (Matrix.of fun i j => b.repr (v j) i) := by
  have hM : (Matrix.of fun i j => b.repr (w j) i)
      = Algebra.leftMulMatrix b x * (Matrix.of fun i j => b.repr (v j) i) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h j]
    have h1 := congrFun (Algebra.leftMulMatrix_mulVec_repr b x (v j)) i
    rw [← h1]
    rfl
  rw [hM, Matrix.det_mul, ← Algebra.norm_eq_matrix_det]

/-- The coordinate determinant of a basis of an ideal has absolute value the ideal norm. -/
theorem natAbs_det_coord (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) {J : Ideal (𝓞 𝓚)}
    (E : Module.Basis (Fin 2) ℤ J) :
    (Matrix.det (Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i)).natAbs = Ideal.absNorm J := by
  have h := Ideal.natAbs_det_basis_change b J E
  rw [Module.Basis.det_apply] at h
  have hmat : b.toMatrix ((Subtype.val : J → 𝓞 𝓚) ∘ E)
      = Matrix.of fun i j => b.repr (E j : 𝓞 𝓚) i := by
    ext i j
    simp [Module.Basis.toMatrix_apply]
  rw [← hmat]
  exact h

theorem norm_intCast (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (hb0 : b 0 = 1) (s n : ℤ)
    (hω : b 1 * b 1 = (s : 𝓞 𝓚) * b 1 - (n : 𝓞 𝓚)) (z : ℤ) :
    Algebra.norm ℤ ((z : 𝓞 𝓚)) = z ^ 2 := by
  have h := norm_coord m b hb0 s n hω z 0
  rw [hb0] at h
  simpa using h

/-- The leading coefficient of a form of discriminant `quadDisc m` is nonzero. -/
theorem a_ne_zero (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) : f.a ≠ 0 := by
  intro ha
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨s, n, hb0', hω, hD, -⟩ := omega_rel m b hb0 hb1
  have hd : quadDisc m = f.b ^ 2 := by rw [← hf, BinaryQuadForm.disc, ha]; ring
  have h1 : (2 * b 1 - (s : 𝓞 𝓚)) ^ 2 = ((f.b : ℤ) : 𝓞 𝓚) ^ 2 := by
    have hDO : ((quadDisc m : ℤ) : 𝓞 𝓚) = (s : 𝓞 𝓚) ^ 2 - 4 * n := by rw [hD]; push_cast; ring
    have h3 : ((f.b : ℤ) : 𝓞 𝓚) ^ 2 = ((quadDisc m : ℤ) : 𝓞 𝓚) := by rw [hd]; push_cast; ring
    rw [h3, hDO]
    linear_combination 4 * hω
  have h2 : (2 * b 1 - (s : 𝓞 𝓚) - f.b) * (2 * b 1 - (s : 𝓞 𝓚) + f.b) = 0 := by
    linear_combination h1
  have key : ∀ t : ℤ, (2 : ℤ) • b 1 + t • b 0 ≠ 0 := by
    intro t h
    have h3 := congrArg (fun z => b.repr z 1) h
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, map_zero, Finsupp.zero_apply] at h3
    simp at h3
  rcases mul_eq_zero.mp h2 with h | h
  · refine key (-s - f.b) ?_
    rw [hb0']
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination h
  · refine key (-s + f.b) ?_
    rw [hb0']
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination h

theorem formIdeal_congr (f g : BinaryQuadForm) (hf : f.disc = quadDisc m)
    (hg : g.disc = quadDisc m) (h : f = g) : f.formIdeal m hf = g.formIdeal m hg := by
  subst h
  rfl

theorem formIdeal_tilde (f : BinaryQuadForm) (hf : f.disc = quadDisc m)
    (h : (tilde f).disc = quadDisc m) : (tilde f).formIdeal m h = f.formIdeal m hf := by
  have hB : (tilde f).betaSub m h = f.betaSub m hf := rfl
  show Ideal.span {((-f.a : ℤ) : 𝓞 𝓚), (tilde f).betaSub m h}
    = Ideal.span {(f.a : 𝓞 𝓚), f.betaSub m hf}
  rw [hB]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_pair.mpr ⟨-1, 0, by push_cast; ring⟩
    · exact Ideal.subset_span (by simp)
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_pair.mpr ⟨-1, 0, by push_cast; ring⟩
    · exact Ideal.subset_span (by simp)

/-- `(a, β)` is a `ℤ`-basis of the ideal of a form with `a ≠ 0`. -/
theorem exists_formIdeal_basis (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha0 : f.a ≠ 0)
    (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚))
    (hb0 : (b 0 : 𝓚) = 1)
    (hb1 : (b 1 : 𝓚) = (if m % 4 = 1 then (1 + AdjoinRoot.root (X ^ 2 - C (m : ℚ))) / 2
      else AdjoinRoot.root (X ^ 2 - C (m : ℚ)))) :
    ∃ e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf),
      ((e 0 : f.formIdeal m hf) : 𝓞 𝓚) = (f.a : 𝓞 𝓚) ∧
      ((e 1 : f.formIdeal m hf) : 𝓞 𝓚) = f.betaSub m hf ∧
      Matrix.det (Matrix.of fun i j => b.repr ((e j : f.formIdeal m hf) : 𝓞 𝓚) i) = f.a := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℤ, f.beta m = (b 1 : 𝓚) + (t : 𝓚) :=
    ⟨_, BinaryQuadForm.beta_eq m f hf b hb0 hb1⟩
  set A : 𝓞 𝓚 := (f.a : 𝓞 𝓚) with hA
  set B : 𝓞 𝓚 := f.betaSub m hf with hB
  have hBK : ((B : 𝓞 𝓚) : 𝓚) = f.beta m := rfl
  have hSK : (quadSqrtD m) ^ 2 = (quadDisc m : 𝓚) := quadSqrtD_sq m
  have hdK : (f.b : 𝓚) ^ 2 - 4 * (f.a : 𝓚) * (f.c : 𝓚) = (quadDisc m : 𝓚) := by
    rw [← hf, BinaryQuadForm.disc]; push_cast; ring
  have hβK : (f.beta m) ^ 2 = (f.b : 𝓚) * f.beta m - (f.a : 𝓚) * (f.c : 𝓚) := by
    simp only [BinaryQuadForm.beta]
    linear_combination (1 / 4 : 𝓚) * hSK - (1 / 4 : 𝓚) * hdK
  have hBsq : B ^ 2 = (f.b : 𝓞 𝓚) * B - A * (f.c : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_sub, map_mul, map_intCast, hBK, hA]
    exact hβK
  have hb0' : b 0 = 1 := by
    apply RingOfIntegers.ext
    rw [hb0]; simp
  have hb1' : b 1 = B - (t : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    simp only [map_sub, map_intCast, hBK, ht]
    ring
  have rA : A = f.a • b 0 := by rw [hb0', hA]; simp
  have rB : B = t • b 0 + b 1 := by rw [hb0', hb1']; simp
  have hAmem : A ∈ f.formIdeal m hf := Ideal.subset_span (by simp [hA])
  have hBmem : B ∈ f.formIdeal m hf := Ideal.subset_span (by simp [hB])
  have hli : LinearIndependent ℤ (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf) := by
    have hAB : LinearIndependent ℤ (![A, B] : Fin 2 → 𝓞 𝓚) := by
      rw [LinearIndependent.pair_iff]
      intro u w h1
      rw [rA, rB] at h1
      have h2 := congrArg b.repr h1
      have c1 := DFunLike.congr_fun h2 1
      have c0 := DFunLike.congr_fun h2 0
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, map_zero, Finsupp.zero_apply] at c0 c1
      simp at c0 c1
      subst c1
      simp at c0
      exact ⟨by tauto, rfl⟩
    refine LinearIndependent.of_comp ((Submodule.subtype (f.formIdeal m hf)).restrictScalars ℤ) ?_
    have hcomp : (⇑((Submodule.subtype (f.formIdeal m hf)).restrictScalars ℤ)
        ∘ (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf)) = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact hAB
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (![⟨A, hAmem⟩, ⟨B, hBmem⟩] : Fin 2 → f.formIdeal m hf)) := by
    rintro ⟨z, hz⟩ -
    obtain ⟨u, w, rfl⟩ := Ideal.mem_span_pair.mp hz
    have hu := b.sum_repr u
    have hw := b.sum_repr w
    rw [Fin.sum_univ_two, hb0', hb1'] at hu hw
    simp only [zsmul_eq_mul, mul_one] at hu hw
    set x1 := b.repr u 0
    set y1 := b.repr u 1
    set x2 := b.repr w 0
    set y2 := b.repr w 1
    have key : (⟨u * A + w * B, hz⟩ : f.formIdeal m hf)
        = (x1 - y1 * t - y2 * f.c) • (⟨A, hAmem⟩ : f.formIdeal m hf)
          + (y1 * f.a + x2 + y2 * (f.b - t)) • (⟨B, hBmem⟩ : f.formIdeal m hf) := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      rw [← hu, ← hw]
      push_cast
      rw [hA]
      linear_combination (y2 : 𝓞 𝓚) * hBsq
    rw [key]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf) := Module.Basis.mk hli hsp
  have he0 : ((e 0 : f.formIdeal m hf) : 𝓞 𝓚) = A := by simp [e]
  have he1 : ((e 1 : f.formIdeal m hf) : 𝓞 𝓚) = B := by simp [e]
  refine ⟨e, he0, he1, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, he0, he1]
  rw [rA, rB]
  simp only [map_add, map_smul, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply]
  simp

/-- The key lemma: if the ideals of two forms are in the same ideal class, the forms are
equivalent up to the sign change `f ↦ (-a, b, -c)`; the sign is controlled by the norms. -/
theorem key_G (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚))
    (hb0 : (b 0 : 𝓚) = 1)
    (hb1 : (b 1 : 𝓚) = (if m % 4 = 1 then (1 + AdjoinRoot.root (X ^ 2 - C (m : ℚ))) / 2
      else AdjoinRoot.root (X ^ 2 - C (m : ℚ))))
    (f g : BinaryQuadForm) (hf : f.disc = quadDisc m) (hg : g.disc = quadDisc m)
    (hfa : f.a ≠ 0) (hga : g.a ≠ 0) (x y : 𝓞 𝓚) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : Ideal.span {x} * g.formIdeal m hg = Ideal.span {y} * f.formIdeal m hf) :
    ∃ D : ℤ, (D = 1 ∨ D = -1) ∧ Algebra.norm ℤ y * f.a = Algebra.norm ℤ x * g.a * D ∧
      (D = 1 → BinaryQuadForm.ProperlyEquivalent g f) ∧
      (D = -1 → BinaryQuadForm.ProperlyEquivalent g (tilde f)) := by
  classical
  obtain ⟨ef, hef0, hef1, hefdet⟩ := exists_formIdeal_basis m f hf hfa b hb0 hb1
  obtain ⟨eg, heg0, heg1, hegdet⟩ := exists_formIdeal_basis m g hg hga b hb0 hb1
  obtain ⟨Eg, hEg⟩ := exists_scaled_basis m x hx rfl eg
  obtain ⟨Ef, hEf⟩ := exists_scaled_basis m y hy hxy ef
  have dEg := det_scaled m b x (fun i => (eg i : 𝓞 𝓚)) (fun i => (Eg i : 𝓞 𝓚)) hEg
  have dEf := det_scaled m b y (fun i => (ef i : 𝓞 𝓚)) (fun i => (Ef i : 𝓞 𝓚)) hEf
  rw [hegdet] at dEg
  rw [hefdet] at dEf
  have ng := natAbs_det_coord m b Eg
  have nf := natAbs_det_coord m b Ef
  set T : Matrix (Fin 2) (Fin 2) ℤ := Eg.toMatrix Ef with hTdef
  have hT : ∀ i, (Ef i : 𝓞 𝓚) = ∑ j, T j i • (Eg j : 𝓞 𝓚) := by
    intro i
    have h1 := Eg.sum_toMatrix_smul_self Ef i
    have h2 : (Ef i : 𝓞 𝓚) = ((∑ j, Eg.toMatrix Ef j i • Eg j :
        (Ideal.span {x} * g.formIdeal m hg : Ideal (𝓞 𝓚))) : 𝓞 𝓚) := by rw [h1]
    rw [h2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [T]
  have hM : (Matrix.of fun i j => b.repr (Ef j : 𝓞 𝓚) i)
      = (Matrix.of fun i j => b.repr (Eg j : 𝓞 𝓚) i) * T := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hT j]
    simp only [Fin.sum_univ_two, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  have hdetM : Algebra.norm ℤ y * f.a = Algebra.norm ℤ x * g.a * T.det := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul] at h
    rw [← dEf, ← dEg]
    exact h
  have hNx : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hTdet : T.det = 1 ∨ T.det = -1 := by
    have h1 : (Algebra.norm ℤ y * f.a).natAbs = (Algebra.norm ℤ x * g.a).natAbs := by
      rw [← dEf, ← dEg, nf, ng]
    rw [hdetM, Int.natAbs_mul] at h1
    have h2 : (Algebra.norm ℤ x * g.a).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (mul_ne_zero hNx hga)
    have h3 : T.det.natAbs = 1 := by
      have h4 : (Algebra.norm ℤ x * g.a).natAbs * T.det.natAbs
          = (Algebra.norm ℤ x * g.a).natAbs * 1 := by rw [h1, mul_one]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h2) h4
    exact Int.natAbs_eq_natAbs_iff.mp (by simpa using h3)
  set p : ℤ := T 0 0 with hp
  set q : ℤ := T 0 1 with hq
  set r : ℤ := T 1 0 with hr
  set s : ℤ := T 1 1 with hs
  have hA : y * (f.a : 𝓞 𝓚) = x * ((p : 𝓞 𝓚) * (g.a : 𝓞 𝓚) + (r : 𝓞 𝓚) * g.betaSub m hg) := by
    have h := hT 0
    rw [Fin.sum_univ_two, hEf, hEg, hEg, hef0, heg0, heg1] at h
    rw [h]
    simp only [zsmul_eq_mul]
    ring
  have hB : y * f.betaSub m hf
      = x * ((q : 𝓞 𝓚) * (g.a : 𝓞 𝓚) + (s : 𝓞 𝓚) * g.betaSub m hg) := by
    have h := hT 1
    rw [Fin.sum_univ_two, hEf, hEg, hEg, hef1, heg0, heg1] at h
    rw [h]
    simp only [zsmul_eq_mul]
    ring
  have hev : ∀ u v : ℤ, T.det * f.eval u v = g.eval (p * u + q * v) (r * u + s * v) := by
    intro u v
    have h1 : y * (u • (f.a : 𝓞 𝓚) + v • f.betaSub m hf)
        = x * ((p * u + q * v) • (g.a : 𝓞 𝓚) + (r * u + s * v) • g.betaSub m hg) := by
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination (u : 𝓞 𝓚) * hA + (v : 𝓞 𝓚) * hB
    have h2 := congrArg (Algebra.norm ℤ) h1
    rw [map_mul, map_mul, BinaryQuadForm.norm_formIdeal, BinaryQuadForm.norm_formIdeal] at h2
    have h3 : (Algebra.norm ℤ x * g.a) * (T.det * f.eval u v)
        = (Algebra.norm ℤ x * g.a) * g.eval (p * u + q * v) (r * u + s * v) := by
      linear_combination h2 - (f.eval u v) * hdetM
    exact mul_left_cancel₀ (mul_ne_zero hNx hga) h3
  have e10 := hev 1 0
  have e01 := hev 0 1
  have e11 := hev 1 1
  simp only [BinaryQuadForm.eval] at e10 e01 e11
  refine ⟨T.det, hTdet, hdetM, ?_, ?_⟩
  · intro hD
    rw [hD] at e10 e01 e11
    refine ⟨⟨T, hD⟩, ?_⟩
    ext
    · show g.a * p ^ 2 + g.b * p * r + g.c * r ^ 2 = f.a
      linear_combination -e10
    · show 2 * g.a * p * q + g.b * (p * s + q * r) + 2 * g.c * r * s = f.b
      linear_combination -e11 + e10 + e01
    · show g.a * q ^ 2 + g.b * q * s + g.c * s ^ 2 = f.c
      linear_combination -e01
  · intro hD
    rw [hD] at e10 e01 e11
    have hdet' : (!![p, -q; r, -s] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two_of]
      have h := hD
      rw [Matrix.det_fin_two] at h
      linear_combination -h
    refine ⟨⟨!![p, -q; r, -s], hdet'⟩, ?_⟩
    ext
    · show g.a * p ^ 2 + g.b * p * r + g.c * r ^ 2 = -f.a
      linear_combination -e10
    · show 2 * g.a * p * (-q) + g.b * (p * (-s) + (-q) * r) + 2 * g.c * r * (-s) = f.b
      linear_combination e11 - e10 - e01
    · show g.a * (-q) ^ 2 + g.b * (-q) * (-s) + g.c * (-s) ^ 2 = -f.c
      linear_combination -e01

/-- Equivalent forms have ideals in the same class, with an explicit multiplier. -/
theorem satz3 (f : BinaryQuadForm) (hf : f.disc = quadDisc m)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hg : (f.comp γ).disc = quadDisc m)
    (hf0 : f.a ≠ 0) (hg0 : (f.comp γ).a ≠ 0) :
    ∃ δ : 𝓞 𝓚, δ ≠ 0 ∧
      δ * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) • (f.a : 𝓞 𝓚)
        + ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) • f.betaSub m hf)
        = (f.a : 𝓞 𝓚) * ((f.comp γ).a : 𝓞 𝓚) ∧
      Ideal.span {(f.a : 𝓞 𝓚)} * (f.comp γ).formIdeal m hg
        = Ideal.span {δ} * f.formIdeal m hf := by
  classical
  set p : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with hp
  set q : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hq
  set r : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hr
  set s : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hs
  have hdetZ : p * s - q * r = 1 := by
    have := γ.det_coe
    rw [Matrix.det_fin_two] at this
    exact this
  have hga : (f.comp γ).a = f.a * p ^ 2 + f.b * p * r + f.c * r ^ 2 := rfl
  have hgb : (f.comp γ).b = 2 * f.a * p * q + f.b * (p * s + q * r) + 2 * f.c * r * s := rfl
  have hSK : (quadSqrtD m) ^ 2 = (quadDisc m : 𝓚) := quadSqrtD_sq m
  have hdK : (f.b : 𝓚) ^ 2 - 4 * (f.a : 𝓚) * (f.c : 𝓚) = (quadDisc m : 𝓚) := by
    rw [← hf, BinaryQuadForm.disc]; push_cast; ring
  have hβK : (f.beta m) ^ 2 = (f.b : 𝓚) * f.beta m - (f.a : 𝓚) * (f.c : 𝓚) := by
    simp only [BinaryQuadForm.beta]
    linear_combination (1 / 4 : 𝓚) * hSK - (1 / 4 : 𝓚) * hdK
  have hdetK : (p : 𝓚) * s - q * r = 1 := by exact_mod_cast hdetZ
  have hβ'K : (f.comp γ).beta m
      = f.beta m + ((f.a * p * q + f.b * q * r + f.c * r * s : ℤ) : 𝓚) := by
    simp only [BinaryQuadForm.beta, hgb]
    push_cast
    linear_combination ((f.b : 𝓚) / 2) * hdetK
  set A : 𝓞 𝓚 := (f.a : 𝓞 𝓚) with hA
  set B : 𝓞 𝓚 := f.betaSub m hf with hB
  set B' : 𝓞 𝓚 := (f.comp γ).betaSub m hg with hB'
  have hBsq : B ^ 2 = (f.b : 𝓞 𝓚) * B - A * (f.c : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    have : ((B : 𝓞 𝓚) : 𝓚) = f.beta m := rfl
    simp only [map_pow, map_sub, map_mul, map_intCast, this, hA]
    exact hβK
  have hB'eq : B' = B + ((f.a * p * q + f.b * q * r + f.c * r * s : ℤ) : 𝓞 𝓚) := by
    apply RingOfIntegers.ext
    have h1 : ((B : 𝓞 𝓚) : 𝓚) = f.beta m := rfl
    have h2 : ((B' : 𝓞 𝓚) : 𝓚) = (f.comp γ).beta m := rfl
    simp only [map_add, map_intCast, h1, h2]
    exact hβ'K
  have hdet : (p : 𝓞 𝓚) * s - q * r = 1 := by exact_mod_cast hdetZ
  set A' : 𝓞 𝓚 := ((f.comp γ).a : 𝓞 𝓚) with hA'
  have hA'eq : A' = A * p ^ 2 + (f.b : 𝓞 𝓚) * p * r + (f.c : 𝓞 𝓚) * r ^ 2 := by
    rw [hA', hga, hA]; push_cast; ring
  set P : 𝓞 𝓚 := (p : 𝓞 𝓚) with hP
  set Q : 𝓞 𝓚 := (q : 𝓞 𝓚) with hQ
  set R : 𝓞 𝓚 := (r : 𝓞 𝓚) with hR
  set S : 𝓞 𝓚 := (s : 𝓞 𝓚) with hS
  set δ : 𝓞 𝓚 := P * A + R * ((f.b : 𝓞 𝓚) - B) with hδ
  have h1 : δ * (P * A + R * B) = A * A' := by
    rw [hA'eq, hδ]
    linear_combination (-R ^ 2) * hBsq
  have h2 : δ * (Q * A + S * B) = A * B' := by
    rw [hB'eq, hδ]; push_cast
    linear_combination (-R * S) * hBsq + (A * B) * hdet
  have hA0 : A ≠ 0 := by rw [hA]; exact_mod_cast hf0
  have hA'0 : A' ≠ 0 := by rw [hA']; exact_mod_cast hg0
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact mul_ne_zero hA0 hA'0 h1.symm
  refine ⟨δ, hδ0, ?_, ?_⟩
  · simp only [zsmul_eq_mul]
    exact h1
  show Ideal.span {A} * Ideal.span {A', B'} = Ideal.span {δ} * Ideal.span {A, B}
  rw [Ideal.span_mul_span', Ideal.span_mul_span', Set.singleton_mul, Set.singleton_mul,
    Set.image_pair, Set.image_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_pair.mpr ⟨P, R, by rw [← h1]; ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨Q, S, by rw [← h2]; ring⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · refine Ideal.mem_span_pair.mpr ⟨S, -R, ?_⟩
      rw [← h1, ← h2]
      linear_combination (δ * A) * hdet
    · refine Ideal.mem_span_pair.mpr ⟨-Q, P, ?_⟩
      rw [← h1, ← h2]
      linear_combination (δ * B) * hdet

/-- A unit of norm `-1` makes every form equivalent to its sign change. -/
theorem equiv_tilde_of_unit (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚))
    (hb0 : (b 0 : 𝓚) = 1)
    (hb1 : (b 1 : 𝓚) = (if m % 4 = 1 then (1 + AdjoinRoot.root (X ^ 2 - C (m : ℚ))) / 2
      else AdjoinRoot.root (X ^ 2 - C (m : ℚ))))
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (hfa : f.a ≠ 0)
    (u : (𝓞 𝓚)ˣ) (hu : Algebra.norm ℤ (u : 𝓞 𝓚) = -1) :
    BinaryQuadForm.ProperlyEquivalent f (tilde f) := by
  obtain ⟨D, -, hdet, -, h2⟩ := key_G m b hb0 hb1 f f hf hf hfa hfa (u : 𝓞 𝓚) 1 u.ne_zero
    one_ne_zero (by rw [Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.span_singleton_one])
  rw [map_one, hu] at hdet
  apply h2
  have h3 : f.a * (D + 1) = 0 := by linear_combination hdet
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hfa
  · linarith

/-- If a form is equivalent to its sign change, there is a unit of norm `-1`. -/
theorem exists_unit_of_equiv_tilde (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (hb0 : b 0 = 1) (s n : ℤ)
    (hω : b 1 * b 1 = (s : 𝓞 𝓚) * b 1 - (n : 𝓞 𝓚))
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (hfa : f.a ≠ 0)
    (h : BinaryQuadForm.ProperlyEquivalent f (tilde f)) :
    ∃ u : (𝓞 𝓚)ˣ, Algebra.norm ℤ (u : 𝓞 𝓚) = -1 := by
  obtain ⟨γ, hγ⟩ := h
  have hg : (f.comp γ).disc = quadDisc m := by rw [hγ, tilde_disc]; exact hf
  have hga : (f.comp γ).a = -f.a := by rw [hγ]; rfl
  obtain ⟨δ, hδ0, h1, h2⟩ := satz3 m f hf γ hg hfa (by rw [hga]; simpa using hfa)
  have hI : (f.comp γ).formIdeal m hg = f.formIdeal m hf := by
    rw [formIdeal_congr m _ _ hg ((tilde_disc f).trans hf) hγ, formIdeal_tilde m f hf]
  rw [hI] at h2
  have hne : f.formIdeal m hf ≠ 0 := formIdeal_ne_zero' m f hf hfa
  have h3 : Ideal.span {(f.a : 𝓞 𝓚)} = Ideal.span {δ} := mul_right_cancel₀ hne h2
  rw [Ideal.span_singleton_eq_span_singleton] at h3
  obtain ⟨u, hu⟩ := h3
  refine ⟨u, ?_⟩
  have n1 := congrArg (Algebra.norm ℤ) h1
  rw [map_mul, map_mul, BinaryQuadForm.norm_formIdeal, norm_intCast m b hb0 s n hω,
    norm_intCast m b hb0 s n hω, hga] at n1
  have hev : f.eval ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      = -f.a := hga
  rw [hev] at n1
  have n2 := congrArg (Algebra.norm ℤ) hu
  rw [map_mul, norm_intCast m b hb0 s n hω] at n2
  rw [← n2] at n1
  have h4 : f.a ^ 4 * (Algebra.norm ℤ (u : 𝓞 𝓚) + 1) = 0 := by linear_combination -n1
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hfa
  · linarith

/-- Every nonzero ideal is, up to principal factors, the ideal of a form. -/
theorem exists_form_of_ideal (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    {I : Ideal (𝓞 𝓚)} (hI : I ≠ 0) :
    ∃ (F : BinaryQuadForm) (hF : F.disc = quadDisc m),
      ∃ x y : 𝓞 𝓚, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * F.formIdeal m hF = Ideal.span {y} * I := by
  classical
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨s, n, hb0', hω, hD, hS⟩ := omega_rel m b hb0 hb1
  obtain ⟨e, he⟩ := exists_oriented_basis m b hI
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := BinaryQuadForm.ofIdealBasis_coeffs m b e
  set α : 𝓞 𝓚 := (e 0 : 𝓞 𝓚) with hαdef
  set β : 𝓞 𝓚 := (e 1 : 𝓞 𝓚) with hβdef
  set x1 : ℤ := b.repr α 0 with hx1
  set y1 : ℤ := b.repr α 1 with hy1
  set x2 : ℤ := b.repr β 0 with hx2
  set y2 : ℤ := b.repr β 1 with hy2
  set N : ℤ := (Ideal.absNorm I : ℤ) with hNdef
  have hα : α = x1 • b 0 + y1 • b 1 := by
    have h1 := b.sum_repr α
    rw [Fin.sum_univ_two] at h1
    exact h1.symm
  have hβ : β = x2 • b 0 + y2 • b 1 := by
    have h1 := b.sum_repr β
    rw [Fin.sum_univ_two] at h1
    exact h1.symm
  have hαβ : α + β = (x1 + x2) • b 0 + (y1 + y2) • b 1 := by
    rw [add_smul, add_smul]
    nth_rewrite 1 [hα]
    nth_rewrite 1 [hβ]
    abel
  have hNpos : 0 < N := by
    have h1 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
    have : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero h1
    rw [hNdef]
    exact_mod_cast this
  have hN0 : N ≠ 0 := hNpos.ne'
  have hdet : x1 * y2 - x2 * y1 = N := by
    have he' : Matrix.det (Matrix.of fun i j => b.repr ((e j : I) : 𝓞 𝓚) i) = N := he
    rw [Matrix.det_fin_two] at he'
    simpa [Matrix.of_apply] using he'
  -- the three norms
  have nα : Algebra.norm ℤ α = x1 ^ 2 + s * x1 * y1 + n * y1 ^ 2 := by
    conv_lhs => rw [hα]
    exact norm_coord m b hb0' s n hω x1 y1
  have nβ : Algebra.norm ℤ β = x2 ^ 2 + s * x2 * y2 + n * y2 ^ 2 := by
    conv_lhs => rw [hβ]
    exact norm_coord m b hb0' s n hω x2 y2
  have nαβ : Algebra.norm ℤ (α + β) = (x1 + x2) ^ 2 + s * (x1 + x2) * (y1 + y2) + n * (y1 + y2) ^ 2 := by
    rw [hαβ]
    exact norm_coord m b hb0' s n hω (x1 + x2) (y1 + y2)
  have eqa : N * a' = x1 ^ 2 + s * x1 * y1 + n * y1 ^ 2 := by rw [← ha', nα]
  have eqc : N * c' = x2 ^ 2 + s * x2 * y2 + n * y2 ^ 2 := by rw [← hc', nβ]
  have eqb : N * b' = 2 * x1 * x2 + s * (x1 * y2 + x2 * y1) + 2 * n * y1 * y2 := by
    rw [← hb', nαβ, nα, nβ]; ring
  -- the form
  have hFdisc : (⟨a', b', c'⟩ : BinaryQuadForm).disc = quadDisc m := by
    show b' ^ 2 - 4 * a' * c' = quadDisc m
    rw [hD]
    have h1 : (N * b') ^ 2 - 4 * (N * a') * (N * c') = (s ^ 2 - 4 * n) * (x1 * y2 - x2 * y1) ^ 2 := by
      rw [eqa, eqb, eqc]; ring
    rw [hdet] at h1
    have h2 : N ^ 2 * (b' ^ 2 - 4 * a' * c') = N ^ 2 * (s ^ 2 - 4 * n) := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hN0) h2
  have hα0 : α ≠ 0 := fun h => e.ne_zero 0 (Subtype.ext h)
  have hnorm0 : Algebra.norm ℤ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα0
  have ha'0 : a' ≠ 0 := by
    rw [ha'] at hnorm0
    exact right_ne_zero_of_mul hnorm0
  -- the conjugate of α and the key products
  set ω : 𝓞 𝓚 := b 1 with hωdef
  set αbar : 𝓞 𝓚 := ((x1 + y1 * s : ℤ) : 𝓞 𝓚) - (y1 : 𝓞 𝓚) * ω with hαbar
  have hα' : α = (x1 : 𝓞 𝓚) + (y1 : 𝓞 𝓚) * ω := by
    rw [hα, hb0']; simp
  have hβ' : β = (x2 : 𝓞 𝓚) + (y2 : 𝓞 𝓚) * ω := by
    rw [hβ, hb0']; simp
  have eqaO : (N : 𝓞 𝓚) * (a' : 𝓞 𝓚) = (x1 : 𝓞 𝓚) ^ 2 + s * x1 * y1 + n * y1 ^ 2 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 𝓚)) eqa
  have hdetO : (x1 : 𝓞 𝓚) * y2 - x2 * y1 = (N : 𝓞 𝓚) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 𝓚)) hdet
  set P : ℤ := x1 * x2 + s * x2 * y1 + n * y1 * y2 with hP
  have h1 : αbar * α = (N : 𝓞 𝓚) * (a' : 𝓞 𝓚) := by
    rw [hαbar, hα']
    push_cast
    linear_combination (-(y1 : 𝓞 𝓚) ^ 2) * hω - eqaO
  have h2 : αbar * β = (P : 𝓞 𝓚) + (N : 𝓞 𝓚) * ω := by
    rw [hαbar, hβ', hP]
    push_cast
    linear_combination (-(y1 : 𝓞 𝓚) * y2) * hω + ω * hdetO
  have h3 : (N : 𝓞 𝓚) * (⟨a', b', c'⟩ : BinaryQuadForm).betaSub m hFdisc = (P : 𝓞 𝓚) + (N : 𝓞 𝓚) * ω := by
    apply RingOfIntegers.ext
    have hbK : (((⟨a', b', c'⟩ : BinaryQuadForm).betaSub m hFdisc : 𝓞 𝓚) : 𝓚)
        = ((b' : 𝓚) + quadSqrtD m) / 2 := rfl
    have eqbK : (N : 𝓚) * (b' : 𝓚) = 2 * x1 * x2 + s * (x1 * y2 + x2 * y1) + 2 * n * y1 * y2 := by
      exact_mod_cast congrArg (fun z : ℤ => (z : 𝓚)) eqb
    have hdetK : (x1 : 𝓚) * y2 - x2 * y1 = (N : 𝓚) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : 𝓚)) hdet
    simp only [map_mul, map_add, map_intCast, hbK, hS, hP]
    push_cast
    linear_combination (1 / 2 : 𝓚) * eqbK + ((s : 𝓚) / 2) * hdetK
  have hαbar0 : αbar ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    have : (N : 𝓞 𝓚) * (a' : 𝓞 𝓚) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hN0) (by exact_mod_cast ha'0)
    exact this h1.symm
  -- I is generated by α and β
  have hIspan : I = Ideal.span {α, β} := ideal_eq_span_basis m e
  refine ⟨⟨a', b', c'⟩, hFdisc, (N : 𝓞 𝓚), αbar, by exact_mod_cast hN0, hαbar0, ?_⟩
  show Ideal.span {(N : 𝓞 𝓚)} * Ideal.span {((a' : ℤ) : 𝓞 𝓚), (⟨a', b', c'⟩ : BinaryQuadForm).betaSub m hFdisc}
    = Ideal.span {αbar} * I
  rw [hIspan, Ideal.span_mul_span', Ideal.span_mul_span', Set.singleton_mul, Set.singleton_mul,
    Set.image_pair, Set.image_pair, h1, h2, h3]

/-- The sign change on forms of positive discriminant. -/
def tildeF {d : ℤ} (hpos : 0 < d) (F : FormsOfDisc d) : FormsOfDisc d :=
  ⟨tilde F.1, (tilde_disc F.1).trans F.2.1, fun h => absurd h (not_lt.mpr hpos.le)⟩

/-- The map from form classes to ideal classes: it is surjective and its fibres are
`{[f], [f~]}`. -/
theorem forms_setup (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hpos : 0 < quadDisc m) :
    ∃ Φ : FQ (quadDisc m) → ClassGroup (𝓞 𝓚), Function.Surjective Φ ∧
      (∀ F G : FormsOfDisc (quadDisc m), Φ (Quot.mk _ F) = Φ (Quot.mk _ G) →
        (Quot.mk _ F : FQ (quadDisc m)) = Quot.mk _ G ∨
        (Quot.mk _ F : FQ (quadDisc m)) = Quot.mk _ (tildeF hpos G)) ∧
      (∀ F : FormsOfDisc (quadDisc m), Φ (Quot.mk _ (tildeF hpos F)) = Φ (Quot.mk _ F)) := by
  classical
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  have az : ∀ F : FormsOfDisc (quadDisc m), F.1.a ≠ 0 := fun F => a_ne_zero m hm hm0 hm1 F.1 F.2.1
  have nz : ∀ F : FormsOfDisc (quadDisc m), F.1.formIdeal m F.2.1 ≠ 0 :=
    fun F => formIdeal_ne_zero' m F.1 F.2.1 (az F)
  refine ⟨Quot.lift (fun F : FormsOfDisc (quadDisc m) =>
      ClassGroup.mk0 ⟨F.1.formIdeal m F.2.1, mem_nonZeroDivisors_iff_ne_zero.mpr (nz F)⟩) ?_,
    ?_, ?_, ?_⟩
  · rintro F G ⟨γ, hγ⟩
    have hg : (F.1.comp γ).disc = quadDisc m := by rw [hγ]; exact G.2.1
    obtain ⟨δ, hδ0, -, h2⟩ := satz3 m F.1 F.2.1 γ hg (az F) (by rw [hγ]; exact az G)
    rw [formIdeal_congr m _ _ hg G.2.1 hγ] at h2
    symm
    exact ClassGroup.mk0_eq_mk0_iff.mpr
      ⟨(F.1.a : 𝓞 𝓚), δ, by exact_mod_cast az F, hδ0, h2⟩
  · intro c
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
    have hI0 : I ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hI
    obtain ⟨F, hF, x, y, hx, hy, hxy⟩ := exists_form_of_ideal m hm hm0 hm1 hI0
    refine ⟨Quot.mk _ ⟨F, hF, fun h => absurd h (not_lt.mpr hpos.le)⟩, ?_⟩
    exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨x, y, hx, hy, hxy⟩
  · intro F G h
    have h' : ClassGroup.mk0 ⟨F.1.formIdeal m F.2.1, mem_nonZeroDivisors_iff_ne_zero.mpr (nz F)⟩
        = ClassGroup.mk0 ⟨G.1.formIdeal m G.2.1, mem_nonZeroDivisors_iff_ne_zero.mpr (nz G)⟩ := h
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h'
    obtain ⟨D, hD, -, h1, h2⟩ := key_G m b hb0 hb1 G.1 F.1 G.2.1 F.2.1 (az G) (az F) x y hx hy hxy
    rcases hD with hD | hD
    · exact Or.inl ((mk_eq_iff _ F G).mpr (h1 hD))
    · exact Or.inr ((mk_eq_iff _ F (tildeF hpos G)).mpr (h2 hD))
  · intro F
    show ClassGroup.mk0 ⟨(tilde F.1).formIdeal m (tildeF hpos F).2.1, _⟩
      = ClassGroup.mk0 ⟨F.1.formIdeal m F.2.1, _⟩
    refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    show Ideal.span {1} * (tilde F.1).formIdeal m (tildeF hpos F).2.1
      = Ideal.span {1} * F.1.formIdeal m F.2.1
    exact congrArg _ (formIdeal_tilde m F.1 F.2.1 _)

/-- With a unit of norm `-1`, form classes and ideal classes are equinumerous. -/
theorem card_of_unit (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hpos : 0 < quadDisc m)
    (hu : ∃ u : (𝓞 𝓚)ˣ, Algebra.norm ℤ (u : 𝓞 𝓚) = -1) :
    formClassNumber (quadDisc m) = classNumber 𝓚 := by
  classical
  obtain ⟨Φ, hsurj, hfib, -⟩ := forms_setup m hm hm0 hm1 hpos
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨u, hu⟩ := hu
  have hinj : Function.Injective Φ := by
    rintro ⟨F⟩ ⟨G⟩ h
    rcases hfib F G h with h1 | h1
    · exact h1
    · rw [h1]
      symm
      exact (mk_eq_iff _ G (tildeF hpos G)).mpr
        (equiv_tilde_of_unit m b hb0 hb1 G.1 G.2.1 (a_ne_zero m hm hm0 hm1 G.1 G.2.1) u hu)
  unfold formClassNumber
  rw [Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card]
  rfl

/-- Without a unit of norm `-1`, there are twice as many form classes as ideal classes. -/
theorem card_of_no_unit (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hpos : 0 < quadDisc m)
    (hno : ¬ ∃ u : (𝓞 𝓚)ˣ, Algebra.norm ℤ (u : 𝓞 𝓚) = -1) :
    formClassNumber (quadDisc m) = 2 * classNumber 𝓚 := by
  classical
  obtain ⟨Φ, hsurj, hfib, htl⟩ := forms_setup m hm hm0 hm1 hpos
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨s, n, hb0', hω, -, -⟩ := omega_rel m b hb0 hb1
  have hne : ∀ F : FormsOfDisc (quadDisc m),
      (Quot.mk _ F : FQ (quadDisc m)) ≠ Quot.mk _ (tildeF hpos F) := by
    intro F h
    exact hno (exists_unit_of_equiv_tilde m b hb0' s n hω F.1 F.2.1
      (a_ne_zero m hm hm0 hm1 F.1 F.2.1) ((mk_eq_iff _ F (tildeF hpos F)).mp h))
  have hσ : ∀ c, Φ (Function.surjInv hsurj c) = c := Function.surjInv_eq hsurj
  let Ψ : ClassGroup (𝓞 𝓚) × Bool → FQ (quadDisc m) := fun cb =>
    if cb.2 then Quot.mk _ (tildeF hpos (Function.surjInv hsurj cb.1).out)
    else Function.surjInv hsurj cb.1
  have hΦΨ : ∀ c bb, Φ (Ψ (c, bb)) = c := by
    intro c bb
    cases bb
    · exact hσ c
    · show Φ (Quot.mk _ (tildeF hpos (Function.surjInv hsurj c).out)) = c
      rw [htl, Quot.out_eq, hσ]
  have hinj : Function.Injective Ψ := by
    rintro ⟨c, bb⟩ ⟨c', bb'⟩ h
    have hc : c = c' := by rw [← hΦΨ c bb, h, hΦΨ]
    subst hc
    cases bb <;> cases bb'
    · rfl
    · exfalso
      apply hne (Function.surjInv hsurj c).out
      rw [Quot.out_eq]
      exact h
    · exfalso
      apply hne (Function.surjInv hsurj c).out
      rw [Quot.out_eq]
      exact h.symm
    · rfl
  have hsur : Function.Surjective Ψ := by
    rintro ⟨G⟩
    have h1 : Φ (Quot.mk _ G)
        = Φ (Quot.mk _ (Function.surjInv hsurj (Φ (Quot.mk _ G))).out) := by
      rw [Quot.out_eq, hσ]
    rcases hfib G _ h1 with h | h
    · refine ⟨(Φ (Quot.mk _ G), false), ?_⟩
      show Function.surjInv hsurj (Φ (Quot.mk _ G)) = _
      exact (Quot.out_eq _).symm.trans h.symm
    · exact ⟨(Φ (Quot.mk _ G), true), h.symm⟩
  unfold formClassNumber
  rw [← Nat.card_congr (Equiv.ofBijective Ψ ⟨hinj, hsur⟩), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  rfl


end


/-- The defining properties of the minimal solution `(pellT, pellU)` of `t² - d u² = 4`. -/
theorem pell_spec (d : ℤ) (hd : IsFundamentalDiscriminant d) (hpos : 0 < d) :
    0 < pellT d ∧ 0 < pellU d ∧ (pellT d : ℤ) ^ 2 - d * (pellU d : ℤ) ^ 2 = 4 ∧
    ∀ t u : ℕ, 0 < t → 0 < u → (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4 → pellU d ≤ u := by
  obtain ⟨t, u, ht, hu, htu⟩ := pell_four_solvable d hd hpos
  have hU : pellU d ∈ {u : ℕ | 0 < u ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - d * (u : ℤ) ^ 2 = 4} :=
    Nat.sInf_mem ⟨u, hu, t, ht, htu⟩
  obtain ⟨hU0, t', ht', htU⟩ := hU
  have hT : pellT d ∈ {t : ℕ | 0 < t ∧ (t : ℤ) ^ 2 - d * (pellU d : ℤ) ^ 2 = 4} :=
    Nat.sInf_mem ⟨t', ht', htU⟩
  exact ⟨hT.1, hU0, hT.2, fun t u ht hu h => Nat.sInf_le ⟨hu, t, ht, h⟩⟩

theorem eps_facts (d : ℤ) (hd : IsFundamentalDiscriminant d) (hpos : 0 < d) :
    1 < pellEpsilon d ∧
      pellEpsilon d * (((pellT d : ℝ) - (pellU d : ℝ) * Real.sqrt d) / 2) = 1 := by
  obtain ⟨hT, hU, h, -⟩ := pell_spec d hd hpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hpos
  have hs : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hdR.le
  have hs0 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  have hR : (pellT d : ℝ) ^ 2 - d * (pellU d : ℝ) ^ 2 = 4 := by exact_mod_cast h
  have hT1 : (0 : ℝ) < pellT d := by exact_mod_cast hT
  have hU1 : (0 : ℝ) < pellU d := by exact_mod_cast hU
  constructor
  · unfold pellEpsilon
    have h2 : (2 : ℝ) < pellT d := by nlinarith [mul_pos hdR (mul_pos hU1 hU1)]
    nlinarith [mul_pos hU1 hs0]
  · unfold pellEpsilon
    linear_combination (1 / 4 : ℝ) * hR - (1 / 4 : ℝ) * (pellU d : ℝ) ^ 2 * hs

section
variable (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))]

local notation "𝓚" => AdjoinRoot (X ^ 2 - C (m : ℚ))

theorem finrank_model : Module.finrank ℚ 𝓚 = 2 := by
  have hne : (X ^ 2 - C (m : ℚ)) ≠ 0 := (Fact.out : Irreducible (X ^ 2 - C (m : ℚ))).ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

/-- A real embedding sends the Pell unit to `ε` or `ε⁻¹`. -/
theorem real_emb_E (hd : IsFundamentalDiscriminant (quadDisc m)) (hpos : 0 < quadDisc m)
    (ρ : 𝓚 →+* ℝ) :
    ρ (((pellT (quadDisc m) : 𝓚) + (pellU (quadDisc m) : 𝓚) * quadSqrtD m) / 2)
        = pellEpsilon (quadDisc m) ∨
      ρ (((pellT (quadDisc m) : 𝓚) + (pellU (quadDisc m) : 𝓚) * quadSqrtD m) / 2)
        = (pellEpsilon (quadDisc m))⁻¹ := by
  obtain ⟨hε1, hprod⟩ := eps_facts (quadDisc m) hd hpos
  have hdR : (0 : ℝ) < (quadDisc m : ℝ) := by exact_mod_cast hpos
  have hα : ρ (quadSqrtD m) ^ 2 = Real.sqrt (quadDisc m : ℝ) ^ 2 := by
    rw [← map_pow, quadSqrtD_sq, map_intCast, Real.sq_sqrt hdR.le]
  have hρ : ρ (((pellT (quadDisc m) : 𝓚) + (pellU (quadDisc m) : 𝓚) * quadSqrtD m) / 2)
      = ((pellT (quadDisc m) : ℝ) + (pellU (quadDisc m) : ℝ) * ρ (quadSqrtD m)) / 2 := by
    rw [map_div₀, map_add, map_mul, map_natCast, map_natCast, map_ofNat]
  rw [hρ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hα with h | h
  · left
    rw [h]
    rfl
  · right
    rw [h]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hprod]
    ring

theorem totallyReal (hmpos : 0 < m) : IsTotallyReal 𝓚 := by
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  have hr : (w.embedding (AdjoinRoot.root (X ^ 2 - C (m : ℚ)))) ^ 2 = (m : ℂ) := by
    rw [← map_pow, root_sq, map_intCast]
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos.le
  have hsq : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hmR]
    simp
  have hconj : (starRingEnd ℂ) (w.embedding (AdjoinRoot.root (X ^ 2 - C (m : ℚ))))
      = w.embedding (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans hsq.symm) with h | h <;> rw [h] <;> simp
  ext x
  · show (starRingEnd ℂ) (w.embedding (AdjoinRoot.of _ x)) = w.embedding (AdjoinRoot.of _ x)
    simp only [eq_ratCast, map_ratCast]
  · exact hconj

theorem rank_eq_one (hmpos : 0 < m) : Units.rank 𝓚 = 1 := by
  have := totallyReal m hmpos
  have h1 : nrRealPlaces 𝓚 = Module.finrank ℚ 𝓚 := (IsTotallyReal.finrank 𝓚).symm
  rw [Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero,
    h1, finrank_model]

/-- The regulator of a real quadratic field in terms of a fundamental unit. -/
theorem regulator_eq (hmpos : 0 < m) (η : (𝓞 𝓚)ˣ)
    (hη : ∀ v : (𝓞 𝓚)ˣ, ∃ n : ℤ, v = η ^ n ∨ v = -η ^ n) :
    ∃ w : InfinitePlace 𝓚, regulator 𝓚 = |Real.log (w ((η : 𝓞 𝓚) : 𝓚))| := by
  classical
  have htr := totallyReal m hmpos
  have hrank := rank_eq_one m hmpos
  let u : Fin (Units.rank 𝓚) → (𝓞 𝓚)ˣ := fun _ => η
  have htop : Subgroup.closure (Set.range u) ⊔ torsion 𝓚 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hηmem : η ∈ Subgroup.closure (Set.range u) :=
      Subgroup.subset_closure ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨n, h | h⟩ := hη v
    · rw [h]
      exact Subgroup.mem_sup_left (Subgroup.zpow_mem _ hηmem n)
    · rw [h, show -η ^ n = η ^ n * (-1) by simp]
      exact Subgroup.mul_mem_sup (Subgroup.zpow_mem _ hηmem n) neg_one_mem_torsion
  have hreg : regOfFamily u = regulator 𝓚 := by
    have h := regOfFamily_div_regulator u
    rw [htop, Subgroup.index_top, Nat.cast_one] at h
    exact (div_eq_one_iff_eq (regulator_ne_zero 𝓚)).mp h
  let w' : InfinitePlace 𝓚 := Classical.arbitrary _
  have hcard : Fintype.card {w : InfinitePlace 𝓚 // w ≠ w'} = Units.rank 𝓚 := by
    show Fintype.card {w : InfinitePlace 𝓚 // ¬ (w = w')} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rfl
  let e : {w : InfinitePlace 𝓚 // w ≠ w'} ≃ Fin (Units.rank 𝓚) := Fintype.equivFinOfCardEq hcard
  have hdet := regOfFamily_eq_det u w' e
  have hsubF : Subsingleton (Fin (Units.rank 𝓚)) := by rw [hrank]; infer_instance
  have hsub : Subsingleton {w : InfinitePlace 𝓚 // w ≠ w'} := e.subsingleton
  let k : {w : InfinitePlace 𝓚 // w ≠ w'} := e.symm ⟨0, by omega⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ k] at hdet
  refine ⟨k.1, ?_⟩
  rw [← hreg, hdet, Matrix.of_apply, IsTotallyReal.mult_eq, Nat.cast_one, one_mul]

theorem repr_zero (b : Module.Basis (Fin 2) ℤ (𝓞 𝓚)) (u v : ℤ) (h : u • b 0 + v • b 1 = 0) :
    u = 0 ∧ v = 0 := by
  have h2 := congrArg b.repr h
  have c1 := DFunLike.congr_fun h2 1
  have c0 := DFunLike.congr_fun h2 0
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, map_zero, Finsupp.zero_apply] at c0 c1
  simp at c0 c1
  exact ⟨c0, c1⟩

/-- Either there is a unit of norm `-1` and the regulator is `log ε / 2`, or there is none
and the regulator is `log ε`. -/
theorem unit_dichotomy (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (hd : IsFundamentalDiscriminant (quadDisc m)) (hpos : 0 < quadDisc m) :
    ((∃ u : (𝓞 𝓚)ˣ, Algebra.norm ℤ (u : 𝓞 𝓚) = -1) ∧
        regulator 𝓚 = Real.log (pellEpsilon (quadDisc m)) / 2) ∨
    ((¬ ∃ u : (𝓞 𝓚)ˣ, Algebra.norm ℤ (u : 𝓞 𝓚) = -1) ∧
        regulator 𝓚 = Real.log (pellEpsilon (quadDisc m))) := by
  classical
  have hmpos : 0 < m := by
    unfold quadDisc at hpos
    split_ifs at hpos <;> omega
  obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis m hm hm0 hm1
  obtain ⟨s, n, hb0', hω, hD, hS⟩ := omega_rel m b hb0 hb1
  obtain ⟨hTpos, hUpos, hpell, hmin⟩ := pell_spec (quadDisc m) hd hpos
  obtain ⟨hε1, hprod⟩ := eps_facts (quadDisc m) hd hpos
  obtain ⟨η, hη, hE⟩ := pellEpsilon_fundamental_unit_or_square (quadDisc m) hd hpos 𝓚
    (finrank_model m) (quadSqrtD m) (quadSqrtD_sq m)
  have htr := totallyReal m hmpos
  obtain ⟨w, hw⟩ := regulator_eq m hmpos η hη
  set T : ℕ := pellT (quadDisc m) with hTdef
  set U : ℕ := pellU (quadDisc m) with hUdef
  set ε : ℝ := pellEpsilon (quadDisc m) with hεdef
  have hL : 0 < Real.log ε := Real.log_pos hε1
  -- the place `w` on the Pell unit
  have hwE : |Real.log (w (((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2))| = Real.log ε := by
    rw [← norm_embedding_of_isReal (htr.isReal w), Real.norm_eq_abs]
    rcases real_emb_E m hd hpos (embedding_of_isReal (htr.isReal w)) with h | h
    · rw [h, abs_of_pos (by linarith : (0 : ℝ) < ε), abs_of_pos hL]
    · rw [h, abs_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < ε)), Real.log_inv, abs_neg,
        abs_of_pos hL]
  -- coordinates of `η`
  set x : ℤ := b.repr (η : 𝓞 𝓚) 0 with hx
  set y : ℤ := b.repr (η : 𝓞 𝓚) 1 with hy
  have hηxy : (η : 𝓞 𝓚) = x • b 0 + y • b 1 := by
    have h1 := b.sum_repr (η : 𝓞 𝓚)
    rw [Fin.sum_univ_two] at h1
    exact h1.symm
  have hη' : (η : 𝓞 𝓚) = (x : 𝓞 𝓚) + (y : 𝓞 𝓚) * b 1 := by
    conv_lhs => rw [hηxy, hb0']
    simp
  have hNη : Algebra.norm ℤ (η : 𝓞 𝓚) = x ^ 2 + s * x * y + n * y ^ 2 := by
    conv_lhs => rw [hηxy]
    exact norm_coord m b hb0' s n hω x y
  have hNunit : Algebra.norm ℤ (η : 𝓞 𝓚) = 1 ∨ Algebra.norm ℤ (η : 𝓞 𝓚) = -1 :=
    Int.isUnit_iff.mp (η.isUnit.map (Algebra.norm ℤ))
  -- if `η` is the Pell unit, its norm is `1`
  have claim1 : ((η : 𝓞 𝓚) : 𝓚) = ((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2 →
      Algebra.norm ℤ (η : 𝓞 𝓚) = 1 := by
    intro h
    have eq2 : 2 * (η : 𝓞 𝓚) = (((T : ℤ) - s * U : ℤ) : 𝓞 𝓚) + ((2 * (U : ℤ) : ℤ) : 𝓞 𝓚) * b 1 := by
      have hK2 : (2 : 𝓚) * ((η : 𝓞 𝓚) : 𝓚)
          = (((T : ℤ) - s * U : ℤ) : 𝓚) + ((2 * (U : ℤ) : ℤ) : 𝓚) * ((b 1 : 𝓞 𝓚) : 𝓚) := by
        rw [h, hS]
        push_cast
        ring
      apply RingOfIntegers.ext
      simp only [map_mul, map_add, map_intCast, map_ofNat]
      exact hK2
    have h0 : (2 * x - ((T : ℤ) - s * U)) • b 0 + (2 * y - 2 * (U : ℤ)) • b 1 = 0 := by
      rw [hb0']
      simp only [zsmul_eq_mul]
      push_cast
      push_cast at eq2
      linear_combination eq2 - 2 * hη'
    obtain ⟨c0, c1⟩ := repr_zero m b _ _ h0
    have hyU : y = U := by linarith
    have hDz : quadDisc m - (s ^ 2 - 4 * n) = 0 := by rw [hD]; ring
    have h4 : 4 * Algebra.norm ℤ (η : 𝓞 𝓚) = 4 := by
      rw [hNη, hyU]
      linear_combination (2 * x + s * U + T) * c0 + hpell + (U : ℤ) ^ 2 * hDz
    linarith
  -- a unit of norm `1` cannot be a square root of the Pell unit
  have claim2 : ((η : 𝓞 𝓚) : 𝓚) ^ 2 = ((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2 →
      Algebra.norm ℤ (η : 𝓞 𝓚) = 1 → False := by
    intro h hN
    have eq2 : 2 * (η : 𝓞 𝓚) ^ 2
        = (((T : ℤ) - s * U : ℤ) : 𝓞 𝓚) + ((2 * (U : ℤ) : ℤ) : 𝓞 𝓚) * b 1 := by
      have hK2 : (2 : 𝓚) * ((η : 𝓞 𝓚) : 𝓚) ^ 2
          = (((T : ℤ) - s * U : ℤ) : 𝓚) + ((2 * (U : ℤ) : ℤ) : 𝓚) * ((b 1 : 𝓞 𝓚) : 𝓚) := by
        rw [h, hS]
        push_cast
        ring
      apply RingOfIntegers.ext
      simp only [map_mul, map_add, map_intCast, map_ofNat, map_pow]
      exact hK2
    have h0 : (2 * (x ^ 2 - n * y ^ 2) - ((T : ℤ) - s * U)) • b 0
        + (2 * (2 * x * y + s * y ^ 2) - 2 * (U : ℤ)) • b 1 = 0 := by
      rw [hb0']
      simp only [zsmul_eq_mul]
      push_cast
      push_cast at eq2
      linear_combination eq2 - 2 * ((η : 𝓞 𝓚) + x + y * b 1) * hη' - 2 * (y : 𝓞 𝓚) ^ 2 * hω
    obtain ⟨-, c1⟩ := repr_zero m b _ _ h0
    set t' : ℤ := 2 * x + s * y with ht'
    have hprod' : t' * y = U := by rw [ht']; linarith
    have hDz : quadDisc m - (s ^ 2 - 4 * n) = 0 := by rw [hD]; ring
    have hpell' : t' ^ 2 - quadDisc m * y ^ 2 = 4 := by
      rw [hNη] at hN
      rw [ht']
      linear_combination 4 * hN - y ^ 2 * hDz
    have hUZ : (0 : ℤ) < U := by exact_mod_cast hUpos
    have hy0 : y ≠ 0 := by
      intro hy0'
      rw [hy0', mul_zero] at hprod'
      omega
    have ht0 : t' ≠ 0 := by
      intro h0'
      rw [h0', zero_mul] at hprod'
      omega
    have hminZ : (U : ℤ) ≤ |y| := by
      have h1 := hmin t'.natAbs y.natAbs (Int.natAbs_pos.mpr ht0) (Int.natAbs_pos.mpr hy0)
        (by rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]; exact hpell')
      have h2 : ((pellU (quadDisc m) : ℕ) : ℤ) ≤ ((y.natAbs : ℕ) : ℤ) := by exact_mod_cast h1
      rwa [Int.natCast_natAbs] at h2
    have habs : |t'| * |y| = U := by rw [← abs_mul, hprod', abs_of_pos hUZ]
    have hypos : 0 < |y| := abs_pos.mpr hy0
    have ht1 : |t'| ≤ 1 := by
      by_contra hc
      have : 2 ≤ |t'| := by omega
      nlinarith
    have ht2 : t' ^ 2 ≤ 1 := by
      have := abs_le.mp ht1
      nlinarith
    have := mul_nonneg hpos.le (sq_nonneg y)
    linarith
  rcases hNunit with hN1 | hNm1
  · right
    have hηE : ((η : 𝓞 𝓚) : 𝓚) = ((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2 := by
      rcases hE with h | h
      · exact h
      · exact absurd hN1 (fun hN => claim2 h hN)
    constructor
    · rintro ⟨v, hv⟩
      let φ : (𝓞 𝓚)ˣ →* ℤˣ := Units.map (Algebra.norm ℤ : 𝓞 𝓚 →* ℤ)
      have hφ : ∀ z : (𝓞 𝓚)ˣ, ((φ z : ℤˣ) : ℤ) = Algebra.norm ℤ (z : 𝓞 𝓚) := fun z => rfl
      have hφη : φ η = 1 := Units.ext (by rw [hφ, hN1]; rfl)
      have hφneg : φ (-1) = 1 := by
        apply Units.ext
        rw [hφ]
        have h1 := norm_intCast m b hb0' s n hω (-1)
        push_cast at h1
        rw [Units.val_neg, Units.val_one, h1]
        rfl
      have hφv : φ v = 1 := by
        obtain ⟨k, h | h⟩ := hη v
        · rw [h, map_zpow, hφη, one_zpow]
        · rw [h, show -η ^ k = (-1) * η ^ k by simp, map_mul, map_zpow, hφη, one_zpow, hφneg,
            one_mul]
      have h3 : Algebra.norm ℤ (v : 𝓞 𝓚) = 1 := by rw [← hφ, hφv]; rfl
      omega
    · rw [hw, hηE]
      exact hwE
  · left
    have hηE : ((η : 𝓞 𝓚) : 𝓚) ^ 2 = ((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2 := by
      rcases hE with h | h
      · have := claim1 h
        omega
      · exact h
    refine ⟨⟨η, hNm1⟩, ?_⟩
    rw [hw]
    have h2 : Real.log (w (((T : 𝓚) + (U : 𝓚) * quadSqrtD m) / 2))
        = 2 * Real.log (w ((η : 𝓞 𝓚) : 𝓚)) := by
      rw [← hηE, map_pow, Real.log_pow]
      norm_num
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hwE
    linarith

end

/-- A number field with a real place has exactly two roots of unity. -/
theorem torsionOrder_eq_two (K : Type*) [Field K] [NumberField K] (hr : nrRealPlaces K ≠ 0) :
    torsionOrder K = 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hwpos : 0 < torsionOrder K := torsionOrder_pos K
  have h2w : 2 ∣ torsionOrder K :=
    dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hle : torsionOrder K ≤ 2 := by
    by_contra hc
    exact hr (IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) hμ)
  obtain ⟨k, hk⟩ := h2w
  omega

/-- The residue of the Dedekind zeta function of a quadratic field of discriminant `d`. -/
theorem zeta_limit (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (d : ℤ) (hdK : discr K = d) [NeZero d.natAbs] (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
  subst hdK
  exact (quadratic_dedekindZeta_eq_zeta_mul_L K hK χ hχ).2

end ClassNumberFormula.AuxP


open ClassNumberFormula ClassNumberFormula.AuxP Polynomial in
theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (hpos : 0 < d) [NeZero d.natAbs] (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    (formClassNumber d : ℂ) =
      ((Real.sqrt d / Real.log (pellEpsilon d) : ℝ) : ℂ) * χ.LFunction 1 := by
  obtain ⟨m, hm, hm0, hm1, hdisc, -⟩ := fundamental_kernel d hd
  subst hdisc
  have hmpos : 0 < m := by
    unfold quadDisc at hpos
    split_ifs at hpos <;> omega
  have : Fact (Irreducible (X ^ 2 - C (m : ℚ))) :=
    ⟨irreducible_X_sq_sub_C_of_squarefree m hm hm0 hm1⟩
  have hK : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (m : ℚ))) = 2 := finrank_model m
  have hdK : discr (AdjoinRoot (X ^ 2 - C (m : ℚ))) = quadDisc m :=
    quadratic_adjoinRoot_discr m hm hm0 hm1
  obtain ⟨-, G, hGd, hG1, hGeq⟩ := class_number_formula (AdjoinRoot (X ^ 2 - C (m : ℚ)))
  have hT := zeta_limit (AdjoinRoot (X ^ 2 - C (m : ℚ))) hK (quadDisc m) hdK χ hχ
  have hlim : Tendsto (fun s : ℝ => G (s : ℂ)) (𝓝[>] 1) (𝓝 (G 1)) := by
    have h1 : Tendsto (fun s : ℝ => G (s : ℂ)) (𝓝 1) (𝓝 (G ((1 : ℝ) : ℂ))) :=
      (hGd.continuous.comp Complex.continuous_ofReal).tendsto 1
    rw [Complex.ofReal_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have heq : (fun s : ℝ => ((s : ℂ) - 1) * dedekindZeta (AdjoinRoot (X ^ 2 - C (m : ℚ))) s)
      =ᶠ[𝓝[>] 1] fun s : ℝ => G (s : ℂ) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hs1 : (1 : ℝ) < s := hs
    have hne : (s : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hs1.ne'
    show ((s : ℂ) - 1) * dedekindZeta (AdjoinRoot (X ^ 2 - C (m : ℚ))) s = G (s : ℂ)
    rw [hGeq s (by simpa using hs1)]
    field_simp
  have hGL : G 1 = χ.LFunction 1 := tendsto_nhds_unique (hlim.congr' heq.symm) hT
  have htr := totallyReal m hmpos
  have hr : nrRealPlaces (AdjoinRoot (X ^ 2 - C (m : ℚ))) = 2 := by
    rw [← IsTotallyReal.finrank, hK]
  have hc : nrComplexPlaces (AdjoinRoot (X ^ 2 - C (m : ℚ))) = 0 :=
    IsTotallyReal.nrComplexPlaces_eq_zero _
  have hw : torsionOrder (AdjoinRoot (X ^ 2 - C (m : ℚ))) = 2 :=
    torsionOrder_eq_two _ (by rw [hr]; norm_num)
  obtain ⟨hε1, -⟩ := eps_facts (quadDisc m) hd hpos
  have hL : 0 < Real.log (pellEpsilon (quadDisc m)) := Real.log_pos hε1
  have hdR : (0 : ℝ) < ((quadDisc m : ℤ) : ℝ) := by exact_mod_cast hpos
  have hsq : 0 < Real.sqrt ((quadDisc m : ℤ) : ℝ) := Real.sqrt_pos.mpr hdR
  rw [← hGL, hG1, hr, hc, hw, hdK, abs_of_pos hdR]
  rcases unit_dichotomy m hm hm0 hm1 hd hpos with ⟨hu, hreg⟩ | ⟨hno, hreg⟩
  · rw [card_of_unit m hm hm0 hm1 hpos hu, hreg, ← Complex.ofReal_mul, ← Complex.ofReal_natCast]
    congr 1
    push_cast
    field_simp
  · rw [card_of_no_unit m hm hm0 hm1 hpos hno, hreg, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast]
    congr 1
    push_cast
    field_simp
