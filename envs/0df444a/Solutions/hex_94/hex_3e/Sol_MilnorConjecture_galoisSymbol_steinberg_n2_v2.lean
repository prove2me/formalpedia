-- Prove2me | solution 1 for MilnorConjecture.galoisSymbol_steinberg_n2_v2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:53:23.601128+00:00
-- url     : https://prove2.me/submissions/de95f6a3-383f-41be-8527-e72fb1fc6948

import Mathlib
import Definitions.hex_fa.hex_ef.Def_MilnorConjecture_MilnorK
import Definitions.hex_b1.hex_55.Def_MilnorConjecture_GaloisSymbol

open MilnorConjecture

namespace P2M_943e1bde

open CategoryTheory

universe u

section General

variable {k G M : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [AddCommGroup M] [Module k M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul k M] [IsTopologicalRing k]

/-- The class of a homogeneous cocycle which is the coboundary of an invariant cochain vanishes. -/
lemma classOf_coboundary_eq_zero (m : ℕ) (B : C(Fin (m + 1) → G, M))
    (hBinv : ∀ (g : G) (v : Fin (m + 1) → G), B (fun i ↦ g * v i) = B v)
    (F : C(Fin (m + 1 + 1) → G, M))
    (hinv : ∀ (g : G) (v : Fin (m + 1 + 1) → G), F (fun i ↦ g * v i) = F v)
    (hcoc : coboundary (m + 1 + 1) F = 0) (hF : coboundary (m + 1) B = F) :
    classOf k (m + 1) F hinv hcoc = 0 := by
  unfold classOf
  extract_lets σ ι hd hσ
  let τ : (trivialRep k G M).homogeneousCochains.X m :=
    ⟨curryN k G M (m + 1) B, curryN_mem_invariants B hBinv⟩
  let x : TopModuleCat.of k k ⟶ (trivialRep k G M).homogeneousCochains.X m :=
    TopModuleCat.ofHom (ContinuousLinearMap.toSpanSingleton k τ)
  have hx : ι = x ≫ (trivialRep k G M).homogeneousCochains.d m (m + 1) := by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext_ring
    rw [ConcreteCategory.comp_apply]
    have h1 : ι 1 = σ := one_smul k σ
    have h2 : x 1 = τ := one_smul k τ
    rw [h1, h2]
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply]
    change curryN k G M (m + 1 + 1) F =
      ((trivialRep k G M).d (m + 1)).hom (curryN k G M (m + 1) B)
    rw [d_curryN, hF]
  rw [← ContinuousLinearMap.comp_apply, ← TopModuleCat.hom_comp,
    HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary _ _ _ _ x hx]
  rfl

end General

open Classical in
/-- `dfun γ γ' x = 0` iff `x ∈ {γ, γ'}`. -/
noncomputable def dfun {K : Type*} (γ γ' x : K) : ZMod 2 := if x = γ ∨ x = γ' then 0 else 1

lemma neg_ne_self_of {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {z : K} (hz : z ≠ 0) :
    -z ≠ z := by
  intro h
  apply hz
  have : (2 : K) * z = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left h2

section Galois

variable {F : Type} [Field F] [NeZero (2 : F)]

lemma two_ne_zero_sep : (2 : SeparableClosure F) ≠ 0 := by
  have := NeZero.ne ((2 : ℕ) : SeparableClosure F)
  exact_mod_cast this

/-- With `γ² = 1 - √b`, `γ'² = 1 + √b` and `a + b = 1`, the function
`c(σ) = [σγ ∉ {γ, γ'}]` satisfies `c(στ) = c(σ) + c(τ) + χ_a(σ) χ_b(τ)`. -/
lemma key_identity (a b : Fˣ) (hab : (a : F) + (b : F) = 1)
    (γ γ' : SeparableClosure F) (hγ : γ ^ 2 = 1 - sqrtSep b) (hγ' : γ' ^ 2 = 1 + sqrtSep b)
    (σ τ : AbsGal F) :
    dfun γ γ' ((σ * τ) γ) =
      dfun γ γ' (σ γ) + dfun γ γ' (τ γ) + kummerCharFun a σ * kummerCharFun b τ := by
  have h2 : (2 : SeparableClosure F) ≠ 0 := two_ne_zero_sep
  have hβ : sqrtSep b ^ 2 = algebraMap F (SeparableClosure F) b := sqrtSep_sq b
  have hα : sqrtSep a ^ 2 = algebraMap F (SeparableClosure F) a := sqrtSep_sq a
  have hsum : algebraMap F (SeparableClosure F) a + algebraMap F (SeparableClosure F) b = 1 := by
    rw [← map_add, hab, map_one]
  have ha0 : algebraMap F (SeparableClosure F) a ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hβne : -sqrtSep b ≠ sqrtSep b := neg_sqrtSep_ne b
  have hprod : (γ * γ') ^ 2 = sqrtSep a ^ 2 := by
    rw [hα]
    linear_combination γ' ^ 2 * hγ + (1 - sqrtSep b) * hγ' - hβ - hsum
  have hδ : γ * γ' = sqrtSep a ∨ γ * γ' = -sqrtSep a := sq_eq_sq_iff_eq_or_eq_neg.mp hprod
  have hδ0 : γ * γ' ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, hα, eq_comm] at hprod
    exact ha0 hprod
  have hγ0 : γ ≠ 0 := left_ne_zero_of_mul hδ0
  have hγ'0 : γ' ≠ 0 := right_ne_zero_of_mul hδ0
  have n1 : -γ ≠ γ := neg_ne_self_of h2 hγ0
  have n2 : -γ' ≠ γ' := neg_ne_self_of h2 hγ'0
  have n3 : -γ ≠ γ' := by
    intro h
    apply hβne
    rw [← h] at hγ'
    linear_combination hγ' - hγ
  have n4 : -γ' ≠ γ := by
    intro h
    apply hβne
    rw [← h] at hγ
    linear_combination hγ' - hγ
  have n5 : γ' ≠ γ := by
    intro h
    apply hβne
    rw [h] at hγ'
    linear_combination hγ' - hγ
  have n6 : -(γ * γ') ≠ γ * γ' := neg_ne_self_of h2 hδ0
  have n7 : γ * γ' ≠ -(γ * γ') := fun h => n6 h.symm
  have hA : ∀ σ : AbsGal F, (kummerCharFun a σ = 0 ∧ σ γ * σ γ' = γ * γ') ∨
      (kummerCharFun a σ = 1 ∧ σ γ * σ γ' = -(γ * γ')) := by
    intro σ
    have hm : σ γ * σ γ' = σ (γ * γ') := (map_mul σ γ γ').symm
    have hneα := neg_sqrtSep_ne a
    rcases hδ with hδ | hδ <;> rcases apply_sqrtSep a σ with hσα | hσα
    · exact Or.inl ⟨by simp [kummerCharFun, hσα], by rw [hm, hδ, hσα]⟩
    · exact Or.inr ⟨by simp [kummerCharFun, hσα, hneα], by rw [hm, hδ, hσα]⟩
    · exact Or.inl ⟨by simp [kummerCharFun, hσα], by rw [hm, hδ, map_neg, hσα]⟩
    · exact Or.inr ⟨by simp [kummerCharFun, hσα, hneα], by rw [hm, hδ, map_neg, hσα]⟩
  have hB : ∀ σ : AbsGal F,
      (kummerCharFun b σ = 0 ∧ (σ γ = γ ∨ σ γ = -γ) ∧ (σ γ' = γ' ∨ σ γ' = -γ')) ∨
      (kummerCharFun b σ = 1 ∧ (σ γ = γ' ∨ σ γ = -γ') ∧ (σ γ' = γ ∨ σ γ' = -γ)) := by
    intro σ
    have e1 : (σ γ) ^ 2 = 1 - σ (sqrtSep b) := by rw [← map_pow, hγ, map_sub, map_one]
    have e2 : (σ γ') ^ 2 = 1 + σ (sqrtSep b) := by rw [← map_pow, hγ', map_add, map_one]
    rcases apply_sqrtSep b σ with hσβ | hσβ
    · refine Or.inl ⟨by simp [kummerCharFun, hσβ], ?_, ?_⟩
      · apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [e1, hσβ, hγ]
      · apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [e2, hσβ, hγ']
    · refine Or.inr ⟨by simp [kummerCharFun, hσβ, hβne], ?_, ?_⟩
      · apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [e1, hσβ, hγ', sub_neg_eq_add]
      · apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [e2, hσβ, hγ, ← sub_eq_add_neg]
  have L1 : ∀ σ : AbsGal F, dfun γ γ' (-(σ γ)) = dfun γ γ' (σ γ) + 1 ∧
      dfun γ γ' (-(σ γ')) = dfun γ γ' (σ γ') + 1 := by
    intro σ
    rcases hB σ with ⟨-, hx | hx, hy | hy⟩ | ⟨-, hx | hx, hy | hy⟩ <;>
      rw [hx, hy] <;> simp [dfun, n1, n2, n3, n4, n5] <;> decide
  have L2 : ∀ σ : AbsGal F, dfun γ γ' (σ γ') = dfun γ γ' (σ γ) + kummerCharFun a σ := by
    intro σ
    rcases hA σ with ⟨hχ, hrel⟩ | ⟨hχ, hrel⟩ <;>
    rcases hB σ with ⟨-, hx | hx, hy | hy⟩ | ⟨-, hx | hx, hy | hy⟩ <;>
    rw [hx, hy] at hrel <;> rw [hx, hy, hχ] <;>
    simp [dfun, n1, n2, n3, n4, n5, n6, n7, mul_comm γ' γ] at hrel ⊢ <;> decide
  have e1 : dfun γ γ' γ = 0 := by simp [dfun]
  have e2 : dfun γ γ' (-γ) = 1 := by simp [dfun, n1, n3]
  have e3 : dfun γ γ' γ' = 0 := by simp [dfun]
  have e4 : dfun γ γ' (-γ') = 1 := by simp [dfun, n2, n4]
  rw [AlgEquiv.mul_apply]
  rcases hB τ with ⟨hχb, hx | hx, -⟩ | ⟨hχb, hx | hx, -⟩ <;> rw [hx, hχb]
  · rw [e1]; ring
  · rw [map_neg, (L1 σ).1, e2]; ring
  · rw [L2 σ, e3]; ring
  · rw [map_neg, (L1 σ).2, L2 σ, e4]; ring

omit [NeZero (2 : F)] in
/-- `σ ↦ dfun γ γ' (σ γ)` is locally constant, hence continuous. -/
lemma continuous_cfun (γ γ' : SeparableClosure F) :
    Continuous (fun σ : AbsGal F => dfun γ γ' (σ γ)) := by
  let S := MulAction.stabilizer (AbsGal F) γ
  have hS : ∀ σ : AbsGal F, σ ∈ S ↔ σ γ = γ := fun σ ↦ Iff.rfl
  let E := IntermediateField.adjoin F {γ}
  have : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral γ)
  have hle : E.fixingSubgroup ≤ S := fun σ hσ ↦
    (hS σ).mpr ((IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ _
      (IntermediateField.mem_adjoin_simple_self F _))
  have hopen : IsOpen (S : Set (AbsGal F)) := Subgroup.isOpen_mono hle E.fixingSubgroup_isOpen
  rw [continuous_iff_continuousAt]
  intro σ
  apply tendsto_nhds_of_eventually_eq
  have hmem : {τ : AbsGal F | σ⁻¹ * τ ∈ S} ∈ nhds σ := by
    apply IsOpen.mem_nhds
    · exact hopen.preimage (continuous_const.mul continuous_id)
    · show σ⁻¹ * σ ∈ S
      rw [inv_mul_cancel]; exact S.one_mem
  filter_upwards [hmem] with τ hτ
  have h1 : (σ⁻¹ * τ) γ = γ := (hS _).mp hτ
  have h2 : τ γ = σ γ := by
    calc τ γ = (σ * (σ⁻¹ * τ)) γ := by rw [mul_inv_cancel_left]
      _ = σ ((σ⁻¹ * τ) γ) := AlgEquiv.mul_apply _ _ _
      _ = σ γ := by rw [h1]
  simp only [h2]

/-- If `χ_{a₀} ∪ χ_{a₁}` is the coboundary of a continuous `c`, i.e.
`c(στ) = c(σ) + c(τ) + χ_{a₀}(σ) χ_{a₁}(τ)`, then the Galois symbol vanishes. -/
lemma galoisSymbol_eq_zero_of_cochain (a : Fin 2 → Fˣ) (c : AbsGal F → ZMod 2)
    (hcont : Continuous c)
    (hkey : ∀ σ τ : AbsGal F,
      c (σ * τ) = c σ + c τ + kummerCharFun (a 0) σ * kummerCharFun (a 1) τ) :
    galoisSymbol a = 0 := by
  let B : C(Fin 2 → AbsGal F, ZMod 2) := ⟨fun x => c ((x 0)⁻¹ * x 1), hcont.comp (by fun_prop)⟩
  have hBinv : ∀ (g : AbsGal F) (v : Fin 2 → AbsGal F), B (fun i ↦ g * v i) = B v := by
    intro g v
    show c ((g * v 0)⁻¹ * (g * v 1)) = c ((v 0)⁻¹ * v 1)
    congr 1
    group
  have hcob : coboundary 2 B = symbolCochain a := by
    ext y
    rw [coboundary_apply, Fin.sum_univ_three]
    simp only [symbolCochain, prodCochain, kummerChar, ContinuousMap.coe_mk, Fin.prod_univ_two]
    have b0 : B (y ∘ Fin.succAbove 0) = c ((y 1)⁻¹ * y 2) := rfl
    have b1 : B (y ∘ Fin.succAbove 1) = c ((y 0)⁻¹ * y 2) := rfl
    have b2 : B (y ∘ Fin.succAbove 2) = c ((y 0)⁻¹ * y 1) := rfl
    have s0 : ∀ x : ZMod 2, ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) • x = x := by decide
    have s1 : ∀ x : ZMod 2, ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) • x = x := by decide
    have s2 : ∀ x : ZMod 2, ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) • x = x := by decide
    rw [b0, b1, b2, s0, s1, s2]
    have r1 : y (Fin.succ 0) = y 1 := rfl
    have r2 : y (Fin.castSucc 0) = y 0 := rfl
    have r3 : y (Fin.succ 1) = y 2 := rfl
    have r4 : y (Fin.castSucc 1) = y 1 := rfl
    rw [r1, r2, r3, r4]
    have k := hkey ((y 0)⁻¹ * y 1) ((y 1)⁻¹ * y 2)
    have hy : (y 0)⁻¹ * y 1 * ((y 1)⁻¹ * y 2) = (y 0)⁻¹ * y 2 := by group
    have ha := kummerCharFun_mul (a 0) (y 0) ((y 0)⁻¹ * y 1)
    have hb := kummerCharFun_mul (a 1) (y 1) ((y 1)⁻¹ * y 2)
    rw [mul_inv_cancel_left] at ha hb
    rw [hy] at k
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination k + (c ((y 1)⁻¹ * y 2) + c ((y 0)⁻¹ * y 1)) * two
      - (kummerCharFun (a 1) (y 2) - kummerCharFun (a 1) (y 1)) * ha
      - kummerCharFun (a 0) ((y 0)⁻¹ * y 1) * hb
  exact classOf_coboundary_eq_zero 1 B hBinv (symbolCochain a) _ _ hcob

end Galois

end P2M_943e1bde

theorem solution (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin 2 → Fˣ) (h : (a 0 : F) + (a 1 : F) = 1) :
    galoisSymbol a = 0 := by
  obtain ⟨γ, hγ⟩ := IsSepClosed.exists_pow_nat_eq (1 - sqrtSep (a 1) : SeparableClosure F) 2
  obtain ⟨γ', hγ'⟩ := IsSepClosed.exists_pow_nat_eq (1 + sqrtSep (a 1) : SeparableClosure F) 2
  exact P2M_943e1bde.galoisSymbol_eq_zero_of_cochain a
    (fun σ => P2M_943e1bde.dfun γ γ' (σ γ)) (P2M_943e1bde.continuous_cfun γ γ')
    (fun σ τ => P2M_943e1bde.key_identity (a 0) (a 1) h γ γ' hγ hγ' σ τ)
