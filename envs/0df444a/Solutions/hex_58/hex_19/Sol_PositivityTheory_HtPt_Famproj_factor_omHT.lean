-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.factor_omHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:41:57.071246+00:00
-- url     : https://prove2.me/submissions/e74ae320-166a-4a8a-acb7-74f144ebf4cf

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_45.hex_5f.Thm_P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
noncomputable section
namespace PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
section Sub
variable {A Ω V : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup V] [Module Ω V] [Module A V]
  [IsScalarTower A Ω V]
end Sub
section Chart
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)
private theorem integralBasis_repr_eq_trace_mul_dualInt (z : E) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (integralBasis E).repr z k = Algebra.trace ℚ E (z * dualInt E k) := by
  classical
  have hd : ∀ i, Algebra.trace ℚ E (integralBasis E i * dualInt E k) = if i = k then 1 else 0 := by
    intro i
    have := (Algebra.traceForm ℚ E).apply_dualBasis_right (traceForm_nondegenerate ℚ E)
      (Algebra.traceForm_isSymm ℚ) (integralBasis E) i k
    simpa [dualInt, Algebra.traceForm_apply] using this
  conv_rhs => rw [← (integralBasis E).sum_repr z]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, hd, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
private theorem sum_dualInt_mul_integralBasis_eq_one : ∑ k, dualInt E k * integralBasis E k = 1 := by
  classical
  have key : ∀ y : E, Algebra.traceForm ℚ E (∑ k, dualInt E k * integralBasis E k - 1) y = 0 := by
    intro y
    rw [Algebra.traceForm_apply, sub_mul, one_mul, map_sub, Finset.sum_mul, map_sum,
      Algebra.trace_eq_matrix_trace (integralBasis E) y, Matrix.trace, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, integralBasis_repr_eq_trace_mul_dualInt]
    congr 1
    ring
  exact sub_eq_zero.mp ((traceForm_nondegenerate ℚ E).1 _ key)
private theorem coe_mul_dualInt_eq_sum (a : 𝓞 E) (j : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) :
    (a : E) * dualInt E j = ∑ l, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : E) *
      dualInt E l := by
  classical
  set db := (Algebra.traceForm ℚ E).dualBasis (traceForm_nondegenerate ℚ E) (integralBasis E)
  have hdb : ∀ l, dualInt E l = db l := fun l => rfl
  conv_lhs => rw [← db.sum_repr ((a : E) * dualInt E j)]
  apply Finset.sum_congr rfl
  intro l _
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, ← hdb]
  have ht : Algebra.trace ℚ E ((a : E) * dualInt E j * integralBasis E l) =
      ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : ℚ) := by
    rw [show (a : E) * dualInt E j * integralBasis E l = ((a : E) * integralBasis E l) * dualInt E j by ring,
      ← integralBasis_repr_eq_trace_mul_dualInt, integralBasis_apply, show (a : E) = algebraMap (𝓞 E) E a from rfl, ← map_mul,
      integralBasis_repr_apply]
    simp
  rw [ht, Algebra.smul_def]
  simp
private theorem rho_mul_eigProj' {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (ρ : 𝓞 E →+* Module.End K L) (σ : E →+* K) (a : 𝓞 E) :
    ρ a * eigProj ρ σ = σ (a : E) • eigProj ρ σ := by
  classical
  calc ρ a * eigProj ρ σ = ∑ l, σ (dualInt E l) • ρ (a * RingOfIntegers.basis E l) := by
        unfold eigProj
        rw [Finset.mul_sum]
        simp only [mul_smul_comm, map_mul]
    _ = ∑ l, σ (dualInt E l) • ∑ j, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : K) •
          ρ (RingOfIntegers.basis E j) := by
        apply Finset.sum_congr rfl
        intro l _
        conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr (a * RingOfIntegers.basis E l)]
        simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    _ = ∑ j, (∑ l, ((RingOfIntegers.basis E).repr (a * RingOfIntegers.basis E l) j : K) * σ (dualInt E l)) •
          ρ (RingOfIntegers.basis E j) := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm]
    _ = ∑ j, (σ (a : E) * σ (dualInt E j)) • ρ (RingOfIntegers.basis E j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← map_mul, coe_mul_dualInt_eq_sum, map_sum]
        simp only [map_mul, map_intCast]
    _ = σ (a : E) • eigProj ρ σ := by
        unfold eigProj
        rw [Finset.smul_sum]
        simp only [smul_smul]
private theorem eigProj_eq_self_of_eigenvector {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (ρ : 𝓞 E →+* Module.End K L) (σ : E →+* K) (x : L) (hx : ∀ a : 𝓞 E, ρ a x = σ (a : E) • x) :
    eigProj ρ σ x = x := by
  classical
  unfold eigProj
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hx, smul_smul]
  rw [← Finset.sum_smul]
  have h1 : ∑ k, σ (dualInt E k) * σ ((RingOfIntegers.basis E k : 𝓞 E) : E) = 1 := by
    rw [← map_one σ, ← sum_dualInt_mul_integralBasis_eq_one, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integralBasis_apply, map_mul]
  rw [h1, one_smul]
private theorem eigProj_idem {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (ρ : 𝓞 E →+* Module.End K L) (σ : E →+* K) (x : L) :
    eigProj ρ σ (eigProj ρ σ x) = eigProj ρ σ x := by
  apply eigProj_eq_self_of_eigenvector
  intro a
  rw [← Module.End.mul_apply, rho_mul_eigProj']
  rfl
end Chart
end PositivityTheory.HtPt.Famproj
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (m : Ideal A) [hm : m.IsPrime] (hp : (p : A) ∉ m) (σ : E →+* Ω) (t : A) (ht : t ∉ m)
    (hσ : ∀ k, algebraMap A Ω t * σ (dualInt E k) ∈ (algebraMap A Ω).range) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : D.omHT σ →ₗ[A] N) (g : N →ₗ[A] D.omHT σ) (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x := by
  classical
  obtain ⟨N', _, _, _, f', g', t', ht', hfg'⟩ := factor_om' D m hp
  have hst : ∀ (a : 𝓞 E), ∀ x ∈ D.om', D.ρΩ a x ∈ D.om' := by
    intro a x hx
    unfold HTChart.om' at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    clear hx
    rw [map_add]
    apply Submodule.add_mem
    · induction hy using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x', rfl⟩ := hw
        obtain ⟨y', hy', he⟩ := D.h_lin a x'
        have hrw : D.ρΩ a (D.h x') = D.h (a • x') - p ^ R • y' := by
          rw [he]
          abel
        rw [hrw]
        apply Submodule.sub_mem
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, rfl⟩)
        · apply Submodule.mem_sup_right
          refine ⟨y', hy', ?_⟩
          simp only [LinearMap.smul_apply, LinearMap.id_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      | zero => simp
      | add u v _ _ hu hv =>
        rw [map_add]
        exact Submodule.add_mem _ hu hv
      | smul c u _ hu =>
        rw [LinearMap.map_smul_of_tower]
        exact Submodule.smul_mem _ c hu
    · obtain ⟨z', hz', rfl⟩ := hz
      apply Submodule.mem_sup_right
      refine ⟨D.ρΩ a z', D.om_stable a z' hz', ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul_of_tower]
  have hP : ∀ x ∈ D.om', t • eigProj D.ρΩ σ x ∈ D.om' := by
    intro x hx
    unfold eigProj
    rw [LinearMap.sum_apply, Finset.smul_sum]
    apply Submodule.sum_mem
    intro k _
    obtain ⟨a, ha⟩ := hσ k
    rw [LinearMap.smul_apply, ← algebraMap_smul Ω t, smul_smul, ← ha, algebraMap_smul]
    exact Submodule.smul_mem _ a (hst _ x hx)
  have hmem : ∀ x : D.omHT σ, ∃ y ∈ D.om', eigProj D.ρΩ σ y = (x : V) := by
    rintro ⟨x, hx⟩
    simp only [HTChart.omHT, eigQuot, Submodule.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, rfl⟩
  have hf1 : ∀ x : D.omHT σ, (t • (D.omHT σ).subtype) x ∈ D.om' := by
    intro x
    obtain ⟨y, hy, hyx⟩ := hmem x
    rw [LinearMap.smul_apply, Submodule.subtype_apply, ← hyx]
    exact hP y hy
  have hg1 : ∀ y : D.om', (((eigProj D.ρΩ σ).restrictScalars A).comp D.om'.subtype) y ∈ D.omHT σ :=
    fun y => Submodule.mem_map_of_mem y.2
  refine ⟨N', inferInstance, inferInstance, inferInstance,
    f'.comp (LinearMap.codRestrict D.om' (t • (D.omHT σ).subtype) hf1),
    (LinearMap.codRestrict (D.omHT σ) (((eigProj D.ρΩ σ).restrictScalars A).comp D.om'.subtype) hg1).comp g',
    t' * t, fun h => ?_, fun x => ?_⟩
  · rcases hm.mem_or_mem h with h | h
    exacts [ht' h, ht h]
  · apply Subtype.ext
    obtain ⟨y, hy, hyx⟩ := hmem x
    have hx : eigProj D.ρΩ σ (x : V) = x := by
      rw [← hyx, eigProj_idem]
    simp only [LinearMap.comp_apply, hfg', map_smul, LinearMap.codRestrict_apply, Submodule.coe_smul,
      LinearMap.smul_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply,
      LinearMap.map_smul_of_tower, hx, mul_smul]
end PositivityTheory.HtPt.Famproj
