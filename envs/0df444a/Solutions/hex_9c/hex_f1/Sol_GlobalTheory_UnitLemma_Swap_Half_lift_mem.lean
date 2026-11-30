-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.Half.lift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:55:53.256248+00:00
-- url     : https://prove2.me/submissions/85c4671f-32b3-4cb2-b125-2b4ffd55a0e9

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_UnitLemma_Swap_stable_adjoin
import Theorems.hex_cc.hex_f1.Thm_GlobalTheory_UnitLemma_Swap_sigma_integral
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_UnitLemma_Swap_conj_mem
import Theorems.hex_64.hex_d8.Thm_GlobalTheory_UnitLemma_Swap_mem_range_iff
import Theorems.hex_15.hex_2f.Thm_GlobalTheory_UnitLemma_Swap_Half_exists_sec
import Theorems.hex_28.hex_78.Thm_GlobalTheory_UnitLemma_Swap_Half_herm
import Theorems.hex_ed.hex_e3.Thm_GlobalTheory_UnitLemma_Swap_Half_nondeg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X


section
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
end Orb
variable {K : UQ}
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
private theorem mem_lift_iff' {y : B.A} {M : Submodule K.O C} :
    y ∈ lift π M ↔ π y ∈ M ∧ π (B.σ y) ∈ dual M := Iff.rfl
private theorem mem_dual_iff_inertia_eigenvalues {x : C} {M : Submodule K.O C} :
    x ∈ dual M ↔ ∀ y ∈ M, Algebra.trace K.E C (x * y) ∈ (algebraMap K.O K.E).range := by
  simp only [dual, LinearMap.BilinForm.mem_dualSubmodule, Algebra.traceForm_apply, Submodule.mem_one,
    RingHom.mem_range]
private theorem sigma_smul' (B : InvAlg K) (a : K.E) (y : B.A) : B.σ (a • y) = K.c a • B.σ y := by
  rw [Algebra.smul_def, map_mul, B.σ_alg, ← Algebra.smul_def]
private theorem dual_dual_eq_and_isLat_dual (hB : (Algebra.traceForm K.E C).Nondegenerate) (M : Submodule K.O C)
    (hM : IsLat K.O K.E M) : dual (dual M) = M ∧ IsLat K.O K.E (dual M) := by
  classical
  have : Submodule.IsLattice K.E M := ⟨hM.1, hM.2⟩
  obtain ⟨ι, _, b, hMb⟩ : ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι K.E C),
      M = Submodule.span K.O (Set.range b) := by
    let bM := Module.Free.chooseBasis K.O M
    refine ⟨_, inferInstance, bM.extendOfIsLattice K.E, ?_⟩
    have h1 : Set.range (bM.extendOfIsLattice K.E) = M.subtype '' Set.range bM := by
      rw [← Set.range_comp]; ext x; simp
    rw [h1, Submodule.span_image, bM.span_eq, Submodule.map_top, Submodule.range_subtype]
  subst hMb
  refine ⟨LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis _ hB (Algebra.traceForm_isSymm K.E) b, ?_⟩
  show IsLat K.O K.E ((Algebra.traceForm K.E C).dualSubmodule _)
  rw [LinearMap.BilinForm.dualSubmodule_span_of_basis _ hB b]
  exact ⟨Submodule.fg_span (Set.finite_range _), by rw [Submodule.span_span_of_tower, Module.Basis.span_eq]⟩
private theorem mem_adjoin_of_mul_eq_one_of_isIntegral {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {v w : S}
    (hvw : v * w = 1) (hv : IsIntegral R v) : v ∈ Algebra.adjoin R ({w} : Set S) := by
  obtain ⟨p, hpm, hp⟩ := hv
  let : Invertible v := ⟨w, (mul_comm _ _).trans hvw, hvw⟩
  have h1 := eval₂_reflect_mul_pow (algebraMap R S) v p.natDegree p le_rfl
  rw [hp] at h1
  have h2 : aeval w (reflect p.natDegree p) = 0 := by
    have hu : IsUnit (v ^ p.natDegree) := (isUnit_iff_exists_inv.2 ⟨w, hvw⟩).pow _
    rw [aeval_def]
    exact hu.mul_left_eq_zero.1 h1
  have h0 : (reflect p.natDegree p).coeff 0 = 1 := by
    rw [coeff_reflect, revAt_zero]; exact hpm
  have h3 := divX_mul_X_add (reflect p.natDegree p)
  rw [h0, map_one] at h3
  have h4 : aeval w (divX (reflect p.natDegree p)) * w + 1 = 0 := by
    rw [← h3, map_add, map_mul, aeval_X, map_one] at h2; exact h2
  have h5 : v = -aeval w (divX (reflect p.natDegree p)) := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (-(aeval w (divX (reflect p.natDegree p)) * w)) := by
        rw [← eq_neg_of_add_eq_zero_right h4]
      _ = -aeval w (divX (reflect p.natDegree p)) * (v * w) := by ring
      _ = -aeval w (divX (reflect p.natDegree p)) := by rw [hvw, mul_one]
  rw [h5]
  exact neg_mem (aeval_mem_adjoin_singleton R w)
end Half
end Half
end GlobalTheory.UnitLemma.Swap
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
open GlobalTheory.UnitLemma.Swap.Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
namespace GlobalTheory.UnitLemma.Swap.Half
theorem _root_.solution (h : Half B e π) (hs : B.P.Separable) (hu : B.g * B.σ B.g = 1) (hi : IsIntegral K.O B.g)
    {M : Submodule K.O C} (hM : IsLat K.O K.E M) (hg : ∀ y ∈ M, π B.g * y ∈ M) : lift π M ∈ B.X 1 := by
  obtain ⟨s, hs1, hs2⟩ := h.exists_sec
  obtain ⟨hdd, hdl⟩ := dual_dual_eq_and_isLat_dual (h.nondeg hs) M hM
  have hsM : ∀ a ∈ M, s a ∈ lift π M := fun a ha =>
    mem_lift_iff'.2 ⟨by rw [hs1]; exact ha, by rw [hs2]; exact (dual M).zero_mem⟩
  have hσsD : ∀ b ∈ dual M, B.σ (s b) ∈ lift π M := fun b hb =>
    mem_lift_iff'.2 ⟨by rw [hs2]; exact M.zero_mem, by rw [B.σ_σ, hs1]; exact hb⟩

  have hdec : ∀ y, y = s (π y) + B.σ (s (π (B.σ y))) := fun y =>
    h.ext (by rw [map_add, hs1, hs2, add_zero]) (by rw [map_add, map_add, hs2, B.σ_σ, hs1, zero_add])
  show IsLat K.O K.E (lift π M) ∧ (∀ y ∈ lift π M, B.g * y ∈ lift π M) ∧
    ∀ y, y ∈ lift π M ↔ ∀ z ∈ lift π M, B.herm 1 y z ∈ (algebraMap K.O K.E).range
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨S, hS⟩ := hdl.1
    have hN₂ : ∀ x ∈ dual M, B.σ (s x) ∈ Submodule.span K.O ((fun x => B.σ (s x)) '' (S : Set C)) := by
      intro x hx
      rw [← hS] at hx
      refine Submodule.span_induction
        (p := fun x _ => B.σ (s x) ∈ Submodule.span K.O ((fun x => B.σ (s x)) '' (S : Set C))) ?_ ?_ ?_ ?_ hx
      · intro x hx'; exact Submodule.subset_span ⟨x, hx', rfl⟩
      · simp
      · intro x x' _ _ h1 h2; rw [map_add, map_add]; exact add_mem h1 h2
      · intro a x _ h1
        obtain ⟨b, hb⟩ := sigma_smul B a
        rw [LinearMap.map_smul_of_tower, hb]; exact Submodule.smul_mem _ _ h1
    refine Submodule.FG.of_le ((hM.1.map (s.restrictScalars K.O)).sup
      (Submodule.fg_span (S.finite_toSet.image (fun x => B.σ (s x))))) ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_lift_iff'.1 hy
    rw [hdec y]
    exact Submodule.add_mem_sup ⟨π y, hy1, rfl⟩ (hN₂ _ hy2)
  · rw [eq_top_iff]
    intro y _
    rw [hdec y]
    refine add_mem ?_ ?_
    · have hx : π y ∈ Submodule.span K.E (M : Set C) := by rw [hM.2]; trivial
      have h1 : s (π y) ∈ (Submodule.span K.E (M : Set C)).map s := ⟨π y, hx, rfl⟩
      rw [Submodule.map_span] at h1
      exact Submodule.span_mono (by rintro _ ⟨a, ha, rfl⟩; exact hsM a ha) h1
    · have hx : π (B.σ y) ∈ Submodule.span K.E (dual M : Set C) := by rw [hdl.2]; trivial
      refine Submodule.span_induction
        (p := fun x _ => B.σ (s x) ∈ Submodule.span K.E (lift π M : Set B.A)) ?_ ?_ ?_ ?_ hx
      · intro x hx'; exact Submodule.subset_span (hσsD x hx')
      · simp
      · intro x x' _ _ h1 h2; rw [map_add, map_add]; exact add_mem h1 h2
      · intro a x _ h1; rw [map_smul, sigma_smul']; exact Submodule.smul_mem _ _ h1
  ·
    have hσg : B.σ B.g * B.g = 1 := by rw [mul_comm]; exact hu
    have hvint : IsIntegral K.O (π (B.σ B.g)) := (sigma_integral B hi).map (π.restrictScalars K.O)
    have hvw : π (B.σ B.g) * π B.g = 1 := by rw [← map_mul, hσg, map_one]
    have hinvM : ∀ a ∈ M, π (B.σ B.g) * a ∈ M :=
      stable_adjoin (AlgHom.id K.O C) (π B.g) M hg (mem_adjoin_of_mul_eq_one_of_isIntegral hvw hvint)
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_lift_iff'.1 hy
    refine mem_lift_iff'.2 ⟨by rw [map_mul]; exact hg _ hy1, ?_⟩
    rw [mem_dual_iff_inertia_eigenvalues] at hy2 ⊢
    intro a ha
    have h1 := hy2 _ (hinvM a ha)
    rw [map_mul B.σ, map_mul π]
    rwa [mul_comm (π (B.σ B.g)) (π (B.σ y)), mul_assoc]
  · intro y
    constructor
    · intro hy z hz
      obtain ⟨hy1, hy2⟩ := mem_lift_iff'.1 hy
      obtain ⟨hz1, hz2⟩ := mem_lift_iff'.1 hz
      rw [h.herm]
      refine add_mem ?_ ?_
      · have h3 := mem_dual_iff_inertia_eigenvalues.1 hz2 (π y) hy1
        simpa [Algebra.traceForm_apply] using h3
      · rw [conj_mem, ← mem_range_iff]
        have h3 := mem_dual_iff_inertia_eigenvalues.1 hy2 (π z) hz1
        simpa [Algebra.traceForm_apply] using h3
    · intro H
      refine mem_lift_iff'.2 ⟨?_, ?_⟩
      · have h4 : π y ∈ dual (dual M) := by
          rw [mem_dual_iff_inertia_eigenvalues]
          intro b hb
          have h5 := H _ (hσsD b hb)
          rw [h.herm, B.σ_σ, hs1, hs2] at h5
          simp only [map_zero, add_zero, Algebra.traceForm_apply] at h5
          rw [mul_comm]; exact h5
        rwa [hdd] at h4
      · rw [mem_dual_iff_inertia_eigenvalues]
        intro a ha
        have h5 := H _ (hsM a ha)
        rw [h.herm, hs1, hs2] at h5
        simp only [map_zero, LinearMap.zero_apply, zero_add, Algebra.traceForm_apply] at h5
        rw [mem_range_iff, ← conj_mem]; exact h5
end GlobalTheory.UnitLemma.Swap.Half
