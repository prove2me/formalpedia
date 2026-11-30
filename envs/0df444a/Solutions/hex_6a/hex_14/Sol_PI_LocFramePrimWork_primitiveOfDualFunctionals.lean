-- Prove2me | solution 1 for PI.LocFramePrimWork.primitiveOfDualFunctionals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:30:02.65832+00:00
-- url     : https://prove2.me/submissions/c5b56f44-9402-41bc-8d2b-e1420ad3ddaf

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_c4.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_Assemble
import Theorems.hex_1f.hex_5d.Thm_PI_LocFramePrimWork_Assemble_bc_ratV
import Theorems.hex_fe.hex_b2.Thm_PI_LocFramePrimWork_Assemble_smul_eq
import Theorems.hex_d6.hex_37.Thm_P2M_PI_LocFramePrimWork_Assemble_smul_eq__803d2b5b4bfc
import Theorems.hex_1c.hex_06.Thm_PI_LocFramePrimWork_Assemble_bc_span
import Theorems.hex_b4.hex_f3.Thm_PI_LocFramePrimWork_Assemble_dV_ne_zero
import Theorems.hex_31.hex_7b.Thm_PI_LocFramePrimWork_Assemble_one_mem
import Theorems.hex_08.hex_a5.Thm_PI_LocFramePrimWork_Assemble_OEv_of_mem
import Theorems.hex_19.hex_89.Thm_PI_LocFramePrimWork_Assemble_ratTup_castSucc
import Theorems.hex_b7.hex_1e.Thm_PI_LocFramePrimWork_Assemble_ratTup_last
import Theorems.hex_fc.hex_24.Thm_PI_LocFramePrimWork_Assemble_alp_castSucc
import Theorems.hex_15.hex_df.Thm_PI_LocFramePrimWork_Assemble_alp_last
import Theorems.hex_ea.hex_97.Thm_PI_LocFramePrimWork_Assemble_sc_one
import Theorems.hex_3f.hex_e7.Thm_PI_LocFramePrimWork_Assemble_ratV_smul
import Theorems.hex_b2.hex_81.Thm_PI_LocFramePrimWork_Assemble_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace PI.LocFramePrimWork
theorem _root_.solution : Assemble := by
  intro F E _ _ _ _ _ v n r Λ Lb e f z hD hΛ hz φ φz p1 p2 p3 p4 p5 p6 p7
  have hLbΛ : Lb ≤ Λ := by rw [hΛ]; exact le_sup_right.trans le_sup_left
  have hAΛ : latSpan (fun a : Fin r => ddE F ^ (-((r : ℤ) - (a : ℕ)))) e ≤ Λ := by
    rw [hΛ]; exact le_sup_left.trans le_sup_left
  have hBΛ : latSpan (fun a : Fin r => (ddE F ^ (-((r : ℤ) - (a : ℕ))))⁻¹) f ≤ Λ := by
    rw [hΛ]; exact le_sup_right
  set X := ratTup (F := F) (Fv F v) (Fin.snoc e z : Fin (r + 1) → Fin n → E) with hX

  have hφΛ : ∀ a : Fin r, ∀ l ∈ Λ,
      φ a l ∈ ((ddE F ^ (-((r : ℤ) - (a : ℕ))) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E) := by
    intro a
    let I : Submodule (𝓞 E) E :=
      ((ddE F ^ (-((r : ℤ) - (a : ℕ))) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Submodule (𝓞 E) E)
    have hle : Λ ≤ I.comap ((φ a).restrictScalars (𝓞 E)) := by
      rw [hΛ]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨b, x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul, p1,
          smul_eq_mul]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, mul_one]; exact hx
        · simp [hab]
      · intro l hl
        rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, p3 a l hl]
        exact zero_mem _
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨b, x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul, p2,
          smul_zero]
        exact zero_mem _
    exact fun l hl => hle hl
  have hφzΛ : ∀ l ∈ Λ, φz l ∈ Set.range ((↑) : 𝓞 E → E) := by
    have hle : Λ ≤ (1 : Submodule (𝓞 E) E).comap (φz.restrictScalars (𝓞 E)) := by
      rw [hΛ]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨b, x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul, p4,
          smul_zero]
        exact zero_mem _
      · intro l hl
        rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.mem_one]
        obtain ⟨o, ho⟩ := p7 l hl
        exact ⟨o, ho.symm⟩
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨b, x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul, p5,
          smul_zero]
        exact zero_mem _
    intro l hl
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hle hl)
    exact ⟨o, ho⟩
  have hunit : ∀ k : ℕ, IsUnit (sc (E := E) v ((dV v)⁻¹ ^ k)) := fun k =>
    (IsUnit.mk0 _ (pow_ne_zero k (inv_ne_zero (Assemble_dV_ne_zero v)))).map
      (algebraMap (Fv F v) (Fv F v ⊗[F] E))
  have hlocF : ∀ i, locF v X i = sc (E := E) v (alp v r i) • X i := fun i => rfl
  refine ⟨fun i => ?_, fun c hc i => ?_⟩
  ·
    induction i using Fin.lastCases with
    | last =>
      rw [hlocF, Assemble_alp_last, Assemble_sc_one, one_smul, hX, Assemble_ratTup_last]
      exact Submodule.subset_span ⟨z, hLbΛ hz, rfl⟩
    | cast a =>
      rw [hlocF, Assemble_alp_castSucc, hX, Assemble_ratTup_castSucc]
      have hy := (hD (r - (a : ℕ)) (sc (E := E) v ((dV v)⁻¹ ^ (r - (a : ℕ))))).2
        ⟨1, Assemble_one_mem v, (mul_one _).symm⟩
      have key : ∀ y ∈ Submodule.span (v.adicCompletionIntegers F) (inclR (F := F) (Fv F v) ''
          ((ddE F ^ (-(((r - (a : ℕ) : ℕ)) : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E)),
          y • ratV (F := F) (Fv F v) (e a) ∈ latLoc (E := E) v (Λ : Set (Fin n → E)) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨x, hx, rfl⟩ := hy
          rw [Assemble_ratV_smul]
          refine Submodule.subset_span ⟨x • e a, hAΛ (Submodule.subset_span ⟨a, x, ?_, rfl⟩), rfl⟩
          show x ∈ ddE F ^ (-((r : ℤ) - ((a : ℕ) : ℤ)))
          rw [Assemble_exp]; exact hx
        | zero => rw [zero_smul]; exact zero_mem _
        | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
        | smul t y _ hy =>
          rw [Assemble_smul_eq', mul_smul, ← Assemble_smul_eq]
          exact Submodule.smul_mem _ t hy
      exact key _ hy
  ·
    have hsum : ∀ ψ : (Fin n → E) →ₗ[E] E, Assemble_bc v ψ (∑ i, c i • locF v X i) =
        (∑ a : Fin r, c (Fin.castSucc a) * sc (E := E) v ((dV v)⁻¹ ^ (r - (a : ℕ))) *
          inclR (F := F) (Fv F v) (ψ (e a))) + c (Fin.last r) * inclR (F := F) (Fv F v) (ψ z) := by
      intro ψ
      rw [map_sum, Fin.sum_univ_castSucc]
      simp only [map_smul, locF, smul_eq_mul, hX, Assemble_ratTup_castSucc, Assemble_ratTup_last,
        Assemble_alp_castSucc, Assemble_alp_last, Assemble_sc_one, one_mul, Assemble_bc_ratV, mul_assoc]
    induction i using Fin.lastCases with
    | last =>
      have h := Assemble_bc_span v φz (Λ : Set (Fin n → E)) _ hφzΛ _ hc
      rw [hsum] at h
      simp only [p4, p6, map_zero, mul_zero, Finset.sum_const_zero, zero_add, map_one,
        mul_one] at h
      exact Assemble_OEv_of_mem v _ h
    | cast a =>
      have h := Assemble_bc_span v (φ a) (Λ : Set (Fin n → E)) _ (hφΛ a) _ hc
      rw [hsum] at h
      simp only [p1, p3 a z hz, map_zero, mul_zero, add_zero, apply_ite (inclR (F := F) (Fv F v)),
        map_one, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
      rw [Assemble_exp] at h
      obtain ⟨p, hp, hcp⟩ := (hD (r - (a : ℕ)) _).1 h
      rw [mul_comm] at hcp
      rw [(hunit _).mul_left_cancel hcp]
      exact hp
end PI.LocFramePrimWork
