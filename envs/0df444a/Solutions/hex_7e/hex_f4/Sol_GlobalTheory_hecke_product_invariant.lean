-- Prove2me | solution 1 for GlobalTheory.hecke_product_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:44.451136+00:00
-- url     : https://prove2.me/submissions/1d286cf5-faef-4e45-be56-aa803ce9bd31

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ef.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeProductInvariant
import Theorems.hex_c9.hex_9d.Thm_GlobalTheory_HeckeCosetLevel_toGQ_mul
import Theorems.hex_c5.hex_9f.Thm_GlobalTheory_HeckeCosetLevel_toGQ_SL
import Theorems.hex_fd.hex_fb.Thm_GlobalTheory_HeckeCosetLevel_reps_det
import Theorems.hex_54.hex_45.Thm_GlobalTheory_HeckeCosetLevel_exists_coset
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_HeckeCosetLevel_reps_distinct
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory.HeckeCosetLevel
namespace GlobalTheory
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (M q : ℕ) (f : X.K), 0 < M → q.Prime → Nat.Coprime q M → (∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) f = f) → ∀ σ : SL(2, ℤ), ((en σ 0 1 : ZMod M) = 0 ∧ (en σ 1 0 : ZMod M) = 0 ∧ (en σ 1 1 : ZMod M) = q) → ∀ γ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL γ) ((∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) f) * X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) f) = (∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) f) * X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) f := by
  intro Ω _ _ ε X M q f hM hq hqM hf σ hσ γ hγ
  have hprod : (∏ j ∈ Finset.range q, X.sl (toGQ !![1, (j * M : ℤ); 0, (q : ℤ)]) f) *
      X.sl (toGQ ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1])) f =
      ∏ i : Fin (q + 1), X.sl (toGQ (reps M q σ i)) f := by
    rw [Fin.prod_univ_castSucc, Finset.prod_range]
    simp [reps]
  rw [hprod, map_prod]
  obtain ⟨g00, g01, g10, g11⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
  have hpos : ∀ i, 0 < (reps M q σ i).det := fun i => by rw [reps_det]; exact_mod_cast hq.pos
  have hrM : ∀ i, ((reps M q σ i) 0 0 : ZMod M) = 1 ∧ ((reps M q σ i) 0 1 : ZMod M) = 0 ∧
      ((reps M q σ i) 1 0 : ZMod M) = 0 ∧ ((reps M q σ i) 1 1 : ZMod M) = q := by
    intro i
    unfold reps
    split_ifs with hi
    · simp
    · obtain ⟨s01, s10, s11⟩ := hσ
      have hd : (σ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := σ.2
      rw [Matrix.det_fin_two] at hd
      have hd' := congrArg (fun x : ℤ => (x : ZMod M)) hd
      simp only [en] at s01 s10 s11
      push_cast at hd'
      rw [s01, s10, s11] at hd'
      simp [Matrix.mul_apply, Fin.sum_univ_two, s01, s10, s11]
      linear_combination hd'
  have key : ∀ i, ∃ k, ∃ g ∈ CongruenceSubgroup.Gamma M,
      reps M q σ i * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ) * reps M q σ k := by
    intro i
    obtain ⟨a00, a01, a10, a11⟩ := hrM i
    have hdet : (reps M q σ i * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = q := by
      rw [Matrix.det_mul, reps_det]; simp
    rcases exists_coset M q hM hq hqM σ hσ _ hdet
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, g00, g10])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, g01, g11])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, a10, a11, g00, g10])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two, a10, a11, g01, g11]) with ⟨j, hj, g, hg, h⟩ | ⟨g, hg, h⟩
    · refine ⟨⟨j, by omega⟩, g, hg, ?_⟩
      rw [h]; simp [reps, hj]
    · refine ⟨Fin.last q, g, hg, ?_⟩
      rw [h]; simp [reps]
  choose π g hg hπ using key
  have inj : Function.Injective π := by
    intro i j hij
    have h1 := hπ i
    have h2 := hπ j
    rw [hij] at h1
    apply reps_distinct M q hq hqM σ i j (g i * (g j)⁻¹)
    have hγi : (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hgj : ((g j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (((g j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hgj' : (((g j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ((g j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc reps M q σ i = reps M q σ i * (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [Matrix.mul_assoc, hγi, Matrix.mul_one]
      _ = (g i : Matrix (Fin 2) (Fin 2) ℤ) * (((g j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((g j : Matrix (Fin 2) (Fin 2) ℤ) * reps M q σ (π j)) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [h1]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (((g j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) (g j : Matrix (Fin 2) (Fin 2) ℤ), hgj', Matrix.one_mul]
      _ = ((g i * (g j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * reps M q σ j := by
          rw [← h2, Matrix.SpecialLinearGroup.coe_mul]
          simp only [Matrix.mul_assoc, hγi, Matrix.mul_one]
  let e := Equiv.ofBijective π (Finite.injective_iff_bijective.mp inj)
  calc ∏ i : Fin (q + 1), X.sl (ofSL γ) (X.sl (toGQ (reps M q σ i)) f)
      = ∏ i : Fin (q + 1), X.sl (toGQ (reps M q σ (e i))) f := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← X.sl_mul, ← toGQ_SL γ, ← toGQ_mul _ _ (hpos i) (by simp), hπ i,
          toGQ_mul _ _ (by simp) (hpos _), toGQ_SL, X.sl_mul, hf _ (hg i)]
        rfl
    _ = ∏ i : Fin (q + 1), X.sl (toGQ (reps M q σ i)) f := Equiv.prod_comp e (fun i => X.sl (toGQ (reps M q σ i)) f)
end GlobalTheory
