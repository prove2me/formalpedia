-- Prove2me | solution 1 for GlobalTheory.KZ.H3.unif_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:23.929148+00:00
-- url     : https://prove2.me/submissions/1dd72876-7914-4ac2-b1df-b378ba613e9a

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLawsStatement
import Definitions.hex_ea.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniformCongruenceLevelGamma1CapGamma0
import Theorems.hex_37.hex_84.Thm_GlobalTheory_KZ_H3_gamma_le_of_dvd
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_e9.hex_ed.Thm_GlobalTheory_T_twoVarPolySubstMatrix_basic_laws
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
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3
namespace GlobalTheory.KZ.H3
theorem _root_.solution : ∀ (N l : ℕ) (R : Type) [CommRing R] (Φ : SL(2, ℤ) → MvPolynomial (Fin 2) R), 0 < N → 0 < l →
    (∃ M : ℕ, 0 < M ∧ ∀ δ ∈ CongruenceSubgroup.Gamma M, ∀ δ' ∈ CongruenceSubgroup.Gamma M, Φ (δ * δ') = Φ δ + Φ δ') →
    (∀ γ ∈ Gam N l, Near (fun δ => slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (Φ (γ * δ * γ⁻¹))) Φ) →
    ∃ M : ℕ, 0 < M ∧ ∀ γ ∈ Gam N l, ∀ δ ∈ CongruenceSubgroup.Gamma M,
      slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (Φ (γ * δ * γ⁻¹)) = Φ δ := by
  intro N l R _ Φ hN hl _ hinv
  obtain ⟨hmul, hone, -, -, -, -, -⟩ := GlobalTheory.T.twoVarPolySubstMatrix_basic_laws R

  let H : ℕ → Subgroup SL(2, ℤ) := fun M =>
    { carrier := {γ | ∀ δ ∈ CongruenceSubgroup.Gamma M,
        slP (γ : Matrix (Fin 2) (Fin 2) ℤ) (Φ (γ * δ * γ⁻¹)) = Φ δ}
      mul_mem' := by
        intro a b ha hb δ hδ
        have hn : b * δ * b⁻¹ ∈ CongruenceSubgroup.Gamma M :=
          (CongruenceSubgroup.Gamma_normal M).conj_mem δ hδ b
        have e : a * b * δ * (a * b)⁻¹ = a * (b * δ * b⁻¹) * a⁻¹ := by group
        show slP ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) (Φ (a * b * δ * (a * b)⁻¹)) = Φ δ
        rw [e, Matrix.SpecialLinearGroup.coe_mul, hmul, ha _ hn, hb _ hδ]
      one_mem' := by
        intro δ _
        simp only [one_mul, inv_one, mul_one, Matrix.SpecialLinearGroup.coe_one, hone]
      inv_mem' := by
        intro a ha δ hδ
        have hn : a⁻¹ * δ * a⁻¹⁻¹ ∈ CongruenceSubgroup.Gamma M :=
          (CongruenceSubgroup.Gamma_normal M).conj_mem δ hδ a⁻¹
        have h1 := ha _ hn
        have e : a * (a⁻¹ * δ * a⁻¹⁻¹) * a⁻¹ = δ := by group
        rw [e] at h1
        show slP ((a⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) (Φ (a⁻¹ * δ * a⁻¹⁻¹)) = Φ δ
        rw [← h1, ← hmul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, hone] }
  have Hmono : ∀ {M M' : ℕ}, M ∣ M' → H M ≤ H M' := by
    intro M M' hd γ hγ δ hδ
    exact hγ δ (gamma_le_of_dvd hd hδ)
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  haveI : Group.FG SL(2, ℤ) := by
    rw [Group.fg_iff]
    exact ⟨{ModularGroup.S, ModularGroup.T}, SpecialLinearGroup.SL2Z_generators, Set.toFinite _⟩
  haveI : (Gam N l).FiniteIndex := by unfold Gam; infer_instance
  haveI : Group.FG (Gam N l) := Subgroup.fg_of_index_ne_zero _
  obtain ⟨S, hS⟩ := (Group.fg_def).1 this
  choose Mf hMf hMeq using fun s : Gam N l => hinv s.1 s.2
  let M := ∏ s ∈ S, Mf s
  have hMpos : 0 < M := Finset.prod_pos fun s _ => hMf s
  refine ⟨M, hMpos, ?_⟩
  have hle : Subgroup.closure (S : Set (Gam N l)) ≤ (H M).comap (Gam N l).subtype := by
    rw [Subgroup.closure_le]
    intro s hs
    have hd : Mf s ∣ M := Finset.dvd_prod_of_mem _ hs
    apply Hmono hd
    intro δ hδ
    exact hMeq s δ hδ
  intro γ hγ δ hδ
  have : (⟨γ, hγ⟩ : Gam N l) ∈ Subgroup.closure (S : Set (Gam N l)) := by rw [hS]; trivial
  exact hle this δ hδ
end GlobalTheory.KZ.H3
