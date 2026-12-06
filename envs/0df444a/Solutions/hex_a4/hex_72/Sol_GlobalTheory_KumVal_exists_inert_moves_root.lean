-- Prove2me | solution 1 for GlobalTheory.KumVal.exists_inert_moves_root
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:39:24.659075+00:00
-- url     : https://prove2.me/submissions/f83176b1-94f8-4c5b-b5e8-888764b48733

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertiaElementRestrictingToFiniteGalois
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Theorems.hex_86.hex_13.Thm_GlobalTheory_InertiaMovesRoot_exists_cong_of_cong_on_fixed
import Theorems.hex_2f.hex_91.Thm_GlobalTheory_InertiaRestrict_mem_inertia_of_sub_lt_one
import Theorems.hex_1a.hex_a3.Thm_GlobalTheory_KumVal_cong_on_adjoin
import Theorems.hex_7c.hex_77.Thm_GlobalTheory_ProlongConj_mem_of_isIntegral
import Theorems.hex_52.hex_d9.Thm_GlobalTheory_Published_AbVarRed_mem_inertia_iff
import Theorems.hex_77.hex_b6.Thm_GlobalTheory_TameKummer_minpoly_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KumVal
theorem solution (W K F : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field K] [CharZero K]
    [Algebra W K] [IsFractionRing W K] [Field F] [Algebra K F] [IsAlgClosure K F] [Algebra W F] [IsScalarTower W K F]
    (O : ValuationSubring F) (h1 : ∀ w : W, algebraMap W F w ∈ O)
    (h2 : ∀ w ∈ IsLocalRing.maximalIdeal W, algebraMap W F w ∈ O.nonunits) (ϖ : W) (hϖ : Irreducible ϖ) (l : ℕ)
    (hl : l ≠ 0) (ζ π : F) (hζ : IsPrimitiveRoot ζ l) (hπ : π ^ l = algebraMap W F ϖ) :
    ∃ (σ : F ≃ₐ[K] F) (ξ : F), Inert O σ ∧ IsPrimitiveRoot ξ l ∧ σ π = ξ * π := by
  have hπ' : π ^ l = algebraMap K F (algebraMap W K ϖ) := by rw [hπ, ← IsScalarTower.algebraMap_apply]
  have hmin := GlobalTheory.TameKummer.minpoly_eq K hϖ hl (ρ := π) hπ'
  have hmin' := GlobalTheory.TameKummer.minpoly_eq K hϖ hl (ρ := ζ * π)
    (by rw [mul_pow, hζ.pow_eq_one, _root_.one_mul]; exact hπ')
  haveI : IsGalois K F := {}
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) F (x := ζ * π) (y := π)).1
    (hmin'.trans hmin.symm)
  change g π = ζ * π at hg
  let S := integralClosure W F
  have hc : SMulCommClass (F ≃ₐ[K] F) W F := ⟨fun g v x => by
    rw [← IsScalarTower.algebraMap_smul K v x, ← IsScalarTower.algebraMap_smul K v (g • x)]
    simp only [AlgEquiv.smul_def, Algebra.smul_def, _root_.map_mul, AlgEquiv.commutes]⟩
  letI : TopologicalSpace S := ⊥
  haveI : DiscreteTopology S := ⟨rfl⟩
  haveI : ContinuousSMul (F ≃ₐ[K] F) S := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have := stabilizer_isOpen_of_isIntegral (K := K) (x : F)
    convert this using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact Subtype.ext_iff
  let H := MulAction.stabilizer (F ≃ₐ[K] F) π
  have hH : IsClosed (H : Set (F ≃ₐ[K] F)) :=
    H.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral (K := K) π)
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hSO : ∀ b : F, IsIntegral W b → b ∈ O := fun b hb => GlobalTheory.ProlongConj.mem_of_isIntegral O h1 hb
  let incl : S →+* O := (S.val.toRingHom).codRestrict O (fun b => hSO b b.2)
  let Q : Ideal S := (IsLocalRing.maximalIdeal O).comap incl
  have hQ : ∀ b : S, b ∈ Q ↔ O.valuation (b : F) < 1 := fun b =>
    ValuationSubring.valuation_lt_one_iff O (incl b)
  obtain ⟨a₁, ha₁, a₂, ha₂, hcong⟩ := GlobalTheory.InertiaMovesRoot.exists_cong_of_cong_on_fixed (R := W) H Q g
    (fun b hb => by
      rw [hQ]
      refine cong_on_adjoin W K F O h1 h2 ϖ hϖ l hl π hπ g b ?_ ((O.valuation_le_one_iff _).mpr (hSO b b.2))
      rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K {π}),
        IntermediateField.mem_fixedField_iff]
      intro e he
      exact congrArg Subtype.val (hb e (he ⟨π, IntermediateField.mem_adjoin_simple_self K π⟩)))
  let σ := a₂ * g * a₁
  have hσπ : σ π = a₂ ζ * π := by
    have e1 : a₁ π = π := ha₁
    have e2 : a₂ π = π := ha₂
    simp only [σ, AlgEquiv.mul_apply, e1, hg, map_mul, e2]
  have hσS : ∀ b : F, IsIntegral W b → O.valuation (σ b - b) < 1 := fun b hb =>
    (hQ (σ • ⟨b, hb⟩ - ⟨b, hb⟩)).1 (hcong ⟨b, hb⟩)
  have hin := GlobalTheory.InertiaRestrict.mem_inertia_of_sub_lt_one W K F O h1 σ hσS
  rw [GlobalTheory.Published.AbVarRed.mem_inertia_iff] at hin
  exact ⟨σ, a₂ ζ, fun x hx => hin.2 x ((O.valuation_le_one_iff x).1 hx), hζ.map_of_injective a₂.injective, hσπ⟩
