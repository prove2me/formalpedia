-- Prove2me | solution 1 for GlobalTheory.IoEx.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:06.393149+00:00
-- url     : https://prove2.me/submissions/2bccc517-cee8-43ce-938c-5a5dd31ac5b0

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Theorems.hex_d4.hex_89.Thm_GlobalTheory_Glue_EvRing_ev_of_fintype
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_e5.hex_be.Thm_GlobalTheory_K5_OkBasis_exists_basis
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_K5_OkBasis_val_int
import Theorems.hex_6e.hex_0b.Thm_GlobalTheory_K5_exists_valuation_isInt
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_SiegQ_Good_inv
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
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
open scoped NNReal
namespace GlobalTheory.IoEx
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra ℚ K] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
    (hc : IsClo p Ω) (ψ : O0 p →+* Ω) (j : K →+* Ω) (hj : ∀ z, IsAlgZp p (j z)) (S : Finset K) (C : HahnSeries ℤ K)
    (hC : ∀ r, IsInt p (j (C.coeff r)) ∧ C.coeff r ∈ IntermediateField.adjoin ℚ (S : Set K)) :
    ∃ x x', Ev ψ (fun r => j (C.coeff r)) x x' := by
  classical
  obtain ⟨v, hv, -, h0, h1⟩ := exists_valuation_isInt p Ω hc
  letI : Algebra ℤ_[p] Ω := ((algebraMap (O0 p) Ω).comp (algebraMap ℤ_[p] (O0 p))).toAlgebra
  haveI : IsScalarTower ℤ_[p] (O0 p) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hzp : ∀ z, zp Ω z = algebraMap ℤ_[p] Ω z := fun z => by
    have h : (HahnSeries.single 0 z : Lau p) = algebraMap ℤ_[p] (Lau p) z := by
      rw [HahnSeries.algebraMap_apply' ]; simp
    rw [zp, h]
    rfl
  have halg : ∀ x : Ω, IsAlgZp p x ↔ IsAlgebraic ℤ_[p] x := fun x => by
    unfold IsAlgZp IsAlgebraic
    simp only [Polynomial.aeval_map_algebraMap]
  have hle : ∀ z, v (algebraMap ℤ_[p] Ω z) ≤ 1 := fun z =>
    (hv _).2 (isIntegral_algebraMap (x := algebraMap ℤ_[p] (O0 p) z))
  have hinj : Function.Injective (algebraMap ℤ_[p] Ω) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    obtain ⟨n, hn⟩ := OkBasis.val_int v _ hle hz0
    rw [hz, map_zero] at hn
    exact (pow_pos h0 n).ne hn
  letI : Algebra ℚ_[p] Ω := (IsFractionRing.lift (K := ℚ_[p]) hinj).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] Ω := IsScalarTower.of_algebraMap_eq fun z =>
    (IsFractionRing.lift_algebraMap hinj z).symm
  have halg' : ∀ x : Ω, IsAlgZp p x ↔ IsAlgebraic ℚ_[p] x := fun x =>
    (halg x).trans (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] Ω)
  let L := IntermediateField.adjoin ℚ_[p] (j '' (S : Set K))
  haveI : Finite (j '' (S : Set K)) := (S.finite_toSet.image j).to_subtype
  haveI : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨t, -, rfl⟩
    exact ((halg' _).1 (hj t)).isIntegral)
  have hL : ∀ x : L, IsAlgZp p (x : Ω) := fun x =>
    (halg' _).2 (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic x))
  have hf : ∀ z, ((OkBasis.fromInt p L z : L) : Ω) = zp Ω z := fun z =>
    (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Ω z).symm.trans (hzp z).symm
  have hmem : ∀ x ∈ IntermediateField.adjoin ℚ (S : Set K), j x ∈ L := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap q => rw [eq_ratCast, map_ratCast]; exact SubfieldClass.ratCast_mem L q
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let w : Valuation L ℝ≥0 := v.comap (algebraMap L Ω)
  have hw : ∀ x : L, w x = v (x : Ω) := fun x => rfl
  have hwp : w (p : L) = v (p : Ω) := by rw [hw]; simp
  obtain ⟨E, F, π, κ, hE, hπ, hκ, -, hsp⟩ := OkBasis.exists_basis (p := p) w
    (fun z => by rw [hw, hf, hzp]; exact hle z) (hwp ▸ h0) (hwp ▸ h1)
  have hπ1 : w π ≤ 1 := by
    by_contra h
    exact absurd (hπ ▸ one_le_pow₀ (not_le.1 h).le) (not_le.2 (hwp ▸ h1))
  choose lam hlam using fun r => hsp ⟨j (C.coeff r), hmem _ (hC r).2⟩ ((hv _).2 (hC r).1)
  let a : Fin F × Fin E → Lau p := fun i =>
    ⟨fun r => if C.coeff r = 0 then 0 else lam r i.1 i.2, C.isPWO_support.mono fun r hr h => hr (if_pos h)⟩
  refine ⟨_, _, EvRing.ev_of_fintype ψ _ _ _ (fun i : Fin F × Fin E => ((κ i.1 * π ^ (i.2 : ℕ) : L) : Ω)) a
    (fun i => ⟨(hv _).1 ?_, hL _⟩) (fun r => ?_) rfl rfl⟩
  · rw [← hw, map_mul, map_pow]
    exact mul_le_one' (hκ _) (pow_le_one' hπ1 _)
  · by_cases h : C.coeff r = 0
    · simp [a, h, hzp]
    · have := congrArg (fun x : L => (x : Ω)) (hlam r)
      push_cast at this
      simp only [a, if_neg h, Fintype.sum_prod_type]
      push_cast
      simpa only [hf] using this
end GlobalTheory.IoEx
