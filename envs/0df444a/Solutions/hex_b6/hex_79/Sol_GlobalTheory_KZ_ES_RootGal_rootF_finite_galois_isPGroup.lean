-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.rootF_finite_galois_isPGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:01.845586+00:00
-- url     : https://prove2.me/submissions/6c210e46-c55e-4b20-a2dc-dee369e09dda

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
import Theorems.hex_13.hex_77.Thm_GlobalTheory_KZ_ES_RootGal_aut_eq_one_of_fix
import Theorems.hex_97.hex_72.Thm_GlobalTheory_KZ_ES_RootGal_pow_apply_eq_of_fix_pow
import Theorems.hex_6e.hex_66.Thm_GlobalTheory_KZ_ES_RootGal_lev_sl
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_KZ_ES_RootGal_charZero_levF
import Theorems.hex_dc.hex_1b.Thm_GlobalTheory_KZ_ES_RootGal_exists_isSplittingField
import Theorems.hex_03.hex_07.Thm_GlobalTheory_KZ_ES_RootGal_exists_apply_eq_sl
import Theorems.hex_4e.hex_f0.Thm_GlobalTheory_KZ_ES_CongruenceDescent_pow_pow_mem_Gamma_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ)
    (X : Tower Ω ε), ∀ (l M₀ k n : ℕ), l.Prime → 0 < M₀ → l ∣ M₀ → ∀ U : X.K, Lev X (M₀ * l ^ k) U →
    FiniteDimensional (levF X M₀) (rootF X M₀ (M₀ * l ^ k) (l ^ n) U) ∧
      IsGalois (levF X M₀) (rootF X M₀ (M₀ * l ^ k) (l ^ n) U) ∧
      IsPGroup l (rootF X M₀ (M₀ * l ^ k) (l ^ n) U ≃ₐ[levF X M₀] rootF X M₀ (M₀ * l ^ k) (l ^ n) U) := by
  intro Ω _ _ _ ε X l M₀ k n hl hM₀ hd U hU
  have hM : 0 < M₀ * l ^ k := mul_pos hM₀ (pow_pos hl.pos k)
  have hm : 0 < l ^ n := pow_pos hl.pos n
  obtain ⟨Q, hQ⟩ := exists_isSplittingField X M₀ _ _ hM (dvd_mul_right _ _) hm U hU
  haveI := charZero_levF X M₀
  haveI hfin : FiniteDimensional (levF X M₀) (rootF X M₀ (M₀ * l ^ k) (l ^ n) U) :=
    Polynomial.IsSplittingField.finiteDimensional _ Q
  haveI : Normal (levF X M₀) (rootF X M₀ (M₀ * l ^ k) (l ^ n) U) := Normal.of_isSplittingField Q
  refine ⟨hfin, isGalois_iff.2 ⟨inferInstance, inferInstance⟩, fun τ => ⟨k + n, ?_⟩⟩
  obtain ⟨γ, hγ, hτ⟩ := exists_apply_eq_sl X M₀ _ _ hM (dvd_mul_right _ _) U τ
  have hfix : ∀ (f : X.K) (hf : Lev X (M₀ * l ^ k) f),
      (τ ^ l ^ k) ⟨_, algebraMap_mem_rootF X M₀ _ (l ^ n) U hf⟩ = ⟨_, algebraMap_mem_rootF X M₀ _ (l ^ n) U hf⟩ := by
    intro f hf
    apply Subtype.ext
    rw [hτ _ f hf, hf _ (CongruenceDescent.pow_pow_mem_Gamma_mul hd hγ k)]
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have hμ : ∀ z : rootF X M₀ (M₀ * l ^ k) (l ^ n) U, z ^ l ^ n = 1 →
      z ∈ (algebraMap (levF X M₀) (rootF X M₀ (M₀ * l ^ k) (l ^ n) U)).range := by
    intro z hz
    have hz' : (z : AlgebraicClosure X.K) ^ l ^ n = 1 := congrArg Subtype.val hz
    have hint : IsIntegral Ω (z : AlgebraicClosure X.K) :=
      IsIntegral.of_pow hm (by rw [hz']; exact isIntegral_one)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω _
      (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hint))
    exact ⟨⟨_, (levF X M₀).algebraMap_mem c⟩, Subtype.ext hc⟩
  rw [pow_add, pow_mul]
  refine aut_eq_one_of_fix _ _ ?_
  rintro ⟨x, hx⟩ (⟨f, hf, rfl⟩ | ⟨δ, -, hδ⟩)
  · refine pow_apply_eq_of_fix_pow _ hμ (τ ^ l ^ k) _ ?_
    exact (map_pow _ _ _).trans (congrArg (· ^ l ^ n) (hfix f hf))
  · refine pow_apply_eq_of_fix_pow _ hμ (τ ^ l ^ k) _ ?_
    have h := hfix _ (lev_sl X hU δ)
    have e : (⟨x, hx⟩ ^ l ^ n : rootF X M₀ (M₀ * l ^ k) (l ^ n) U) =
        ⟨_, algebraMap_mem_rootF X M₀ _ (l ^ n) U (lev_sl X hU δ)⟩ := Subtype.ext hδ
    exact (congrArg _ e).trans (h.trans e.symm)
end GlobalTheory.KZ.ES.RootGal
