-- Prove2me | solution 1 for GlobalTheory.BrauerRealise.absIrr_realise_of_isPrimitiveRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:06:05.224105+00:00
-- url     : https://prove2.me/submissions/5cecf767-725e-4307-a895-c53426c69120

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_6a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCard
import Theorems.hex_4d.hex_f4.Thm_GlobalTheory_BrauerRealise_isIrreducible_of_sum_char_mul_char_inv
import Theorems.hex_94.hex_84.Thm_GlobalTheory_BrauerRealise_character_mapScalars
import Theorems.hex_b0.hex_67.Thm_Formalism_L2_Col_gx_orth
import Theorems.hex_57.hex_3f.Thm_GlobalTheory_BI_isChar_of_isPrimitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BrauerRealise
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.BrauerRealise
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) (z : K)
    (hz : IsPrimitiveRoot z (Fintype.card G)) (ψ : G → ℂ) (hψ : ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ) :
    ∃ χ : G → K, IsAbsIrrChar χ ∧ ∀ g, σ (χ g) = ψ g := by
  classical
  haveI : CharZero K := σ.charZero
  letI : Algebra K ℂ := σ.toAlgebra
  have hψC : GlobalTheory.BI.IsChar ℂ ℂ ψ := by
    obtain ⟨n, ρ, -, hρ⟩ := hψ
    exact ⟨n, ρ, fun g => by rw [← hρ]; rfl⟩
  obtain ⟨m, τ, hτ⟩ := GlobalTheory.BI.isChar_of_isPrimitiveRoot K ℂ (Fintype.card G) z Fintype.card_ne_zero hz G
    (fun g => pow_card_eq_one) ψ hψC
  have hτσ : ∀ g, σ (τ.character g) = ψ g := fun g => (hτ g).symm
  refine ⟨τ.character, ?_, hτσ⟩
  let A := AlgebraicClosure K
  let ρ' : Representation A G (Fin m → A) := mapScalars (algebraMap K A) τ
  have hch : ∀ g, ρ'.character g = algebraMap K A (τ.character g) := character_mapScalars _ τ
  refine ⟨m, ρ', isIrreducible_of_sum_char_mul_char_inv ρ' ?_, hch⟩
  have horth := Formalism.L2.Col.gx_orth (G := G) (k := ℂ) hψ hψ
  rw [if_pos rfl] at horth
  have hcardC : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hsumC : ∑ g, ψ g * ψ g⁻¹ = (Nat.card G : ℂ) := by
    rw [← mul_one (Nat.card G : ℂ), ← horth, ← mul_assoc, mul_inv_cancel₀ hcardC, one_mul]
  have hsumK : ∑ g, τ.character g * τ.character g⁻¹ = (Nat.card G : K) := by
    apply σ.injective
    rw [map_sum, map_natCast, ← hsumC]
    exact Finset.sum_congr rfl fun g _ => by rw [map_mul, hτσ, hτσ]
  simp only [hch, ← map_mul, ← map_sum, hsumK, map_natCast]
end GlobalTheory.BrauerRealise
