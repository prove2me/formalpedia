-- Prove2me | solution 1 for GlobalTheory.IoEx.val_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:23:04.877783+00:00
-- url     : https://prove2.me/submissions/6f6c9769-59a3-4707-af18-f6f7d2b4749f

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
import Theorems.hex_27.hex_a5.Thm_GlobalTheory_IoEx_restrict_mul
import Theorems.hex_18.hex_dc.Thm_GlobalTheory_IoEx_castM
import Theorems.hex_7b.hex_e6.Thm_GlobalTheory_Glue_EvRing_ev_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
variable {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
variable {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
namespace GlobalTheory.IoEx
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) {φ χ : HahnSeries ℚ Ω} {x y : Ωl}
    (hφ : Supp p n φ) (hχ : Supp p n χ)
    (hx : IsVal j n ψ φ x) (hy : IsVal j n ψ χ y) : IsVal j n ψ (φ * χ) (x * y) := by
  obtain ⟨x', hx⟩ := hx
  obtain ⟨y', hy⟩ := hy
  have R := GlobalTheory.Glue.EvRing.ev_ring p Ωl hclo T n ψ hreb
  obtain ⟨C, hC⟩ := (R.2 _ _ _ hx).2.2.1
  obtain ⟨D, hD⟩ := (R.2 _ _ _ hy).2.2.1
  have h := (R.1 C D x x' y y' (hC ▸ hx) (hD ▸ hy)).1
  refine ⟨x' * y + x * y', ?_⟩
  convert h using 1
  funext r
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have key := restrict_mul j hp φ χ C D hφ hχ
    (fun r => by rw [hC, castM]) (fun r => by rw [hD, castM]) r
  rw [key, castM]
end GlobalTheory.IoEx
