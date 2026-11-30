-- Prove2me | solution 1 for GlobalTheory.IoEx.isQ_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:15.828551+00:00
-- url     : https://prove2.me/submissions/ca99483a-c83d-4600-af0f-91a8c1669d13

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
import Theorems.hex_05.hex_ff.Thm_GlobalTheory_IoEx_val_gal
import Theorems.hex_7d.hex_29.Thm_GlobalTheory_IoEx_gal_alg
import Theorems.hex_01.hex_02.Thm_P2M_GlobalTheory_IoEx_mem_KT_iff__0799fac2c34d
import Theorems.hex_1c.hex_30.Thm_GlobalTheory_K5_Basic_isInt_gal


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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable [IsAlgClosure ℚ Ω] {X : GlobalTheory.KZ.Tower Ω ε} {A : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
  {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl] {j : Ω →+* Ωl} {n : ℕ} {ψ : O0 p →+* Ωl} {T : GlobalTheory.K5.Tower p Ωl}
namespace GlobalTheory.IoEx
theorem _root_.solution (hclo : IsClo p Ωl) (hreb : IsReb T n ψ) (hint : ∀ z, z ∈ A ↔ IsInt p (j z))
    (g : Gal p Ωl) (s : Ω ≃ₐ[ℚ] Ω) (hq : g (T.qq n) = T.qq n) (hgs : ∀ x, g (j x) = j (s x))
    {y : X.K} {v : Ωl} (h : IsQ X A j n ψ y v) : IsQ X A j n ψ (X.gal s y) (g v) := by
  classical
  obtain ⟨a, b, κ, S, xa, xb, ⟨hκ, haK, hbK, hrel, hc⟩, ha, hb, hxb, rfl⟩ := h
  have hA : ∀ z ∈ A, s z ∈ A := fun z hz =>
    (hint _).2 (by rw [← hgs]; exact GlobalTheory.K5.Basic.isInt_gal g ((hint z).1 hz))
  have hS : ∀ z ∈ IntermediateField.adjoin ℚ (S : Set Ω),
      s z ∈ IntermediateField.adjoin ℚ ((S.image s : Finset Ω) : Set Ω) := by
    intro z hz
    have e := IntermediateField.adjoin_map ℚ (S : Set Ω) (s : Ω →ₐ[ℚ] Ω)
    rw [Finset.coe_image]
    exact e.le ⟨z, hz, rfl⟩
  have hR : ∀ z ∈ RS A S, s z ∈ RS A (S.image s) := fun z hz => ⟨hA z hz.1, hS z hz.2⟩
  have hKT : ∀ c ∈ KT X (p ^ n), X.gal s c ∈ KT X (p ^ n) := by
    intro c hc
    rw [mem_KT_iff'] at hc ⊢
    intro r hr
    apply hc r
    intro h0
    apply hr
    rw [X.gal_exp, h0, map_zero]
  refine ⟨X.gal s a, X.gal s b, s κ, S.image s, g xa, g xb,
    ⟨(map_ne_zero s).2 hκ, hKT a haK, hKT b hbK, ?_, fun r => ⟨?_, ?_⟩⟩,
    val_gal hclo hreb g s hq hgs (X.gal_exp s a) ha, val_gal hclo hreb g s hq hgs (X.gal_exp s b) hb,
    (map_ne_zero g).2 hxb, ?_⟩
  · rw [← map_mul, hrel, map_mul, gal_alg]
  · rw [X.gal_exp]; exact hR _ (hc r).1
  · rw [X.gal_exp]; exact hR _ (hc r).2
  · rw [map_div₀, map_mul, hgs]
end GlobalTheory.IoEx
