-- Prove2me | solution 1 for GlobalTheory.OffDiagVanish.offDiag_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:19.274221+00:00
-- url     : https://prove2.me/submissions/19124149-4c3d-495f-b9a4-3fdb2121f961

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearNontrivialCharacterStatement
import Definitions.hex_20.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuationStatement
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCosetStatement
import Definitions.hex_eb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxSeparationStatement
import Definitions.hex_1a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearNontrivialChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a9.hex_93.Thm_GlobalTheory_Orb_exists_isUnif
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif
import Theorems.hex_b8.hex_78.Thm_GlobalTheory_T_full_rank_box_separation
import Theorems.hex_14.hex_66.Thm_GlobalTheory_T_full_rank_normal_form_valuation
import Theorems.hex_61.hex_3f.Thm_GlobalTheory_T_invariant_bilinear_double_coset
import Theorems.hex_c2.hex_0f.Thm_GlobalTheory_T_invariant_bilinear_nontrivial_character
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.OffDiagVanish
namespace GlobalTheory.OffDiagVanish
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (ν : kˣ →* ℂˣ), n < d → GlobalTheory.SmGL.IsSmoothChar ν → GlobalTheory.SmGL.IsUnitaryChar ν → ν ≠ 1 →
    ∀ Bf : GlobalTheory.FullRankCoinv.fullRk k n d →ₗ[ℂ] GlobalTheory.FullRankCoinv.fullRk k n d →ₗ⋆[ℂ] ℂ,
      (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d), Ψ₁'.1 = GlobalTheory.FullRankCoinv.lact ν g Ψ₁.1 →
        Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) →
      (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ Ψ₁ Ψ₁' Ψ₂ Ψ₂' : GlobalTheory.FullRankCoinv.fullRk k n d,
        Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) →
      (∀ Ψ₁ Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d,
        (∀ (Y₁ Y₂ : Matrix (Fin n) (Fin d) k), Ψ₁.1 Y₁ ≠ 0 → Ψ₂.1 Y₂ ≠ 0 → ∀ a : GL (Fin n) k, Y₁ ≠ a.1 * Y₂) →
        Bf Ψ₁ Ψ₂ = 0) := by
  intro _ k _ _ _ _ n d ν _ _ hU hν Bf hG hH
  obtain ⟨ϖ, hϖ⟩ := GlobalTheory.SplitFlip.exists_isUnif (k := k)
  refine GlobalTheory.T.full_rank_box_separation k n d ϖ hϖ Bf ?_
  intro Y₁ Y₂ h₁ h₂ hD
  obtain ⟨i₀, j₀, g, h, hint, hrow, hcol, hcol2, hS⟩ := GlobalTheory.T.full_rank_normal_form_valuation k n d Y₁ Y₂ h₁ h₂ hD
  exact GlobalTheory.T.invariant_bilinear_double_coset k n d ν ϖ hϖ Bf hG hH Y₁ Y₂ g h
    (GlobalTheory.T.invariant_bilinear_nontrivial_character k n d ν ϖ hϖ hU hν Bf hG hH i₀ j₀ _ _ hint hrow hcol hcol2 hS)
end GlobalTheory.OffDiagVanish
