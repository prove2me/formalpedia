-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgCOBlock.L_lF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:42.718952+00:00
-- url     : https://prove2.me/submissions/1a4e5876-346a-4c28-b807-6e19f0e8ea2c

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_ca.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteTypeAlgebraCommonEigencharacterStatement
import Definitions.hex_74.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantCoefficientsExpansionStatement
import Definitions.hex_76.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CapelliPolynomialPermutationMatchStatement
import Definitions.hex_fb.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SumOfLevelSizesEqStatement
import Definitions.hex_18.hex_66.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSumStatement
import Definitions.hex_3a.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifferenceStatement
import Definitions.hex_83.hex_28.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegreeStatement
import Definitions.hex_a1.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundaryStatement
import Definitions.hex_bb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentationStatement
import Definitions.hex_4d.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HighestWeightClassBoundaryAndWeightStatement
import Definitions.hex_2a.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FreeAlgebraActionOnSubquotientStatement
import Definitions.hex_ca.hex_dd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LevelWeightSumBoundStatement
import Definitions.hex_62.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SubChar
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6d.hex_f0.Thm_GlobalTheory_T_levi_action_commutes_with_total_boundary
import Theorems.hex_67.hex_fe.Thm_GlobalTheory_T_levi_action_is_gl_representation
import Theorems.hex_80.hex_2c.Thm_GlobalTheory_T_levi_action_preserves_support_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
namespace GlobalTheory.CompanionTheory.RgCOBlock
theorem _root_.solution : ∀ (n : ℕ) (lev : Fin n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V), Monotone lev → GlRel E →
    ∀ (x : Cn n V), SuppIn (inU lev) x →
      (∀ p q, lev p = lev q → SuppIn (inU lev) (lF E p q x) ∧
        (∀ j, Deg j x → Deg j (lF E p q x)) ∧ lF E p q (bd (allT n) E x) = bd (allT n) E (lF E p q x)) ∧
      ∀ p q r v, lev p = lev q → lev r = lev v →
        lF E p q (lF E r v x) - lF E r v (lF E p q x) =
          (if q = r then lF E p v x else 0) - (if v = p then lF E r q x else 0) := by
  intro n lev V _ _ E hm hE x hx
  refine ⟨fun p q hpq => ?_, fun p q r v h1 h2 => GlobalTheory.T.levi_action_is_gl_representation n lev V E hm hE x hx p q r v h1 h2⟩
  obtain ⟨a, b⟩ := GlobalTheory.T.levi_action_preserves_support_degree n lev V E hm x hx p q hpq
  exact ⟨a, b, GlobalTheory.T.levi_action_commutes_with_total_boundary n lev V E hm hE x hx p q hpq⟩
end GlobalTheory.CompanionTheory.RgCOBlock
