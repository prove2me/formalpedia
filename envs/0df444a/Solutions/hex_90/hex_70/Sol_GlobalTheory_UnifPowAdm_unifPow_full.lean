-- Prove2me | solution 1 for GlobalTheory.UnifPowAdm.unifPow_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:20:09.840477+00:00
-- url     : https://prove2.me/submissions/10879855-ebe1-4315-a30e-c6cac35108c1

import Mathlib
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_f4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BoxLeOfComp
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_2d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZero
import Definitions.hex_5f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyLinearEquivOfRel
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxFamLinearIndependent
import Definitions.hex_92.hex_77.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ImportsBis
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalBoxSecGPre
import Definitions.hex_d6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RankAndGOfIsPowDeg
import Definitions.hex_11.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsBoxSecKOfPull
import Definitions.hex_15.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UniformisationPowerWithoutExpansionStatement
import Definitions.hex_8f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsFunctional
import Theorems.hex_0b.hex_09.Thm_GlobalTheory_UnifPowAdm_IsComb_trans
import Theorems.hex_93.hex_85.Thm_GlobalTheory_UnifPowAdm_box_multilinear
import Theorems.hex_62.hex_a2.Thm_GlobalTheory_UnifPowAdm_expBij_of_basis
import Theorems.hex_20.hex_51.Thm_GlobalTheory_UnifPowAdm_span_of_expBij
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_BoxExpansion_main
import Theorems.hex_1f.hex_08.Thm_GlobalTheory_BoxFamIndep_main
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_BoxFamScalar_main
import Theorems.hex_34.hex_d8.Thm_GlobalTheory_BoxFamily_exists_isBoxFam
import Theorems.hex_51.hex_7f.Thm_GlobalTheory_ExpInt_main
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_ExpZero_main
import Theorems.hex_e6.hex_e5.Thm_GlobalTheory_ExpandsBoxPre_main
import Theorems.hex_e1.hex_1b.Thm_GlobalTheory_ExpandsFracLinear_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_FamDimension_main
import Theorems.hex_50.hex_e4.Thm_GlobalTheory_GenericBoxSpan_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_9e.hex_96.Thm_GlobalTheory_PowTorusCoord_main
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_PowUnif_main
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_PowerThickIso_main
import Theorems.hex_e0.hex_91.Thm_GlobalTheory_PsiEvenBox_main
import Theorems.hex_f1.hex_d3.Thm_GlobalTheory_T_uniformisation_power_without_expansion
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_boxFam_linearIndependent
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_rank_and_g_of_isPowDeg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifPowAdm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.UnifPowAdm
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (R : Type) [CommRing R] [IsDomain R] (I : Ideal R)
    (hR : AdmBase R I) : UnifPowSt3 (R := R) (I := I) := by
  intro D A G _ _ U j D' A' G' _ _ pD pA pG
  obtain ⟨U', wL, H⟩ := GlobalTheory.T.uniformisation_power_without_expansion hL.globalFns R I j D D' A A' G G' pD pA pG U.toUnifPre
  have hexp : ∀ k : ℕ, 1 ≤ k → U'.ExpBij k := by
    intro k hk
    classical
    obtain ⟨hf, hd⟩ := GlobalTheory.FamDimension.main hL.globalFns hL.cube hL.square hL₂.secTwist R I D (FractionRing R) k hk
    obtain ⟨hf', hd'⟩ := GlobalTheory.FamDimension.main hL.globalFns hL.cube hL.square hL₂.secTwist R I D' (FractionRing R) k hk
    obtain ⟨hr, hg⟩ := rank_and_g_of_isPowDeg R j D.toPre D'.toPre pD
    obtain ⟨hex, hsp⟩ := GenericBoxSpan.main hL R I j D D' A A' G G' pD pA pG U' U.toUnifPre wL H k hk
    let b := Module.finBasisOfFinrankEq (FractionRing R) (Fam D.toPre (FractionRing R) k) hd
    choose σ hσ using fun l => ((U.expand k hk).2 (b l)).exists
    choose b' hb' using fun a : Fin j → Fin _ =>
      BoxFamily.exists_isBoxFam hL.globalFns R j D.toPre D'.toPre pD (FractionRing R) k (fun i => b (a i))
    choose σ' hσ' using fun a : Fin j → Fin _ => hex (fun i => σ (a i))
    have hli := boxFam_linearIndependent R j D.toPre D'.toPre pD (FractionRing R) k _ b b.linearIndependent b' hb'
    have hcard : Fintype.card (Fin j → Fin (k ^ (D.toPre.rank + D.toPre.P.g))) =
        Module.finrank (FractionRing R) (Fam D'.toPre (FractionRing R) k) := by
      rw [hd', hr, hg, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← mul_add, mul_comm]
    haveI : Nonempty (Fin (k ^ (D.toPre.rank + D.toPre.P.g))) := ⟨⟨0, pow_pos hk _⟩⟩
    refine expBij_of_basis U' k hR (basisOfLinearIndependentOfCardEqFinrank hli hcard) σ' (fun a => ?_) (fun s₀ => ?_)
    · rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      exact ExpandsBoxPre.main R I j D D' A A' G G' pD pA pG U' U.toUnifPre wL H k _ _ (fun i => hσ (a i)) _ _
        (hσ' a) (hb' a)
    · obtain ⟨n, c, s, s', hs, h₀⟩ := hsp s₀
      choose d hd using fun l i => span_of_expBij U.toUnifPre k (U.expand k hk) b σ hσ (s l i)
      exact ⟨_, IsComb.trans (c := c) (t := s') h₀ fun l =>
        box_multilinear U.LG.isLB pG wL k σ σ' hσ' (s l) (s' l) (hs l) (d l) (hd l)⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := H
  exact ⟨⟨U', hexp⟩, ⟨⟨⟨⟨h₁, wL, h₂, h₃, h₄⟩, h₅⟩, h₆⟩⟩⟩
end GlobalTheory.UnifPowAdm
