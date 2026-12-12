-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.posU_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:57.35666+00:00
-- url     : https://prove2.me/submissions/6372ce75-5e00-42a0-a5f4-23df8cc2301f

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Definitions.hex_cd.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemLin
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_NormalSetCounting_ll_between
import Theorems.hex_cf.hex_15.Thm_Formalism_MainNotions_Proposition5Numerics_frame_end_lt_next_start


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G3 Formalism.MainNotions.G.GLWeightTheory
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {p : ℕ} {O : Type} [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hT : TieS Fr Dt) (j : ZMod J) (i : Fin (Dt.nch j)) :
    Fr.fr (segZ j - 1) (r - 1) < posU Fr (Dt.nL j) (segZ j) i.val ∧
      posU Fr (Dt.nL j) (segZ j) i.val ≤ Fr.fr (segZ j) 0 := by
  have hi : i.val < Dt.nL j + 1 := by have := i.isLt; have h2 := hT.2.2.2.2.1 j; omega
  unfold posU
  split_ifs with h
  · have := Formalism.MainNotions.NormalSetCounting.ll_between (Fr := Fr) (nL := Dt.nL) hT.2.1 j ⟨i.val, h⟩
    exact ⟨this.1, this.2.le⟩
  · rw [show i.val - Dt.nL j = 0 by omega]
    exact ⟨Formalism.MainNotions.Proposition5Numerics.frame_end_lt_next_start hV (segZ j), le_rfl⟩
end Formalism.MainNotions.TraceSpectra
