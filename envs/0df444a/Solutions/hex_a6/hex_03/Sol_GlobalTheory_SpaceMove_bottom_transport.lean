-- Prove2me | solution 1 for GlobalTheory.SpaceMove.bottom_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:14:37.952727+00:00
-- url     : https://prove2.me/submissions/b320940e-15d7-41f3-a4e0-cfad6655afa9

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
import Theorems.hex_8d.hex_cc.Thm_GlobalTheory_SpaceMove_const_iff
import Theorems.hex_61.hex_a4.Thm_GlobalTheory_SpaceMove_is_iff
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_SpaceMove_move
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}
namespace GlobalTheory.SpaceMove
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (i j : Fin D.R.m)
    (A A' WW : HSp D) (X : Tri T A A' WW) (B B' WW₁ : HSp D) (Y : Tri T B B' WW₁),
    IsBottomTri W i j X → IsBottomTri W i j Y →
    ∃ X₁ : Tri T B B' WW₁, IsBottomTri W i j X₁ ∧ ∀ c : T → ℂ, X₁.IsConst W.ψ W.θ c → X.IsConst W.ψ W.θ c := by
  intro D T L sc G W i j A A' WW X B B' WW₁ Y hX hY
  have h1 : A.rank = B.rank := hX.rank.trans hY.rank.symm
  have h2 : A'.rank = B'.rank := hX.rank'.trans hY.rank'.symm
  have h3 : WW.rank = WW₁.rank := hX.is.rank.symm.trans (by rw [h1, h2]; exact hY.is.rank)
  obtain ⟨X₁, s1, s2, s3, hi, hc⟩ := move (triTo X) B.gram B'.gram WW₁.gram h1 h2 h3 hY.std.1 hY.std'.1 hY.stdW.1
    hX.std hX.std' hX.stdW W.ψ W.θ _ _ _ _ ((is_iff X _ _ _ _ _ _).1 hX.is)
  exact ⟨triOf X₁, ⟨hY.rank, hY.rank', s1, s2, s3, (is_iff (triOf X₁) _ _ _ _ _ _).2 hi⟩,
    fun c h => (const_iff X _ _ c).2 (hc c ((const_iff (triOf X₁) _ _ c).1 h))⟩
end GlobalTheory.SpaceMove
