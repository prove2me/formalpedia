-- Prove2me | solution 1 for Formalism.L2.SG.FamDefs.stepFamC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:16:59.009373+00:00
-- url     : https://prove2.me/submissions/82ec7cf0-ce7a-457c-83fa-252ae2346472

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Theorems.hex_b2.hex_e8.Thm_Formalism_L2_SG_FamDefs_orbitFamilyIdentity_at_volume
import Theorems.hex_c8.hex_3f.Thm_Formalism_L2_SG_FamDefs_four_rank_add_seven_le_k
import Theorems.hex_ca.hex_bf.Thm_Formalism_L2_SG_FamDefs_famOKS_of
import Theorems.hex_20.hex_92.Thm_Formalism_L2_SG_NGLocModel_famOK_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.FamDefs
theorem _root_.solution (hG6 : ∀ D : D7, 4 * D.R.rS + 7 ≤ D.R.k → LocalLowerBoundAllCosets D.R.k D.R.rS 9) (hH : HTie) (hG5 : OrbitFamilyIdentityNonGeneric)
    (hW : WeightsNG) (hG4 : ProductStructureNonGeneric) (hE : ExistNG) : StepFamC := by
  intro Cg cb Cw cT CT C0
  obtain ⟨CSt, hCSt, a4, b4, h4⟩ := hG4 Cg cb Cw cT CT C0
  obtain ⟨aH, bH, hH2⟩ := hH Cg cb Cw cT CT C0
  obtain ⟨a5, b5, h5⟩ := hG5 Cg cb Cw cT CT C0
  obtain ⟨aW, bW, hW2⟩ := hW Cg cb Cw cT CT C0
  obtain ⟨aE, bE, hE2⟩ := hE Cg cb Cw cT CT C0
  refine ⟨9, CSt, hCSt, max a4 (max aH (max a5 (max aW aE))), max b4 (max bH (max b5 (max bW bE))),
    fun C' Cl e1 e2 D large₂ X Y u u' hc hb X0 ψ hT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hBk ν hν => ?_⟩
  have e1a : a4 ≤ C' := le_trans (le_max_left _ _) e1
  have e1b : aH ≤ C' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) e1
  have e1c : a5 ≤ C' := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) e1
  have e1d : aW ≤ C' := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) e1
  have e1e : aE ≤ C' := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) e1
  have e2a : b4 ≤ Cl := le_trans (le_max_left _ _) e2
  have e2b : bH ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) e2
  have e2c : b5 ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) e2
  have e2d : bW ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) e2
  have e2e : bE ≤ Cl := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) e2
  obtain ⟨s, hs1, hs0, hsb, htie⟩ :=
    h4 C' Cl e1a e2a D large₂ X Y u u' hc hb X0 ψ hT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hBk ν hν
  refine ⟨s, hs1, hs0, hsb, fun γ hγ S => ?_⟩
  obtain ⟨Fm, hFT, hRel, hTerm, hDs, hrw⟩ := hE2 C' Cl e1e e2e D large₂ X Y u u' hc (sc s ν) ν (fun _ => 0) γ hγ S
  have hG5Fm : OrbitFamilyIdentityAt Fm Fm.V0 := orbitFamilyIdentity_at_volume hFT (h5 C' Cl e1c e2c D large₂ X Y u u' hc (sc s ν) ν (fun _ => 0) γ hγ S Fm hFT)
  obtain ⟨hWpos, hWle⟩ := hW2 C' Cl e1d e2d D large₂ X Y u u' hc hb X0 ψ hT sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hBk
    (sc s ν) ν (fun _ => 0) γ hγ S Fm hFT hRel hTerm hG5Fm
  have hOKS := famOKS_of (NOf2 Y u u' (sc s ν) ν (fun _ => 0)) γ S _ (fun L => L.ampNG) Fm hFT
    hRel hTerm hDs hrw (hG6 D (four_rank_add_seven_le_k hc)) hG5Fm
    (hH2 C' Cl e1b e2b D large₂ X Y u u' hc _ _ _ γ Fm hFT) hWpos hWle (htie γ hγ S Fm hFT)
  exact ⟨Fm, (famOK_iff _ _ _ _ _ _).2 hOKS⟩
end Formalism.L2.SG.FamDefs
