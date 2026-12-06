-- Prove2me | solution 2 for GlobalTheory.Unfold.IotaGlob.of_mem_iota2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:28.578563+00:00
-- url     : https://prove2.me/submissions/dffd5845-5de5-4f4b-972b-7f8fe9fed1f7

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_98.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalGraphEqOfLocalIotaAgree
import Theorems.hex_ca.hex_92.Thm_GlobalTheory_Unfold_IotaGlob_mem_iota
import Theorems.hex_cb.hex_20.Thm_GlobalTheory_Unfold_IotaGlob_of_mem_iota
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.IotaGlob
variable {D : D7}
namespace GlobalTheory.Unfold.IotaGlob
theorem _root_.solution (Z : LocDat D) (p : PlF D) (g : Loc.SplitG (Z.M p).L) (L₁ L₂ : Submodule (Z.M p).L.O (Vp D p))
    (f f' : Fin (D.R.rS + 1) → Vp D p) (T T' : (D.s.atP p).Fp) (x' x : Vp D p)
    (hx' : x' ∈ (locH Z p).perp ((locH Z p).X f')) (hx : x ∈ (locH Z p).perp ((locH Z p).X f))
    (hI : (locH Z p).iotaGraph g ⟨L₁, f, f', T, T'⟩ = (locH Z p).iotaGraph g ⟨L₂, f, f', T, T'⟩)
    (h1 : x' ∈ L₁) (h2 : x ∈ L₁)
    (h3 : x - x' ∈ (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) L₁) :
    ∃ y' y : Vp D p, y' ∈ L₂ ∧ y ∈ L₂ ∧
      y - y' ∈ (locH Z p).smulLat (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (g.q : (D.s.atP p).Fp)) L₂ ∧
      x' - y' ∈ (locH Z p).X f' ∧ x - y ∈ (locH Z p).X f := by
  have h := mem_iota Z p g L₁ f f' T T' ⟨x', hx'⟩ ⟨x, hx⟩ h1 h2 h3
  rw [hI] at h
  obtain ⟨y', y, h1, h2, h3, h4, h5⟩ := of_mem_iota Z p g L₂ f f' T T' ⟨x', hx'⟩ ⟨x, hx⟩ h
  exact ⟨y', y, h1, h2, h3, h4, h5⟩
end GlobalTheory.Unfold.IotaGlob
