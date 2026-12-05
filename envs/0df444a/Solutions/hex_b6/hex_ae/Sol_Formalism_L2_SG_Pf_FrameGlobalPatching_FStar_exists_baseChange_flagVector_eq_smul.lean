-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.exists_baseChange_flagVector_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:16.763387+00:00
-- url     : https://prove2.me/submissions/dfeeef8f-f4f9-4928-be55-25aa30f3d0f5

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Theorems.hex_95.hex_c4.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_frFac_unit
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_frame_cs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section LocalXS
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
private theorem portHelperb16dfa8f538c {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') (b : Fin (D.R.rS + 1)) :
    locF' Zd p F' b = uF Zd p b • baseChange₂ D p (frame F' b) := rfl
end LocalXS
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
end
end


section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
private theorem portHelper6b3d5a76aad8 (p : PlF D) (a : Fin (D.R.rS + 1)) : sgnP D p a * sgnP D p a = 1 := by
  unfold sgnP
  split
  · rename_i sg _
    rw [← map_mul]
    have h : (((-1 : (D.s.atP p).Fp) ^ (D.R.rS - a.val), (1 : (D.s.atP p).Fp)) *
        ((-1) ^ (D.R.rS - a.val), 1) : (D.s.atP p).Fp × (D.s.atP p).Fp) = 1 := by
      ext <;> simp [← mul_pow]
    rw [h, map_one]
  · exact one_mul 1
end Formalism.L2.SG.TermLoc
end
end


section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
private theorem portHelper636d68c2de7a (p : PlF D) (b : Fin (D.R.rS + 1)) : sgnP' D p b * sgnP' D p b = 1 := by
  unfold sgnP'
  split
  · exact Formalism.L2.SG.TermLoc.portHelper6b3d5a76aad8 p b
  · rw [← mul_pow]; simp
end Formalism.L2.SG.TermLoc
end
end


section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section LocalXS
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
private theorem portHelpere8c71e8e7a3f (b : Fin (D.R.rS + 1)) : IsUnit (uF Zd p b) := (show IsUnit (sgnP' D p b) from ⟨⟨_, _, Formalism.L2.SG.TermLoc.portHelper636d68c2de7a p b, Formalism.L2.SG.TermLoc.portHelper636d68c2de7a p b⟩, rfl⟩).mul (frFac_unit Zd p b)
end LocalXS
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
end
end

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism.L2.SG.Pf.AtPt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem solution {T' : D.host.E} (F' : LFlag (VS D) D.R.rS T') (a : Fin D.R.rS) :
    ∃ w : (D.s.atP p).Ep, baseChange₂ D p (F'.fl.e a) = w • locF' Zd p F' a.castSucc := by
  obtain ⟨U, hU⟩ := Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.portHelpere8c71e8e7a3f Zd p a.castSucc
  refine ⟨((U⁻¹ : (D.s.atP p).Epˣ) : (D.s.atP p).Ep), ?_⟩
  rw [Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.portHelperb16dfa8f538c, ← hU, smul_smul, Units.inv_mul, one_smul, frame_cs]
