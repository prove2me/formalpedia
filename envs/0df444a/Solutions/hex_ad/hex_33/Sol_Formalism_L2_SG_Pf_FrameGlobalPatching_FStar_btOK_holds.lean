-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.btOK_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:52.578455+00:00
-- url     : https://prove2.me/submissions/eeb342b4-0bdc-421e-9fad-023d773cbad0

import Mathlib
import Definitions.hex_c6.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemOfBcPMem
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_43.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IotaFIntMem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_72.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocEqOfLocFEq
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Theorems.hex_53.hex_0f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_xlam_eq
import Theorems.hex_54.hex_2d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_z_prim
import Theorems.hex_5c.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_local_genus_exists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
variable {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
theorem solution : BtOK Zd u u' F0 what₂ := by
  intro _ γ Z F'₂ φ φ' Λ₂ hs
  obtain ⟨_, _, ⟨hlat, hloc⟩, _⟩ := hs
  have hprim : ∀ p, (locH Zd p).Prim (lattice₂ D Zd.M p Λ₂) (locF' Zd p (liftF F'₂)) := fun p =>
    (hloc p).1.1.2.2.1.1
  have hX : XLam Λ₂ (liftF F'₂) = XS D (liftF F'₂).fl := xlam_eq Zd (liftF F'₂) Λ₂ hlat hprim
  refine ⟨⟨fun P => ?_, z_prim Zd (liftF F'₂) Λ₂ hprim⟩, hX⟩
  obtain ⟨c, h1, h2, h3⟩ := PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.local_genus_exists D u' (liftF F'₂).fl P
  exact ⟨c, h1, h2, by rw [hX]; exact h3⟩
