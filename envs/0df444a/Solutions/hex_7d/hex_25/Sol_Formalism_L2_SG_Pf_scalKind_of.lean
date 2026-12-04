-- Prove2me | solution 1 for Formalism.L2.SG.Pf.scalKind_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:20:24.002059+00:00
-- url     : https://prove2.me/submissions/0fa98ac9-0b67-4a08-b10f-3b5645d2813d

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Theorems.hex_ec.hex_b8.Thm_Formalism_L2_SG_Pf_ScalKindPf_scalarZeta
import Theorems.hex_2f.hex_f1.Thm_Formalism_L2_SG_Pf_ScalKindPf_cell_of_at
import Theorems.hex_ae.hex_f2.Thm_Formalism_L2_SG_Pf_ScalKindPf_kind_eq
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_66.hex_31.Thm_Formalism_L2_SG_Closed_ScalarDr_holds
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (hrows : IsRowReps D F0 what₂) :
    ScalKind u u' F0 what₂ := by
  intro γ γ' w w' hγ hγ' ⟨P, hP1, hP2, hsp⟩
  subst hP1 hP2
  have hat1 : AtPt P.lam (lf D F0) (PD D P.lam (lf D F0) u') (mk P.lam (lf D F0) _ P.fst) w := hγ.2
  have hat2 : AtPt P.lam (lf D F0) (PD D P.lam (lf D F0) u') (mk P.lam (lf D F0) _ P.snd) w' := hγ'.2
  have hc1 := ScalKindPf.cell_of_at hrows P.mem P.fst hat1
  have hc2 := ScalKindPf.cell_of_at hrows P.mem P.snd hat2
  rw [ScalKindPf.kind_eq hc1, ScalKindPf.kind_eq hc2]
  have hDr := Formalism.L2.SG.Closed.ScalarDr_holds D u u' F0 what₂ hrows P hsp
  have hZ := ScalKindPf.scalarZeta u u' F0 what₂ hrows P hsp
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hDr.1 h1) h2
  · exact absurd (hDr.2 h2) h1
  · rw [Option.some.injEq, div_eq_div_iff h1 h2]
    exact hZ
end Formalism.L2.SG.Pf
