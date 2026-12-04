-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.muMax_le_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:41:07.429252+00:00
-- url     : https://prove2.me/submissions/d9bccb6d-3611-47f8-862d-75434482c952

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
import Theorems.hex_81.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_iSup_NC
import Theorems.hex_90.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_NC_orth
import Theorems.hex_27.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vv_finite_pos
import Theorems.hex_34.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rk_NC
import Theorems.hex_be.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rank_lattice_level_zero
import Theorems.hex_9d.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_NC_ne_bot
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9e.hex_e6.Thm_Formalism_L2_Col_hlat_orth_sum
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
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
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution : ∃ c, ((D.fm u).lat 0).muMax ≤ (withL ((D.fm u).lat 0) (NC CV c)).muMax := by
  classical
  have : Nonempty ((D.mem u).C.cls 0) := CV.ne
  have key := Formalism.L2.Col.hlat_orth_sum (A := (D.fm u).lat 0) (NC CV) ((D.fm u).lat_good 0).1
    (fun c => ((D.fm u).lat_good 0).2.1.map _) (NC_ne_bot CV) (NC_orth CV)
    (finrank D.what₂.LL (VV D.what₂.LL ((D.fm u).lam 0))) (vv_finite_pos D u).2 (rk_NC CV)
    (by rw [iSup_NC CV]; exact rank_lattice_level_zero CV)
  obtain ⟨c, hc⟩ := key.2
  rw [iSup_NC CV] at hc
  exact ⟨c, hc⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
