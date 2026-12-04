-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Sinf.muN_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:26:26.747682+00:00
-- url     : https://prove2.me/submissions/c1deab18-e7ca-404e-ad2c-88c3764526f8

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_89.hex_01.Thm_Formalism_L2_SG_Pf_Sinf_rightInv_of_lattice
import Theorems.hex_a7.hex_f9.Thm_Formalism_L2_SG_Pf_Sinf_isClosed_ninfU
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_9a.hex_74.Thm_Formalism_L2_SG_Pf_NOsub_coe
import Theorems.hex_38.hex_b2.Thm_Formalism_L2_SG_Pf_NOsub_discrete
import Theorems.hex_0e.hex_54.Thm_Formalism_L2_SG_Pf_noCount_holds
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Sinf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.Sinf
theorem _root_.solution (hNO : NOCocompact X u) :
    ∀ t ∈ X.NinfU u, (X.muN u).map (fun y => y * t) = X.muN u := by
  have hK := Formalism.L2.SG.Closed.level_subgroup_is_group X
  haveI := NOsub_discrete X u hK
  obtain ⟨C, hC, hcov⟩ := hNO
  have hle : NOsub X u hK ≤ NinfSub X.eR (X.zR u) := by
    intro s hs
    have h' : s ∈ NOinf X u := by rw [← NOsub_coe X u hK]; exact hs
    obtain ⟨γ, -, rfl, h1, -⟩ := h'
    exact h1
  have hcount : ((NOsub X u hK : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf).Countable := by
    rw [NOsub_coe]; exact noCount_holds X u
  refine rightInv_of_lattice (NinfSub X.eR (X.zR u)) (isClosed_ninfU X u) (X.muN u) (X.muN_haar u).1
    (X.muN_haar u).2.1 (X.muN_haar u).2.2.1 (X.muN_haar u).2.2.2 (NOsub X u hK) hle hcount C hC ?_
  intro x hx
  obtain ⟨s, hs, c, hc, rfl⟩ := hcov x hx
  refine ⟨s, ?_, c, hc, rfl⟩
  rw [← SetLike.mem_coe, NOsub_coe]; exact hs
end Formalism.L2.SG.Pf.Sinf
