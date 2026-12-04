-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.muHv_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:13.485485+00:00
-- url     : https://prove2.me/submissions/215c76cb-9add-4cbb-a25b-f6beb9e6bd16

import Mathlib
import Definitions.hex_b3.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPlace
import Definitions.hex_87.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdExactHolds
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Theorems.hex_08.hex_50.Thm_Formalism_L2_SG_Pf_NcReal_JX_hLoc_eq
import Theorems.hex_5b.hex_f1.Thm_Formalism_L2_SG_Pf_NcReal_JX_compact_HLoc
import Theorems.hex_65.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ee
import Theorems.hex_1a.hex_15.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ff
import Theorems.hex_75.hex_84.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ef
import Theorems.hex_6a.hex_9f.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ww
import Theorems.hex_77.hex_71.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ew
import Theorems.hex_3c.hex_eb.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_fw
import Theorems.hex_a7.hex_35.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_ez
import Theorems.hex_9c.hex_fd.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_fz
import Theorems.hex_5b.hex_37.Thm_Formalism_L2_SG_Pf_NcReal_JX_frame_real_z_z_eq_neg
import Theorems.hex_73.hex_5b.Thm_Formalism_L2_SG_Pf_NcReal_JX_fX_zw
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_Tw_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) :
    ProductExactness.muHv X u v Set.univ ≠ 0 ∧ ProductExactness.muHv X u v Set.univ ≠ ⊤ := by
  obtain ⟨⟨m1, m2, m3, m4⟩, m5⟩ := ProductExactness.muHv_haar X u v
  have hK := compact_HLoc (nX X) (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (ProductExactness.zV X u v)
    (ProductExactness.Tw_pos u) (fX_ee X v) (fX_ff X v) (fX_ef X v) (fX_ww X u v) (fX_ew X u v)
    (fX_fw X u v) (fX_ez X u v) (fX_fz X u v) (frame_real_z_z_eq_neg X u v) (fX_zw X u v)
  rw [hLoc_eq] at hK
  refine ⟨fun h0 => m2 (Measure.measure_univ_eq_zero.1 h0), ?_⟩
  have hsplit : ProductExactness.muHv X u v Set.univ ≤
      ProductExactness.muHv X u v (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.HLoc (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (ProductExactness.zV X u v)) +
        ProductExactness.muHv X u v (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.HLoc (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (ProductExactness.zV X u v))ᶜ := by
    rw [← Set.union_compl_self (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.HLoc (X.B.I.ε v) (eV X v) (ProductExactness.pV X v)
      (ProductExactness.zV X u v))]
    exact measure_union_le _ _
  have m3' : ProductExactness.muHv X u v
      (Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.HLoc (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (ProductExactness.zV X u v))ᶜ = 0 := m3
  rw [m3', add_zero] at hsplit
  exact (lt_of_le_of_lt hsplit (hK.measure_lt_top)).ne
end Formalism.L2.SG.Pf.NcReal.JX
