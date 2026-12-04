-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.NumDef.ijIdx_eq_can
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:26.024807+00:00
-- url     : https://prove2.me/submissions/489e3073-b78c-4979-a4f7-6049878951d1

import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFactorisationScalarReferenceTupleEqOne
import Theorems.hex_64.hex_7e.Thm_GlobalTheory_Mem_R3_Rw_NumDef_lidx_map_inj
import Theorems.hex_9a.hex_cf.Thm_GlobalTheory_Mem_R3_Rw_NumDef_lat_map
import Theorems.hex_dc.hex_8c.Thm_GlobalTheory_Mem_R3_Rw_NumDef_th_map
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.NumDef
attribute [local instance] modMj modLL
variable (D : D7) (X : DivX D)
namespace GlobalTheory.Mem.R3.Rw.NumDef
theorem _root_.solution (μ : D.what₂.Tup) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (w : D.what₂.places.Pl) :
    Idx.IjIdx X μ j w = ijCan D.what₂ μ j (D.plEq w).asIdeal := by
  unfold Idx.IjIdx ijCan
  rw [← lat_map D X j h1 h2, ← th_map D X μ j h1 h2, lidx_map_inj _ _ (Idx.jM_inj X j)]
  rintro s y hs ⟨a, ha⟩
  have hs0 : (s : D.what₂.LL) ≠ 0 := by
    intro h0
    apply hs
    have : s = 0 := RingOfIntegers.coe_eq_zero_iff.1 h0
    rw [this]
    exact zero_mem _
  refine ⟨(s : D.what₂.LL)⁻¹ • a, ?_⟩
  have ha' : X.jM j a = D.what₂.embLL (s : D.what₂.LL) • y := ha
  show X.jM j ((s : D.what₂.LL)⁻¹ • a) = y
  rw [LinearMap.map_smulₛₗ, ha', smul_smul, ← map_mul, inv_mul_cancel₀ hs0, map_one, one_smul]
end GlobalTheory.Mem.R3.Rw.NumDef
