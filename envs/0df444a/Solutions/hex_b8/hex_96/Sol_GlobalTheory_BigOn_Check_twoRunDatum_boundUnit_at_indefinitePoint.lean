-- Prove2me | solution 1 for GlobalTheory.BigOn.Check.twoRunDatum_boundUnit_at_indefinitePoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:39.311533+00:00
-- url     : https://prove2.me/submissions/53d0c7ea-c7c3-4a7d-a979-4ddb66c366a2

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_73.hex_1c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TwoRunDatumBoundUnitAtIndefinitePoint
import Theorems.hex_f0.hex_a1.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_f_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_75.hex_e8.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_eps_eq
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_9b.hex_08.Thm_Formalism_MainNotions_G_CountingStatementReduction_eps_eq
import Theorems.hex_03.hex_b2.Thm_Formalism_MainNotions_Lnk_Nc_eq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
namespace GlobalTheory.BigOn.Check
theorem _root_.solution {Pm : ParameterChoice' D L} (Tp : ParamsT D L Pm) (r : TwoRuns p.T p.P.Gp) {c : OnConst} (O : Obj p c)
    (h : RecAt p Tp r O) (C CH : ℝ) : ErrorConstantMatchesDefinition ((R2 p).num (F2 p) C CH) O C ∧ O.b = L.sc.b := by
  obtain ⟨st, hd⟩ := h.1.depth
  letI := hostAlg D
  have hb : O.b = L.sc.b := by
    unfold OnObj.b OnObj.xe
    rw [hd.x_eq, hd.eps_eq]; rfl
  refine ⟨fun j => ?_, hb⟩
  change C * (L.sc.x ^ L.sc.eps * ((D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.x ^ L.sc.eps + L.Nc)) = C * O.E1u
  unfold OnObj.E1u OnObj.B0
  rw [L_eq, hb, h.1.Nc_eq, hd.f_eq, hd.m_eq]
  unfold OnObj.xe
  rw [hd.x_eq, hd.eps_eq]
end GlobalTheory.BigOn.Check
