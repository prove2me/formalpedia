-- Prove2me | solution 1 for GlobalTheory.BigOn.splitPartFace_baseLevel_jw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:14:15.541468+00:00
-- url     : https://prove2.me/submissions/f56c18d2-47f8-43c1-a89d-9fc21caf8fa8

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharacterUpdateOfWeakRealisation
import Definitions.hex_b9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartNonzeroIndexPlacesTwisted
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_bd.hex_a1.Thm_GlobalTheory_CharRealise_toCx3_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory.CharRealise
open Formalism.DivisionValues
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ} (p : PtAt ex Csz)
set_option maxHeartbeats 4000000
namespace GlobalTheory.BigOn
theorem _root_.solution (i : Fin D.R.m) (w : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    jw ((lv (p.F.fc (p.R.toCx3 p.F).zs) false).HT i p.P.A3.A.μ0) w ((lv (p.F.fc (p.R.toCx3 p.F).zs) false).Tl i p.P.A3.A.μ0) =
      jw ((lv ((F2 p).fc (p.R.toRealDat.toCx (F2 p)).zs) false).HT i p.P.A3.A.μ0) w
        ((lv ((F2 p).fc (p.R.toRealDat.toCx (F2 p)).zs) false).Tl i p.P.A3.A.μ0) := by
  rw [toCx3_eq_one p.R p.F p.phsOne]
  rfl
end GlobalTheory.BigOn
