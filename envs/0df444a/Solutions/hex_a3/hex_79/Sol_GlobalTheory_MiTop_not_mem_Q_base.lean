-- Prove2me | solution 1 for GlobalTheory.MiTop.not_mem_Q_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:10.202594+00:00
-- url     : https://prove2.me/submissions/06d01f28-deb6-457c-9b1c-518db3e19704

import Mathlib
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotBadPrimeBase
import Definitions.hex_f6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqZeroOfRootOfSUnitRatio
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeSaw GlobalTheory.Fam
open GlobalTheory GlobalTheory.MiTop
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Yd cX} {W : RealPack ex} {u : D.what₂.Word} (f : FamCh W u)
variable (W)
namespace GlobalTheory.MiTop
theorem _root_.solution (PP : HeightOneSpectrum (𝓞 D.host.E)) : PP ∉ (pk W).Q W.P.A3.A.μ0 := by
  intro hP
  have lev := W.Q.charW.base.lev
  refine (lev.Q_ram _ PP).2 (Or.inl hP) fun x _ => ?_
  rw [show W.Q.Rl.xiH W.P.A3.A.μ0 = 1 from lev.xi_base]
  rfl
end GlobalTheory.MiTop
