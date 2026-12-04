-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.allTied_thetaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:31:37.624605+00:00
-- url     : https://prove2.me/submissions/cac0aa5c-2acd-4007-9593-8386438b134b

import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_9f.hex_10.Def_Formalism_LocalToGlobal_BesselHermitianTheta_BesselUnipotentSubgroup
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab
variable {D : D7}
attribute [instance] Free.fjAdd Free.fjMod
variable {ψ : AddChar (AF D.host.F) ℂ}
variable (G : FormGaps D) (P : PerGaps ψ) (hE : ExpU D) (Om : WeilC ψ) (c : ChrIn D) (f : Free Om)
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hS : SpSig D) (hW : WittLow D) (hψ : IsStdChar D ψ (-1)) (h0 : TypZero D) (hA : TypAdd D)
    (hJ : FockCxEx D) (hD : PolAdd ψ) (hR : RealTied D) (A : ProvA) (hP : ProvisionCompatibility D A) :
    Nonempty (AllTied D (thetaOf D G P hE Om c f) A) :=
  ⟨allCompatibilitiesOf G P hE Om c f hS hW hψ h0 hA hJ hD hR A hP⟩
end Formalism.L2.Fam.ThC
