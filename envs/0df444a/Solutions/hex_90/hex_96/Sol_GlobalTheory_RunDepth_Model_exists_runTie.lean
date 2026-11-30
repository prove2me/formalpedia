-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.exists_runTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:45.876887+00:00
-- url     : https://prove2.me/submissions/64e30fe7-21db-4ac6-98ae-c6a25a53217b

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_RunDepth_Model_runTie_retie
import Theorems.hex_26.hex_39.Thm_GlobalTheory_RunDepth_Model_hostMap_conj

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
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (ι : Bs.J → ℕ) (hι : ∀ j, InR D (ι j)) :
    letI := Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeR.barStar T.Q.H
    letI := (intMap T).toAlgebra
    haveI := intMap_integral T
    letI := (hostMap D).toAlgebra
    RunTie T EX Tp hK (retie T EX Tp hK O ι) ι := by
  letI := Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeR.barStar T.Q.H
  letI := (intMap T).toAlgebra
  haveI := intMap_integral T
  letI := (hostMap D).toAlgebra
  exact runTie_retie T EX Tp hK O ι hι (fun _ => rfl) (hostMap_conj T)
end GlobalTheory.RunDepth.Model
