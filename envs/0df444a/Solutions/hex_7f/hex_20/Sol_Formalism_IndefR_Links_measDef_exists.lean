-- Prove2me | solution 1 for Formalism.IndefR.Links.measDef_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:06:17.885372+00:00
-- url     : https://prove2.me/submissions/267b3574-841a-492c-81e5-85218c97ded2

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
namespace Formalism.IndefR.Links
theorem _root_.solution (hLD : MeasLevDefExists D) (hFund : FundDomExists D) (V : HSp D)
    (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (hs : V.SigOK) (hd : V.IsDefinite) (hK : IsLevelA V K) :
    ∃ μ 𝓕, IsMeasDef V K μ 𝓕 := by
  obtain ⟨μ, hμ⟩ := hLD V hs hd K hK
  obtain ⟨𝓕, -, h𝓕⟩ := hFund V
  exact ⟨μ, 𝓕, hμ, h𝓕 μ⟩
end Formalism.IndefR.Links
