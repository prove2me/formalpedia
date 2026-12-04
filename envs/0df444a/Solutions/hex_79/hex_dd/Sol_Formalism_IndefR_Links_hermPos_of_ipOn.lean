-- Prove2me | solution 1 for Formalism.IndefR.Links.hermPos_of_ipOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:59:39.42903+00:00
-- url     : https://prove2.me/submissions/81c413bf-e151-4369-84e5-0fa8ff5e7fec

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
open Formalism.IndefR.PeterssonHilbertSpace
variable {X : Type} [AddCommGroup X] [Module ℂ X]
namespace Formalism.IndefR.Links
theorem _root_.solution {C : Submodule ℂ X} {ip : X → X → ℂ} (h : Bridge.IPOnG C ip) : IsHermPos C ip :=
  ⟨h.fd, h.add, h.smul, h.herm, h.pos⟩
end Formalism.IndefR.Links
