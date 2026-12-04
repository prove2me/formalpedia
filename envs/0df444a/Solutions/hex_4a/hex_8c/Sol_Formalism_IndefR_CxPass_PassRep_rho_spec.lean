-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.rho_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:38.015721+00:00
-- url     : https://prove2.me/submissions/6921f32f-ff4d-4db2-ab05-23c2e1e097b2

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_2d.hex_31.Thm_Formalism_IndefR_CxPass_PassRep_relK
import Theorems.hex_2d.hex_0b.Thm_Formalism_IndefR_CxPass_PassRep_rho_y
import Theorems.hex_72.hex_e5.Thm_Formalism_IndefR_CxPass_PassRep_iCg_of_y

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution {s : ℕ} (H : I.Hyp s) (g : G) (x : Fin I.Sg.D → K) :
    I.iCg (cpt I.A.fam.base.v0.embedding ((I.ρf g).mulVec x)) =
      I.gE g (I.iCg (cpt I.A.fam.base.v0.embedding x)) :=
  (relK _ I.iCg ((I.gE g).comp I.iCg) H.h2g.1 fun x => by
    obtain ⟨y, hy⟩ := rho_y I H g x
    exact ⟨y, iCg_of_y I H g x y hy⟩).2 x
end Formalism.IndefR.CxPass.PassRep
