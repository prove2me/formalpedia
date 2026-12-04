-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.rho_cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:46:16.383458+00:00
-- url     : https://prove2.me/submissions/704f98ed-efe9-42e7-b923-0e1beb26f1b8

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_4f.hex_1c.Thm_Formalism_IndefR_CxPass_PassRep_actMat_coord
import Theorems.hex_2d.hex_0b.Thm_Formalism_IndefR_CxPass_PassRep_rho_y
import Theorems.hex_72.hex_e5.Thm_Formalism_IndefR_CxPass_PassRep_iCg_of_y
import Theorems.hex_4a.hex_8c.Thm_Formalism_IndefR_CxPass_PassRep_rho_spec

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
    cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) ((I.ρf g).mulVec x) =
      ((I.A.fam.R I.A.fam.base.μ0).S.actMat (I.A.fam.R I.A.fam.base.μ0).r g).mulVec
        (cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) x) := by
  obtain ⟨y, hy⟩ := rho_y I H g x
  have e : (I.ρf g).mulVec x = y :=
    cpt_injective _ (H.h2g.1 ((rho_spec I H g x).trans (iCg_of_y I H g x y hy).symm))
  rw [e, actMat_coord]
  have hy' : (I.A.fam.R I.A.fam.base.μ0).S.basis.equivFun.symm
      (cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) y) =
      (I.A.fam.R I.A.fam.base.μ0).r g ((I.A.fam.R I.A.fam.base.μ0).S.basis.equivFun.symm
        (cv (I.A.fam.R I.A.fam.base.μ0) ⟨I.A.fam.X, ⊥, 1⟩ (I.X.zs.Z I.A.fam.base.μ0) x)) := hy
  rw [← hy', LinearEquiv.apply_symm_apply]
end Formalism.IndefR.CxPass.PassRep
