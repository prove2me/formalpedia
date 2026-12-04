-- Prove2me | solution 1 for Formalism.IndefR.Links.kerYQ_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:22.070664+00:00
-- url     : https://prove2.me/submissions/37ab7046-ff17-4abd-9f11-281cc01b1279

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_52.hex_d1.Thm_Formalism_IndefR_Links_RealDat_preliminary_of_vacuum_update
import Theorems.hex_a9.hex_fe.Thm_Formalism_IndefR_Links_kerY_args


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
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution (hI : Inputs D) (hF : SeedFacts D A Ks F) (Q : RealDat D A Ks → Prop)
    (hQ3 : ∀ R ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, Q R → Q (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th))
    (R : RealDat D A Ks) (h : R.Pre1 F) (hq : Q R) : ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.KerY ∧ Q R' := by
  obtain ⟨ωY, ωX, vac, vacX, vY, vX, hk⟩ := kerY_args hI.weil hI.vac hI.stepVec hI.ptStable hI.cartan hI.selfDual hI.vecTheta hF R h
  exact ⟨_, RealDat.preliminary_of_vacuum_update h _ _ _ _ _ _ _ _ _ _ _, hk, hQ3 _ _ _ _ _ _ _ _ _ _ _ _ hq⟩
end Formalism.IndefR.Links
