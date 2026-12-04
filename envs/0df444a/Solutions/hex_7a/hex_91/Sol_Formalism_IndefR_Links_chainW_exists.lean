-- Prove2me | solution 1 for Formalism.IndefR.Links.chainW_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:30:06.423139+00:00
-- url     : https://prove2.me/submissions/1e67f37e-3709-44fc-83f0-49df9d118d71

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_52.hex_d1.Thm_Formalism_IndefR_Links_RealDat_preliminary_of_vacuum_update
import Theorems.hex_bd.hex_46.Thm_Formalism_IndefR_Links_orZero_exists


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
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Links
theorem _root_.solution (Q : RealDat D A Ks → Prop)
    (hQ3 : ∀ R ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, Q R → Q (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th))
    (R : RealDat D A Ks) (h : R.Pre1 F) (hK : R.KerY) (hq : Q R) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ R'.IsChainW ∧ R'.FullY ∧ Q R' := by
  choose ItY hY using fun k => orZero_exists (R.PItY k)
  obtain ⟨ItX, hX⟩ := orZero_exists R.PItX
  let R1 := R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX R.ioY R.ioX R.Th
  choose ioY hioY using fun t k => orZero_exists (R1.PIoY t k)
  choose ioX hioX using fun t => orZero_exists (R1.PIoX t)
  let R2 := R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX ioY ioX R.Th
  choose Th hTh using fun t => orZero_exists (R2.PTh t)
  exact ⟨R.upd3 R.ωY R.ωX R.vac R.vacX R.vY R.vX ItY ItX ioY ioX Th, RealDat.preliminary_of_vacuum_update h _ _ _ _ _ _ _ _ _ _ _,
    ⟨fun t k hk => (hK.1.1 t k hk).datum, fun t => (hK.1.2 t).datum, hK.2.1, hK.2.2.1, hK.2.2.2.1,
      hK.2.2.2.2, fun k _ => hY k, hX, fun t k _ => hioY t k, hioX, hTh⟩, hK.1, hQ3 _ _ _ _ _ _ _ _ _ _ _ _ hq⟩
end Formalism.IndefR.Links
