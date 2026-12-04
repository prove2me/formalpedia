-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.GEquiv.th_of_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:41.855035+00:00
-- url     : https://prove2.me/submissions/62fd0496-180d-4bb0-a2c4-47a8cbb7efc7

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Theorems.hex_77.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TranslateRepresentations_IsTransRep_eq_of_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
namespace GEquiv
theorem _root_.solution (h : GEquiv R) (t : T) (hinj : Function.Injective (R.HX t).e) (g : G) (x x' : (R.HX t).H)
    (hx : IsTranslate D.sp.X' R.βX (R.datXt t) (R.eG g) ((R.HX t).e x) ((R.HX t).e x')) :
    R.Th t x' = R.gE g (R.Th t x) := by
  unfold GEquiv at h
  refine (h.1 t).elim fun ρ hh => ?_
  have hρ := hh.1
  have hc := hh.2
  unfold IsActX at hρ
  have e : x' = ρ g x := IsTransRep.eq_of_translate (V := D.sp.X') (β := R.βX) (L := R.datXt t) (eG := R.eG) hinj hρ hx
  rw [e]
  exact hc g x
end GEquiv
end GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
