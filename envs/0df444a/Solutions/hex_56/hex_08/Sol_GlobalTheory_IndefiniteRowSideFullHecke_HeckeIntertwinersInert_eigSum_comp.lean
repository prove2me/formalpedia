-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.eigSum_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:36.890856+00:00
-- url     : https://prove2.me/submissions/224dd6ec-f310-4942-a31e-ed7f300cf156

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Theorems.hex_7e.hex_a0.Thm_Formalism_L2_Col_eigAt_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
theorem _root_.solution {V I J : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {op : I → Module.End ℂ V}
    (hc : Col.PairComm op) (φ : J → I) (C : (J → ℂ) → Prop) :
    Col.eigSum op (fun x => C fun j => x (φ j)) = Col.eigSum (fun j => op (φ j)) C := by
  have hle : ∀ C' : (J → ℂ) → Prop,
      Col.eigSum op (fun x => C' fun j => x (φ j)) ≤ Col.eigSum (fun j => op (φ j)) C' := fun C' =>
    iSup₂_le fun x hx => le_trans (le_iInf fun j => Col.eigAt_le op x (φ j))
      (Col.eigAt_le_eigSum (op := fun j => op (φ j)) (C := C') (x := fun j => x (φ j)) hx)
  have hs : Col.SplitOver op := fun i => Module.End.iSup_maxGenEigenspace_eq_top (op i)
  have h1 := Col.isCompl_eigSum hc hs fun x => C fun j => x (φ j)
  have h2 : Disjoint (Col.eigSum (fun j => op (φ j)) C) (Col.eigSum (fun j => op (φ j)) fun y => ¬ C y) :=
    Col.disjoint_eigSum (fun j j' => hc (φ j) (φ j')) fun _ h h' => h' h
  exact eq_of_le_of_inf_le_of_le_sup (hle C)
    (le_of_eq_of_le (h2.mono_right (hle fun y => ¬ C y)).eq_bot bot_le)
    (le_of_le_of_eq le_top h1.sup_eq_top.symm)
end GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
