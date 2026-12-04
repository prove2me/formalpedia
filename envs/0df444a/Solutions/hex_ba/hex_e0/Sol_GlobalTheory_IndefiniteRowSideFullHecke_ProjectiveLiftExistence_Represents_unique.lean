-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.Represents.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:19.581729+00:00
-- url     : https://prove2.me/submissions/6128c15a-d388-464a-ba21-410e9e5ef8b1

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
namespace Represents
theorem _root_.solution {R : RealDat D A Ks} (hE : R.models_HE) {t : T} {y y' : (R.HX t).H →ₗ[ℂ] R.HE.H}
    (h : Represents R t y) (h' : Represents R t y') : y = y' :=
  LinearMap.ext fun x => hE.1 ((h x).trans (h' x).symm)
end Represents
end GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
