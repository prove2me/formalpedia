-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.RowAt.plain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:30.531626+00:00
-- url     : https://prove2.me/submissions/64e4ed6d-3fd0-46aa-a514-2b360d59ed97

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type}
variable {G : Type} [Group G] [Fintype G] {Pl0 : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
namespace RowAt
theorem _root_.solution {R : RealDat D A Ks} (h : RowAt R) : RowPlainAt R :=
  fun hL hp i t => h hL hp i t 1 Nat.one_pos
end RowAt
end GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
