-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.RSideW.toA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:03:58.268221+00:00
-- url     : https://prove2.me/submissions/6f38608c-aa49-4f34-a9bb-024d1d9c378a

import Mathlib
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_bd.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RSideA
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B B' : Base} {f : Fr B.toPre} {f' : Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T} {w' : ColW B' f' T'}
  {Z : w.Lt} {Z' : w'.Lt} {hX : B.fields.Ok} {hX' : B'.fields.Ok} {Wt : Set B.places.Pl}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks (w'.st Z').toD7.what₂.LL]
  {Xg : Finset (Gc B' w'.px → B'.LL)} {tr : TrI B' w'.px}
namespace GlobalTheory.Mem.R3.Rw
namespace RSideW
theorem _root_.solution {z : Dat (w.st Z) w.I hX T Wt} {Wt' : Set B'.places.Pl}
    {R' : RealDat3 (w'.st Z').toD7 (famR (w'.st Z') w'.I hX' (usedOf w'.I T' Wt') Xg tr) Ks} (h : RSideW z Wt' R') : RSideA z Wt' R' := by
  obtain ⟨a1, a2, a3, a4, a5, -, a7, a8, a9, a10, a11, a12, b, c⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a7, a8, a9, a10, a11, a12,
    fun i i' e => ⟨(b i i' e).1, (b i i' e).2.1, (b i i' e).2.2.1, (b i i' e).2.2.2.1⟩, c⟩
end RSideW
end GlobalTheory.Mem.R3.Rw
