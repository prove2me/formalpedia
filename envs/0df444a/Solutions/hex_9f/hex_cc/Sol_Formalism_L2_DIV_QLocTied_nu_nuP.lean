-- Prove2me | solution 1 for Formalism.L2.DIV.QLocTied.nu_nuP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:06.619184+00:00
-- url     : https://prove2.me/submissions/04a9cd12-6444-4f2b-a218-903a0419bb3d

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Theorems.hex_a3.hex_5d.Thm_Formalism_L2_DIV_nuP_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
namespace QLocTied
theorem _root_.solution {Tp : TupTied D C nch} {Z : DivX D} {PQ} (h : QLocTied Tp Z PQ) (μ : D.what₂.Tup) (v : Z.QPl μ)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ D.R.m) : Z.nu μ v i = ((nuP C (PQ μ v) i (piP (PQ μ v)) : ℂˣ) : ℂ) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < D.R.m := by omega
  rw [h.nu_eq μ v ⟨j, hj⟩, nuP_succ C (PQ μ v) ⟨j, hj⟩]
  rfl
end QLocTied
end Formalism.L2.DIV
