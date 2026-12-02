-- Prove2me | solution 1 for BookProof.QgTruncationResolvent.isShiftInvertC_neg_resCLM
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:15.195856+00:00
-- url     : https://prove2.me/submissions/85414c18-1de0-479a-ac6c-5ea2f337abfa

-- Generated from ChapterQgTruncationResolvent.lean — theorem BookProof.QgTruncationResolvent.isShiftInvertC_neg_resCLM
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Mathlib
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HashimotoShiftInvert
open BookProof.HashimotoShiftInvert
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup
open BookProof.QgTruncationResolvent



open Filter Topology
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.QgOuterFockCoreFL BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.ScalaronEsa BookProof.DirectSumEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {ι : Type*}
variable (W : WallPot) (Q : QgModeData ι)

theorem solution (T : UnboundedSelfAdjoint F) :
    IsShiftInvertC T.op Complex.I (-(T.resCLM 1)) := by
  have key (x : T.domain) : cshiftMap T.op Complex.I x = -(T.shift 1 x) := by
    rw [cshiftMap_apply, UnboundedSelfAdjoint.shift_apply]
    simp only [Complex.ofReal_one, one_mul]
    abel
  constructor
  · intro x
    change -(T.resCLM 1 (cshiftMap T.op Complex.I x)) = (x : F)
    rw [key, map_neg, neg_neg]
    change (T.res 1 (T.shift 1 x) : F) = (x : F)
    rw [T.res_shift one_ne_zero]
  · intro u
    have hmem : (-(T.resCLM 1)) u ∈ T.domain := by
      simp only [ContinuousLinearMap.neg_apply]
      exact T.domain.neg_mem (T.resCLM_mem 1 u)
    refine ⟨hmem, ?_⟩
    have hneg : (⟨(-(T.resCLM 1)) u, hmem⟩ : T.domain) = -(T.res 1 u) :=
      Subtype.ext (by simp)
    rw [hneg, map_neg, key, neg_neg, T.shift_res one_ne_zero]

