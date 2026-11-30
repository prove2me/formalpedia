-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Conj.valuation_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:07.430789+00:00
-- url     : https://prove2.me/submissions/207886be-b3a8-4b26-8fa9-3a980471e472

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.DIV.Conj
open Formalism.BasicNotions.DV NumberField IsDedekindDomain
namespace Formalism.MainNotions.DIV.Conj
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    (D.plEq (D.what₂.places.conj w)).valuation D.what₂.LL x = (D.plEq w).valuation D.what₂.LL (star x) := by
  by_cases hx : x = 0
  · subst hx; rw [star_zero, map_zero, map_zero]
  have hs : star x ≠ 0 := by rwa [ne_eq, star_eq_zero]
  have h := D.conj_val w x
  rw [D.val_eq _ x hx, D.val_eq w (star x) hs] at h
  have h1 : vAdd (D.plEq (D.what₂.places.conj w)) x = vAdd (D.plEq w) (star x) := by exact_mod_cast h
  unfold vAdd at h1
  have h2 := neg_inj.mp h1
  have n1 : (D.plEq (D.what₂.places.conj w)).valuation D.what₂.LL x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have n2 : (D.plEq w).valuation D.what₂.LL (star x) ≠ 0 := (Valuation.ne_zero_iff _).mpr hs
  rw [← WithZero.exp_log n1, h2, WithZero.exp_log n2]
end Formalism.MainNotions.DIV.Conj
