-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Conj.plEq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:37:29.641249+00:00
-- url     : https://prove2.me/submissions/d84d5878-89e4-4bf0-9e0d-7dd1ddef8300

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_b9.hex_f9.Thm_Formalism_MainNotions_DIV_Conj_valuation_conj
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) :
    (D.plEq (D.what₂.places.conj w)).asIdeal = (D.plEq w).asIdeal.map (Formalism.DivisionValues.cO D.what₂.LL) := by
  have hmem : ∀ x : 𝓞 D.what₂.LL, x ∈ (D.plEq (D.what₂.places.conj w)).asIdeal ↔
      Formalism.DivisionValues.cO D.what₂.LL x ∈ (D.plEq w).asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := D.what₂.LL),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := D.what₂.LL), valuation_conj]
    rfl
  apply le_antisymm
  · intro x hx
    have := Ideal.mem_map_of_mem (Formalism.DivisionValues.cO D.what₂.LL) ((hmem x).1 hx)
    rwa [Formalism.DivisionValues.ValuationRepresentative.cO_cO] at this
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, hmem, Formalism.DivisionValues.ValuationRepresentative.cO_cO]
    exact hy
end Formalism.MainNotions.DIV.Conj
