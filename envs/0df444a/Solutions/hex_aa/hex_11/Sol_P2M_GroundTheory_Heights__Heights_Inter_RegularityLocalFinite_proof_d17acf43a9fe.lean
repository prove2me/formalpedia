-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityLocalFinite_proof_d17acf43a9fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:56:58.360778+00:00
-- url     : https://prove2.me/submissions/67432793-01b0-478b-9120-297a21aa6d1e

import Mathlib
import Definitions.hex_67.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerTail
import Definitions.hex_3a.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsBisBis
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Definitions.hex_34.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingFrac
import Definitions.hex_ab.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingLocal
import Definitions.hex_4c.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_SpanSingletonEqRangeLsmul
import Definitions.hex_f1.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_CardLength
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_43.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProofOfNoethPow
import Theorems.hex_b4.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingFrac_proof_cba16ef3484e
import Theorems.hex_f0.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingLocal_proof_dec97c68c564
import Theorems.hex_ac.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Inter_card_eq_card_residueField_pow_length_9f7daccf84b2
import Theorems.hex_6f.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Inter_locIdeal_eq_span_6d401f7ea2c7
import Theorems.hex_b4.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalCardinality_holds_proof_f4dfbcbdf3d8
import Theorems.hex_d4.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalDimension_holds_proof_cbd69a30bde9
import Theorems.hex_d9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_proof_05d5e0e5668e
import Theorems.hex_7b.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Inter_span_singleton_eq_range_lsmul_f57f9a1eb403
import Theorems.hex_16.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_AI_krullDimLE_one_of_krullDim_eq
import Theorems.hex_c1.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_coker_ne_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace RegularityLocalFinite
theorem _root_.solution (hD : regularityLocalDimension_holds.Statement) : RegularityLocalFinite.Statement := by
  intro K _ ι _ P s a W y hP hs hsP hW hy hy0
  obtain ⟨hloc, hnoeth, hdim⟩ := hD K ι P s a W hP hs hsP hW
  have := hloc
  have := hnoeth
  have : P.IsPrime := hP.2.1.1
  have : IsDomain (locRing P W) := inferInstance
  have : Ring.KrullDimLE 1 (locRing P W) := ReciprocityTheory.ChartRestriction.G.AI.krullDimLE_one_of_krullDim_eq hdim
  obtain ⟨hfinRes, -⟩ := regularityLocalResidue_holds.proof K ι P s a W (fun i => i.elim0) hP hs hsP hW
  have hy0' : (⟨y, hy⟩ : locRing P W) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have hfin : Module.length (locRing P W) (locRing P W ⧸ locIdeal P W y) ≠ ⊤ := by
    rw [locIdeal_eq_span hy, span_singleton_eq_range_lsmul]
    exact ReciprocityTheory.ChartRestriction.G.AI.length_coker_ne_top (locRing P W) hy0'
  have hcard := card_eq_card_residueField_pow_length (locRing P W ⧸ locIdeal P W y) hfin
  have hpos : 0 < Nat.card (IsLocalRing.ResidueField (locRing P W)) := Nat.card_pos
  apply Nat.finite_of_card_ne_zero
  rw [hcard]
  exact pow_ne_zero _ hpos.ne'
end RegularityLocalFinite
end GroundTheory.Heights₂.Heights.Inter
