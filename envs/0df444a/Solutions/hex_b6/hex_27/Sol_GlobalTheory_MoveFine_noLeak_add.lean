-- Prove2me | solution 1 for GlobalTheory.MoveFine.noLeak_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:14:04.681718+00:00
-- url     : https://prove2.me/submissions/ee8571d0-82a2-4f04-8e86-687babaf293c

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_cf.hex_db.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NoLeak
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerLatticeLocallyConstantDataStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFineSubgroupMovesAtLattice
import Theorems.hex_06.hex_1b.Thm_GlobalTheory_MoveFine_h_add_l
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_MoveFine_h_smul_l
import Theorems.hex_5a.hex_c0.Thm_GlobalTheory_MoveFine_h_smul_r
import Theorems.hex_f2.hex_f0.Thm_GlobalTheory_MoveFine_smul_memO
import Theorems.hex_cf.hex_37.Thm_GlobalTheory_MoveFine_cjO
import Theorems.hex_9a.hex_c0.Thm_GlobalTheory_MoveFine_one_add_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IdxInt MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.MoveFine
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.MoveFine
theorem _root_.solution (Λ : Submodule L.O S.V) (hΛ : IsSD L S.Hm Λ) (u b : S.V) (hb : b ∈ Λ)
    (h : S.NoLeak Λ u) : S.NoLeak Λ (u + algebraMap F E S.ϖ • b) := by
  obtain ⟨y, hy, hy', e⟩ := h
  obtain ⟨c, hc, e'⟩ := one_add_unit S ((hΛ.2 y).2 hy b hb)
  refine ⟨L.cj c • y, smul_memO S (cjO S hc) hy, S.W0.smul_mem _ hy', ?_⟩
  rw [h_smul_r, L.cj_cj, h_add_l, h_smul_l, e]
  exact e'
end GlobalTheory.MoveFine
