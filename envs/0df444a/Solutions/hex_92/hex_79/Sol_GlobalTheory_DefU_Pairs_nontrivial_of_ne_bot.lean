-- Prove2me | solution 1 for GlobalTheory.DefU.Pairs.nontrivial_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:42.821303+00:00
-- url     : https://prove2.me/submissions/28212a2e-4262-42e8-b6b4-911c6212afdf

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightRepresentationIrreducible
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_2e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePartAtOwnWeightNeBot
import Definitions.hex_ab.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroupStatement
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_48.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpanRangeEqTopOfIsIrreducible
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Theorems.hex_f9.hex_9f.Thm_GlobalTheory_DefU_Pairs_apply_mem_img
import Theorems.hex_e2.hex_4c.Thm_GlobalTheory_DefU_Pairs_jOf_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.Pairs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU.Pairs
theorem _root_.solution {W : Wt E n} {M : Submodule ℂ (algForms W)} (h : M ≠ ⊥) :
    Nontrivial W.Sp ∧ img (jOf W M) ≠ ⊥ := by
  obtain ⟨p, hp, h0⟩ := (Submodule.ne_bot_iff _).1 h
  have h1 : jOf W M ⟨p, hp⟩ ≠ 0 := fun e => h0 (congrArg Subtype.val (jOf_injective W M (e.trans (map_zero _).symm)))
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h1
  refine ⟨⟨v, 0, fun e => hv (by rw [e, map_zero]; rfl)⟩, fun e => hv ?_⟩
  have := apply_mem_img (jOf W M) ⟨p, hp⟩ v
  rw [e, Submodule.mem_bot] at this
  exact this
end GlobalTheory.DefU.Pairs
