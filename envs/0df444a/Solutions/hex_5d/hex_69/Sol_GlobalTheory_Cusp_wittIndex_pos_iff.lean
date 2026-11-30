-- Prove2me | solution 1 for GlobalTheory.Cusp.wittIndex_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:39:49.201131+00:00
-- url     : https://prove2.me/submissions/8ae05638-991e-4433-94b3-772ffcd6b791

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_b5.hex_2d.Thm_GlobalTheory_Cusp_isGreatest_wittIndex
import Theorems.hex_f0.hex_0a.Thm_GlobalTheory_Cusp_finrank_le_wittIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)
variable {V}
namespace GlobalTheory.Cusp
theorem _root_.solution : 0 < wittIndex V ↔ ∃ W, IsIsotropic V W := by
  constructor
  · intro h
    obtain ⟨W, hW, e⟩ := (isGreatest_wittIndex V).1
    exact ⟨W, fun h0 => by rw [h0, finrank_bot] at e; omega, hW⟩
  · rintro ⟨W, h0, hW⟩
    exact (Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)).trans_le (finrank_le_wittIndex hW)
end GlobalTheory.Cusp
