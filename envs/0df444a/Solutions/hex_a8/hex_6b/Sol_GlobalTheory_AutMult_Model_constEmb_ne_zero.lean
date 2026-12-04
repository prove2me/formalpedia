-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.constEmb_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:25.206395+00:00
-- url     : https://prove2.me/submissions/f76510f9-b181-4fe0-a96d-315a586517a1

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_ef.hex_01.Thm_GlobalTheory_AutMult_Model_finVec_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (θ : InfF D) (A : CptF V) : constEmb θ A ≠ 0 := fun e =>
  one_ne_zero (congrFun (DFunLike.congr_fun e ⟨1, finVec_one θ A ▸ Submodule.mem_top⟩) 1)
end GlobalTheory.AutMult.Model
