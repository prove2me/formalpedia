-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.mDisc_char_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:25:53.362251+00:00
-- url     : https://prove2.me/submissions/18b99365-558f-4760-a090-908d50c0e08c

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_b9.hex_ec.Thm_GlobalTheory_AutMult_Model_multIn_char_eq_zero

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
namespace GlobalTheory.AutMult.Model
theorem _root_.solution (hχ : Continuous χ) {γ : GA D V} (hγ : γ ∈ GQ V) (h : χ γ ≠ 1) :
    mDisc V μ (charRep χ) = 0 := multIn_char_eq_zero hχ hγ h _
end GlobalTheory.AutMult.Model
