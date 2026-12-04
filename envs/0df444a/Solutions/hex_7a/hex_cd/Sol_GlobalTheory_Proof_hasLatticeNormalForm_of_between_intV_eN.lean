-- Prove2me | solution 1 for GlobalTheory.Proof.hasLatticeNormalForm_of_between.intV_eN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:41:47.992781+00:00
-- url     : https://prove2.me/submissions/e3bd7c5d-d7dc-4cd9-8959-b204e6906f4f

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
import Theorems.hex_59.hex_b2.Thm_GlobalTheory_QNormal_intAt_one
import Theorems.hex_61.hex_04.Thm_GlobalTheory_T_normal_form_bounds_unfolding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.hasLatticeNormalForm_of_between
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.Proof.normal_form_bounds_unfolding
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}
omit [StarRing E]
namespace GlobalTheory.Proof.hasLatticeNormalForm_of_between
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (N s : ℕ) : IntV P (Loc.eN E N s) := by
  intro l
  unfold Loc.eN
  split_ifs
  · exact intAt_one P
  · exact IndefiniteRowSideFullHecke.SourceLatticeInvariance.intAt_zero P
end GlobalTheory.Proof.hasLatticeNormalForm_of_between
