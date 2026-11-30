-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_two_le_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:25:22.299671+00:00
-- url     : https://prove2.me/submissions/76592453-283c-4cbf-b72a-cc7306f4cae6

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_b7.hex_b4.Thm_Formalism_MainNotions_BridgeLemma_two_mul_le_height_parameter
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (h1 : 1 ≤ n₀) (hX : X.HypB n₀ A) : 2 ≤ cn_Y X := by
  have hn : 1 ≤ X.I.n := le_trans h1 hX.1.1
  have hg1 : (1 : ℝ) ≤ (X.g : ℝ) := by exact_mod_cast hX.1.2.2.2.2.2.2.2.1
  have h := two_mul_le_height_parameter (n := X.I.n) (f := X.I.f) hn (one_le_autInst_f X.I) (one_le_discriminant_root X.I) hg1 hX.1.2.2.1
  have hnR : (1 : ℝ) ≤ (X.I.n : ℝ) := by exact_mod_cast hn
  unfold cn_Y
  linarith
end Formalism.MainNotions.LeviCoordinates
