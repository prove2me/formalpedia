-- Prove2me | solution 1 for GlobalTheory.unitary_det_isTA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:36:42.27725+00:00
-- url     : https://prove2.me/submissions/04f520ad-57a7-4b3c-bdfe-a787b3c9a913

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetIsTA
import Theorems.hex_52.hex_0d.Thm_GlobalTheory_isTA_det_of_isUA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls
noncomputable section
open GlobalTheory
open IsDedekindDomain
open scoped TensorProduct
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (g : Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), G.det ≠ 0 → IsUA (IsCMField.complexConj E) G g → IsTA (IsCMField.complexConj E) g.det :=
  fun _ _ _ _ _ _ _ hG hg => isTA_det_of_isUA _ _ _ hG hg
end GlobalTheory
