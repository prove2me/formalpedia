-- Prove2me | solution 1 for GlobalTheory.PMon.Ram.norm_natCast_self_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:39:16.115623+00:00
-- url     : https://prove2.me/submissions/6d45f273-ecb0-45eb-a54e-ae5be15eeaeb

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldIntegerIffAlgebraicClosureNormStatement
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaFiniteGaloisPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram
namespace GlobalTheory.PMon.Ram
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ‖(l : Om l)‖ = (l : ℝ)⁻¹ := by
  have h : (l : Om l) = algebraMap ℚ_[l] (Om l) (l : ℚ_[l]) := (map_natCast _ _).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
end GlobalTheory.PMon.Ram
