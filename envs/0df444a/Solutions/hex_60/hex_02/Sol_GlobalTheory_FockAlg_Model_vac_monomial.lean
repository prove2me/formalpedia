-- Prove2me | solution 1 for GlobalTheory.FockAlg.Model.vac_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:00:35.120138+00:00
-- url     : https://prove2.me/submissions/85c560e4-867c-4dcf-8621-5567ec05acf4

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial
namespace GlobalTheory.FockAlg.Model
theorem _root_.solution (α : Ln 1 0 1 0 →₀ ℕ) :
    vac (monomial α 1) = (if α = 0 then (1 : ℂ) else 0) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) : TensorProduct ℂ ℂ ℂ) := by
  show coeff 0 (monomial α (1 : ℂ)) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) : TensorProduct ℂ ℂ ℂ) = _
  rw [coeff_monomial]
end GlobalTheory.FockAlg.Model
