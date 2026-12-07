-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.eq_one_or_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:55.191091+00:00
-- url     : https://prove2.me/submissions/8efd8ee0-addf-478c-94f6-7c8c77840d21

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_27.hex_0a.Thm_GroundTheory_Global_Quadratic_conj_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (σ : Gal(K/ℚ)) : σ = 1 ∨ σ = conj K := by
  by_cases h : σ = 1
  · exact Or.inl h
  · exact Or.inr (eq_of_ne_one_of_card_eq_two (card_gal K) h (conj_ne_one K))
end GroundTheory.Global.Quadratic
