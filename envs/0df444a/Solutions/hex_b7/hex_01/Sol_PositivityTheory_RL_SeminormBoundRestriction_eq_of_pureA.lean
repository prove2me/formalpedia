-- Prove2me | solution 1 for PositivityTheory.RL.SeminormBoundRestriction.eq_of_pureA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:49:00.878537+00:00
-- url     : https://prove2.me/submissions/bba173d3-0c24-4792-a730-37fc426bb3a0

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Theorems.hex_44.hex_09.Thm_PositivityTheory_RL_SeminormBoundRestriction_exists_SB
import Theorems.hex_b4.hex_10.Thm_PositivityTheory_RL_SeminormBoundRestriction_pureA_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.SeminormBoundRestriction
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.RL.SeminormBoundRestriction
theorem _root_.solution {f₁ f₂ : SInf F κ} (h : ∀ g ∈ SB (κ → Af F), ∀ x, pureA F f₁ g x = pureA F f₂ g x) : f₁ = f₂ := by
  obtain ⟨g, hg, y, hy⟩ := exists_SB (F := F) (κ := κ)
  ext a
  have := h g hg (pt a y)
  rwa [pureA_pt, pureA_pt, hy, mul_one, mul_one] at this
end PositivityTheory.RL.SeminormBoundRestriction
