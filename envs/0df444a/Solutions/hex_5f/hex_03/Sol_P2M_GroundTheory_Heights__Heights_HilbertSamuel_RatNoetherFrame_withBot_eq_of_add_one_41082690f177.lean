-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_withBot_eq_of_add_one_41082690f177
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:29.01995+00:00
-- url     : https://prove2.me/submissions/6d736793-fbb3-4dc5-8810-a7e715131e52

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution {a : WithBot ℕ∞} {n : ℕ} (h : a + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    a = (n : WithBot ℕ∞) := by
  cases a with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot (n + 1))
  | coe b =>
    cases b with
    | top =>
      exfalso
      have h2 : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) = (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h
      have h3 : (⊤ + 1 : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := WithBot.coe_injective h2
      have h4 : ((n : ℕ∞) + 1) ≠ ⊤ := by exact_mod_cast ENat.natCast_ne_top (n + 1)
      exact h4 h3.symm
    | coe b =>
      have h1 : ((b + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
      have h2 : b + 1 = n + 1 := by exact_mod_cast h1
      have h3 : b = n := by omega
      subst h3
      rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
