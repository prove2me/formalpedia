-- Prove2me | solution 1 for P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:45.578847+00:00
-- url     : https://prove2.me/submissions/86c0fd16-cf5e-4a58-9049-ec6973dd0f98

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_c5.hex_f6.Thm_GlobalTheory_Vert_length_ne_top_of_exact
import Theorems.hex_06.hex_4a.Thm_P2M_GlobalTheory_SheafLES_exact__24269ba80ece
import Theorems.hex_29.hex_45.Thm_P2M_GlobalTheory_SheafLES_subsingleton__c7111a18855b
import Theorems.hex_f9.hex_e8.Thm_P2M_GlobalTheory_cohOn_exact__c8d68170d18d
import Theorems.hex_d2.hex_e1.Thm_P2M_GlobalTheory_cohOn_subsingleton__f1f7d3cc4818


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {S : ShortComplex X.Modules}
variable {R}
open GlobalTheory.Vert.FiniteLenCoh
namespace GlobalTheory.Vert.FiniteLenCoh
theorem _root_.solution (hS : S.ShortExact) (h₁ : FiniteLenCoh R S.X₁) (h₂ : FiniteLenCoh R S.X₂) :
    FiniteLenCoh R S.X₃ where
  ne_top n := length_ne_top_of_exact (cohOn.exact₃ R hS ⊤ n) (h₂.ne_top n) (h₁.ne_top (n + 1))
  eventually_zero :=
    have ⟨N₁, h₁⟩ := h₁.eventually_zero
    have ⟨N₂, h₂⟩ := h₂.eventually_zero
    ⟨max N₁ N₂, fun n hn => cohOn.subsingleton₃ hS ⊤ n (h₂ n (by omega)) (h₁ (n + 1) (by omega))⟩
end GlobalTheory.Vert.FiniteLenCoh
