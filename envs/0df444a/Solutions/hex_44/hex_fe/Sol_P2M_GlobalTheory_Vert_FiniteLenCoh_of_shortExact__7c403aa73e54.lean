-- Prove2me | solution 1 for P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7c403aa73e54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:25.07948+00:00
-- url     : https://prove2.me/submissions/7f3f3fe7-fc1b-4647-8f62-e9a0a58a3fb5

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_c5.hex_f6.Thm_GlobalTheory_Vert_length_ne_top_of_exact
import Theorems.hex_d2.hex_6e.Thm_P2M_GlobalTheory_SheafLES_exact__a6249fcd4aae
import Theorems.hex_16.hex_af.Thm_P2M_GlobalTheory_SheafLES_subsingleton__45c7e9de24f9
import Theorems.hex_a9.hex_eb.Thm_P2M_GlobalTheory_cohOn_exact__9304e9eeff37
import Theorems.hex_cb.hex_b2.Thm_P2M_GlobalTheory_cohOn_subsingleton__cbacb3adb2f4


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
theorem _root_.solution (hS : S.ShortExact) (h₁ : FiniteLenCoh R S.X₁) (h₃ : FiniteLenCoh R S.X₃) :
    FiniteLenCoh R S.X₂ where
  ne_top n := length_ne_top_of_exact (cohOn.exact₂ R hS ⊤ n) (h₁.ne_top n) (h₃.ne_top n)
  eventually_zero :=
    have ⟨N₁, h₁⟩ := h₁.eventually_zero
    have ⟨N₃, h₃⟩ := h₃.eventually_zero
    ⟨max N₁ N₃, fun n hn => cohOn.subsingleton₂ hS ⊤ n (h₁ n (by omega)) (h₃ n (by omega))⟩
end GlobalTheory.Vert.FiniteLenCoh
