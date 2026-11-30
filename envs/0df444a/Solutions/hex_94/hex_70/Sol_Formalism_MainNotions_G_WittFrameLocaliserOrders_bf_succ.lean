-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:39:12.065699+00:00
-- url     : https://prove2.me/submissions/d88fb3af-f885-4694-837d-2d3f77c506b4

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (J : ℕ) (hJ : 1 ≤ J) (j : ℤ) :
    ((j + 1) / (J : ℤ) = j / J ∧ ((j + 1) % (J : ℤ)).toNat = (j % (J : ℤ)).toNat + 1 ∧
      (j % (J : ℤ)).toNat + 1 < J) ∨
    ((j + 1) / (J : ℤ) = j / J + 1 ∧ ((j + 1) % (J : ℤ)).toNat = 0 ∧ (j % (J : ℤ)).toNat + 1 = J) := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast hJ
  obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := j) hJ').1 ⟨rfl, rfl⟩
  by_cases h : j % (J : ℤ) + 1 < J
  · left
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := j + 1) (q := j / J) (r := j % J + 1) hJ').2
      ⟨by linarith, by linarith, h⟩
    exact ⟨e1, by rw [e2]; omega, by omega⟩
  · right
    have h5 : j % (J : ℤ) + 1 = J := by omega
    obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := j + 1) (q := j / J + 1) (r := 0) hJ').2
      ⟨by linarith, le_rfl, hJ'⟩
    exact ⟨e1, by rw [e2]; rfl, by omega⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
