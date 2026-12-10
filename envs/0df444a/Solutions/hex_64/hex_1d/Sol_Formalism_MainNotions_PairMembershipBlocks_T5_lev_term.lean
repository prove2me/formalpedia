-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.T5.lev_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:12.972962+00:00
-- url     : https://prove2.me/submissions/ec2a849a-407a-48b9-a6c2-0f1f210c12ff

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Theorems.hex_79.hex_f6.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_monomial
import Theorems.hex_56.hex_02.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_zero_left
import Theorems.hex_47.hex_a7.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_tens_zero_right
import Theorems.hex_d2.hex_53.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_compD_monomial
import Theorems.hex_eb.hex_4a.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_monomialSubstitution_monomial
import Theorems.hex_69.hex_7c.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_levN_monomial
import Theorems.hex_47.hex_22.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_levImg_monomial
import Theorems.hex_7f.hex_4e.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_inBlock_iff
import Theorems.hex_54.hex_e7.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_plMon_eq_zero
import Theorems.hex_b1.hex_e1.Thm_Formalism_MainNotions_PairMembershipBlocks_T5_noMon_eq_zero
import Theorems.hex_b6.hex_1f.Thm_Formalism_MainNotions_TestSideWords_inLow_add
import Theorems.hex_70.hex_c8.Thm_Formalism_MainNotions_TestSideWords_lowDiv_add
import Theorems.hex_4c.hex_75.Thm_Formalism_MainNotions_TestSideWords_noMon_add
import Theorems.hex_90.hex_d9.Thm_Formalism_MainNotions_TestSideWords_plMon_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.T5
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.PairMembershipBlocks
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks.T5
theorem _root_.solution (hp : 0 < p) (base d b : TV n' (m + 1) →₀ ℕ) (hd : LowDiv Fr p hk nL d)
    (hd0 : ∀ x c, d (noVar Fr hk nL x c) = 0) (hb : LowDiv Fr p hk nL b) (hb0 : ∀ x a, b (plVar Fr hk nL x a) = 0)
    (hbase : ∀ x c, base (noVar Fr hk nL x c) < lowP Fr p x)
    (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) (u v : KK O) :
    levImg Fr p hk nL rho dPl dNo (monomial (base + d) u * monomial b v) =
      if InLow Fr p hk nL rho base then
        tens (compD dPl (levP Fr p hk nL (monomial (base + d) u))) (compD dNo (levN Fr p hk nL (monomial b v)))
      else 0 := by
  have e1 : InLow Fr p hk nL rho (base + d + b) ↔ InLow Fr p hk nL rho base := by
    rw [add_assoc]
    exact inLow_add Fr p hk nL rho base (d + b) (lowDiv_add Fr p hk nL hd hb)
  have e2 : plMon Fr p hk nL (base + d + b) = plMon Fr p hk nL (base + d) := by
    rw [plMon_add Fr p hk nL hp _ _ hb, plMon_eq_zero Fr p hk nL b hb0, add_zero]
  have e3 : noMon Fr p hk nL (base + d + b) = noMon Fr p hk nL b := by
    rw [noMon_add Fr p hk nL hp _ _ hb, noMon_eq_zero Fr p hk nL (base + d), zero_add]
    intro x c
    rw [Finsupp.add_apply, hd0, add_zero]
    exact hbase x c
  rw [monomial_mul, levImg_monomial, monomialSubstitution_monomial, levN_monomial, compD_monomial, compD_monomial, inBlock_iff, e1, e2,
    e3]
  by_cases h1 : InLow Fr p hk nL rho base
  · rw [if_pos h1]
    by_cases h2 : ∀ x, multideg (plMon Fr p hk nL (base + d)) x = dPl x
    · by_cases h3 : ∀ x, multideg (noMon Fr p hk nL b) x = dNo x
      · rw [if_pos ⟨h1, h2, h3⟩, if_pos h2, if_pos h3, tens_monomial, smul_monomial, smul_eq_mul]
      · rw [if_neg (fun h => h3 h.2.2), if_neg h3, tens_zero_right]
    · rw [if_neg (fun h => h2 h.2.1), if_neg h2, tens_zero_left]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]
end Formalism.MainNotions.PairMembershipBlocks.T5
