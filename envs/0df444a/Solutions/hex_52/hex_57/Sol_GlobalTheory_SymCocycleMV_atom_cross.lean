-- Prove2me | solution 1 for GlobalTheory.SymCocycleMV.atom_cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:11:00.687637+00:00
-- url     : https://prove2.me/submissions/bd5f5a76-6cd1-4e1e-8554-8a20fac4b73f

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
import Theorems.hex_ca.hex_e9.Thm_GlobalTheory_SymCocycleMV_not_dvd_choose_pow_iff
import Theorems.hex_e1.hex_a9.Thm_GlobalTheory_SymCocycleMV_prod_choose_single
import Theorems.hex_6d.hex_d1.Thm_GlobalTheory_SymCocycleMV_eq_zero_of_le
import Theorems.hex_d6.hex_3f.Thm_GlobalTheory_SymCocycleMV_tsub_single_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}
namespace GlobalTheory.SymCocycleMV
theorem _root_.solution (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) (hrel : IsRel n c)
    (hsym : IsSym n c) (i' : Fin d) (j' : ℕ) (hj' : ¬ p ∣ n i' / p ^ j') (hjn' : p ^ j' ≤ n i')
    (h0 : c (Finsupp.single i' (p ^ j')) = 0) :
    ∀ i j, i ≠ i' → p ^ j ≤ n i → c (Finsupp.single i (p ^ j)) = 0 := by
  intro i j hii hj
  have htn : Finsupp.single i (p ^ j) ≤ n := Finsupp.single_le_iff.2 hj
  rw [hsym _ htn]
  refine eq_zero_of_le n c hu hrel _ _ (Finsupp.single_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)) ?_
    tsub_le_self (tsub_single_ne n i _ (pow_pos hp.out.pos j) hj) ?_ h0
  · rw [Finsupp.single_le_iff, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hii, Nat.sub_zero]
    exact hjn'
  · rw [prod_choose_single, not_dvd_choose_pow_iff, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hii,
      Nat.sub_zero]
    exact hj'
end GlobalTheory.SymCocycleMV
