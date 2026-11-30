-- Prove2me | solution 1 for Formalism.L2.Pj.hasse_frac_succ_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:49:58.984129+00:00
-- url     : https://prove2.me/submissions/6d38ceaa-c5c7-43f3-a278-ded4c8257004

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Theorems.hex_02.hex_a8.Thm_Formalism_L2_Pj_hasseW_of_mul_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_50.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mem_Vw
import Theorems.hex_ad.hex_fc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.L2.Pj
theorem _root_.solution {u : WeightFamilies.Wt D j} {m : ℕ} {g : Rp X la N} (hg : g ∈ Vw X la N (addL u wL (m + 1)))
    (β : Idx D j N →₀ ℕ) : hasseW X la w β (frac X la w (m + 1) g) ∈ Hfr X la w u := by
  induction hn : Finsupp.degree β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  have hs0 : sec X la w 0 ^ (m + 1) ∈ Vw X la N (addL (wt0 D j) wL (m + 1)) := by
    have h1 : sec X la w 0 ∈ Vw X la N (addL (wt0 D j) wL 1) := by
      rw [add_zero_weight_one_eq]; exact sec_mem_Vw X la w 0
    have := sec_pow_mul_mem X la w 0 (wt0 D j) 1 m h1
    rwa [← pow_succ, add_comm 1 m] at this
  have hs : algebraMap (Rp X la N) (Lw X la w) (sec X la w 0 ^ (m + 1)) * frac X la w (m + 1) g =
      algebraMap (Rp X la N) (Lw X la w) g := by
    rw [frac_apply, mul_comm (algebraMap _ _ g), ← mul_assoc, map_pow, ← mul_pow, section_mul_inverse_eq_one, one_pow, one_mul]
  have hq := hasseW_of_mul_eq X la w β hs
  have hmem : ((0 : Idx D j N →₀ ℕ), β) ∈ antidiagonal β := mem_antidiagonal.2 (zero_add β)
  rw [← add_sum_erase _ _ hmem, hasseRp_zero] at hq
  have hinv : w0inv X la w ^ (m + 1) * algebraMap (Rp X la N) (Lw X la w) (sec X la w 0 ^ (m + 1)) = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, section_mul_inverse_eq_one, one_pow]
  have key : hasseW X la w β (frac X la w (m + 1) g) = w0inv X la w ^ (m + 1) *
      (algebraMap (Rp X la N) (Lw X la w) (hasseRp X la N β g) -
        ∑ q ∈ (antidiagonal β).erase (0, β), algebraMap (Rp X la N) (Lw X la w) (hasseRp X la N q.1 (sec X la w 0 ^ (m + 1))) *
          hasseW X la w q.2 (frac X la w (m + 1) g)) := by
    rw [← hq, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
  rw [key, mul_sub, mul_sum]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq' => ?_)
  · rw [mul_comm, ← frac_apply]
    exact frac_mem_Hfr X la w (hasseRp_mem_Vw X la hg β)
  · have h12 : q.1 + q.2 = β := mem_antidiagonal.1 (mem_of_mem_erase hq')
    have hne : q.1 ≠ 0 := by
      intro h
      apply ne_of_mem_erase hq'
      exact Prod.ext h (by rw [← h12, h, zero_add])
    have hlt : Finsupp.degree q.2 < n := by
      rw [← hn, ← h12, map_add]
      have : Finsupp.degree q.1 ≠ 0 := fun h => hne ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    have h2 := ih _ hlt q.2 rfl
    rw [← mul_assoc, mul_comm (w0inv X la w ^ (m + 1)), ← frac_apply]
    have hf := frac_mem_Hfr X la w (hasseRp_mem_Vw X la hs0 q.1)
    have := mul_mem_Hfr X la w hf h2
    rwa [zero_weight_add] at this
end Formalism.L2.Pj
