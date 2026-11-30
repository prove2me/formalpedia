-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.liftG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:02:38.028805+00:00
-- url     : https://prove2.me/submissions/b29349b0-fc38-46eb-a1b4-277d238931e2

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_01.hex_ad.Thm_LateralTheory_E_TorSecPf_loc_surj
import Theorems.hex_b3.hex_31.Thm_LateralTheory_E_TorSecPf_mem_tor
import Theorems.hex_43.hex_27.Thm_LateralTheory_E_TorSecPf_rL_alg
import Theorems.hex_58.hex_cb.Thm_LateralTheory_E_TorSecPf_rR_alg
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (k : ZMod q) : ∃ (N : ℕ) (t : Tor f g hε),
    (t : Amb f g q).2 = Pi.single k (algebraMap S (Localization.Away g) g ^ N) := by
  classical
  let y : ZMod q → Localization.Away g := Pi.single k 1
  let v : ZMod q → Localization.Away (f * g) := fun j => ∑ c, ε c * rR f g (y (j + c))
  choose n x hx using fun j => loc_surj f g rfl (rL f g) rL_alg (v j)
  have hle : ∀ m, n m ≤ ∑ m, n m := fun m => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
  let x' : ZMod q → Localization.Away f := fun m => algebraMap S _ g ^ (∑ m, n m - n m) * x m
  have hx' : ∀ m, rL f g (x' m) = algebraMap S _ g ^ (∑ m, n m) * v m := by
    intro m
    simp only [x', map_mul, map_pow, rL_alg, ← hx m]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle m)]
  have hmem : ((x', fun j => algebraMap S _ g ^ (∑ m, n m) * y j) : Amb f g q) ∈ Tor f g hε := by
    rw [mem_tor]
    intro j
    simp only [hx', map_mul, map_pow, rR_alg, v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  refine ⟨∑ m, n m, ⟨_, hmem⟩, ?_⟩
  funext j
  show algebraMap S _ g ^ (∑ m, n m) * y j = _
  by_cases h : j = k
  · subst h; simp [y]
  · simp [y, Pi.single_apply, h]
end LateralTheory.E.TorSecPf
