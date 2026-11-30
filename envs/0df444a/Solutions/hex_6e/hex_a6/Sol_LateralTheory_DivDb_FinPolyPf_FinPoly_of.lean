-- Prove2me | solution 1 for LateralTheory.DivDb.FinPolyPf.FinPoly_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:48.032867+00:00
-- url     : https://prove2.me/submissions/26bc4092-e4c4-4621-84e0-8b3869524fc2

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
import Theorems.hex_00.hex_ec.Thm_LateralTheory_DivDb_FinPolyPf_root_sub
import Theorems.hex_dd.hex_58.Thm_LateralTheory_DivDb_FinPolyPf_card_roots_eq
import Theorems.hex_1b.hex_a2.Thm_LateralTheory_DivDb_FinPolyPf_cp_card
import Theorems.hex_e7.hex_39.Thm_LateralTheory_DivDb_FinPolyPf_eq_of_roots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinPolyPf
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
namespace LateralTheory.DivDb.FinPolyPf
theorem _root_.solution : FinPoly := by
  intro K _ _ n x P hm hd hx
  have hsub := root_sub x P hm.ne_zero hx
  have hPc : Multiset.card P.roots = n := by rw [card_roots_eq, hd]
  refine ⟨fun hsep => ?_, fun hpg hdet => ?_⟩
  · apply eq_of_roots x P hm
    have hle : x.charpoly.roots ≤ P.roots :=
      (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).2 hsub
    exact Multiset.eq_of_le_of_card_le hle (by rw [hPc, cp_card])
  · apply eq_of_roots x P hm
    by_contra hne
    refine hpg.2 _ (fun a ha => hsub ha) (cp_card x) hne ?_
    rw [← Matrix.det_eq_prod_roots_charpoly, hdet,
      (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm, hd, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨n, rfl⟩, one_mul]
end LateralTheory.DivDb.FinPolyPf
