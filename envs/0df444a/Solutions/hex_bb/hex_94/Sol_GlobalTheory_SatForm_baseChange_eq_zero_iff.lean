-- Prove2me | solution 1 for GlobalTheory.SatForm.baseChange_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:03.012223+00:00
-- url     : https://prove2.me/submissions/8a5d7524-3982-46f8-b584-3dd586488e6d

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_SatForm_baseChange_one_tmul_eq_zero_iff
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm
variable {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C] [IsFractionRing O C]
  {M N : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
namespace GlobalTheory.SatForm
theorem _root_.solution (L : M →ₗ[O] N)
    (hN : ∀ (c : O) (n : N), c ≠ 0 → c • n = 0 → n = 0) (z : C ⊗[O] M) {s : O} {m : M}
    (hs : s ≠ 0) (h : s • z = (1 : C) ⊗ₜ m) : L.baseChange C z = 0 ↔ L m = 0 := by
  have hs' : algebraMap O C s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O C)).2 hs
  rw [← baseChange_one_tmul_eq_zero_iff (C := C) L hN, ← h, ← algebraMap_smul C s z, map_smul,
    smul_eq_zero, or_iff_right hs']
end GlobalTheory.SatForm
