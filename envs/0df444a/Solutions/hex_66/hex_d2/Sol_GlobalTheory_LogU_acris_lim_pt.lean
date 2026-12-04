-- Prove2me | solution 1 for GlobalTheory.LogU.acris_lim_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:42:14.712295+00:00
-- url     : https://prove2.me/submissions/c693e982-271b-4a59-bb1b-461e5aa568c8

import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
import Theorems.hex_f9.hex_e5.Thm_CrisCompletionExists_Bridge_AdicMaps_exists_acris_completion
import Theorems.hex_28.hex_6a.Thm_GlobalTheory_AdicMaps_exists_acris_completion
import Theorems.hex_46.hex_e7.Thm_GlobalTheory_MemLoc_Model_pc_lim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LogU
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LogU
theorem _root_.solution (s : ℕ → Per.Acris0 l)
    (hs : ∀ r n, l ^ r ≤ n → ∃ z : Per.Acris0 l, s n - s (l ^ r) = ((l : ℕ) : Per.Acris0 l) ^ r * z) :
    ∃ y : Per.Acris l, ∀ r n, l ^ r ≤ n → ∃ z : Per.Acris l,
      y - algebraMap (Per.Acris0 l) (Per.Acris l) (s n) = ((l : ℕ) : Per.Acris l) ^ r * z := by
  obtain ⟨e, he⟩ := GlobalTheory.AdicMaps.exists_acris_completion l
  obtain ⟨y, hy⟩ := Model.pc_lim (l := l) (Per.Acris0 l) s hs
  refine ⟨e.symm y, fun r n hn => ?_⟩
  obtain ⟨z, hz⟩ := hy r n hn
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_sub, map_mul, map_pow, map_natCast, e.apply_symm_apply, e.apply_symm_apply, he]
  exact hz
end GlobalTheory.LogU
