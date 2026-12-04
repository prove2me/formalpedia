-- Prove2me | solution 1 for GlobalTheory.MemLoc.FundOnto.tm_pow_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:52:54.911422+00:00
-- url     : https://prove2.me/submissions/3ce3fd5f-0776-4158-82aa-a528c8f61efd

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitOfPowDvdSub
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Theorems.hex_67.hex_47.Thm_GlobalTheory_MemLoc_FundOnto_untilt_surjective
import Theorems.hex_fe.hex_e9.Thm_GlobalTheory_MemLoc_FundOnto_theta_tm
import Theorems.hex_88.hex_8b.Thm_GlobalTheory_MemLoc_FundOnto_dvd_pow_of_ker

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
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FundOnto
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.MemLoc.FundOnto
theorem _root_.solution (x : Per.Fl l) (c : Per.OC l) (hx : x.untilt = 1 + (l : Per.OC l) ^ 2 * c) :
    ∃ w : Per.Acris l, algebraMap (Per.Ainf l) (Per.Acris l) (Per.tm x) ^ l ^ 2 =
      1 + ((l : ℕ) : Per.Acris l) ^ 2 * w := by
  obtain ⟨a, ha⟩ := untilt_surjective l c
  have hk := dvd_pow_of_ker l (Per.tm x - 1 - (l : Per.Ainf l) ^ 2 * Per.tm a) (by
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, map_one, theta_tm, theta_tm, hx, ha]; ring)
  rw [map_sub, map_sub, map_mul, map_pow, map_natCast, map_one] at hk
  generalize algebraMap (Per.Ainf l) (Per.Acris l) (Per.tm x) = X at hk ⊢
  generalize algebraMap (Per.Ainf l) (Per.Acris l) (Per.tm a) = A at hk
  set k := X - 1 - ((l : ℕ) : Per.Acris l) ^ 2 * A with hkdef
  have h1 : ((l : ℕ) : Per.Acris l) ∣ X - (1 + k) := ⟨l * A, by rw [hkdef]; ring⟩
  have h2 := h1.trans (sub_dvd_pow_sub_pow _ _ l)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl.out (1 : Per.Acris l) k
  have h3 : ((l : ℕ) : Per.Acris l) ∣ X ^ l - 1 := by
    have := dvd_add (dvd_add h2 hk) (dvd_mul_right ((l : ℕ) : Per.Acris l) (k * r))
    convert this using 1
    rw [hr]
    ring
  obtain ⟨w, hw⟩ := dvd_sub_pow_of_dvd_sub h3 1
  exact ⟨w, by rw [pow_two l, pow_mul]; rw [pow_one, one_pow] at hw; linear_combination hw⟩
end GlobalTheory.MemLoc.FundOnto
