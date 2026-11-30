-- Prove2me | solution 1 for GlobalTheory.GreenBridge.th_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:28:28.352413+00:00
-- url     : https://prove2.me/submissions/45db7b0c-bd12-4971-9ae1-79179d8117f4

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Theorems.hex_1d.hex_66.Thm_GlobalTheory_GreenBridge_th_uu
import Theorems.hex_70.hex_07.Thm_GlobalTheory_GreenBridge_th_ext
import Theorems.hex_df.hex_1f.Thm_GlobalTheory_GreenBridge_unit_pow
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution (L : LabelDatum g) {d : ℕ} (hd : 0 < d) (θ : (KK g d)ˣ →* ℂˣ) :
    ∃ x : Fbar g, x ^ (g ^ d - 1) = 1 ∧ θ = th L hd x := by
  have hp := gen_prim L hd
  haveI : NeZero (g ^ d - 1) := ⟨(N_pos' hd).ne'⟩
  have hq : IsPrimitiveRoot (L.teich (L.gen d)) (g ^ d - 1) := by
    refine ⟨by rw [← map_pow, hp.pow_eq_one, map_one], fun l hl => hp.dvd_of_pow_eq_one l ?_⟩
    rw [← map_pow, ← map_one L.teich] at hl
    exact L.teich_inj _ _ (pow_ne_zero _ (ne_zero_of hd hp.pow_eq_one)) one_ne_zero hl
  have h1 : ((θ (uu L hd) : ℂˣ) : ℂ) ^ (g ^ d - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← orderOf_uu L hd, pow_orderOf_eq_one, map_one, Units.val_one]
  obtain ⟨m, -, hm⟩ := hq.eq_pow_of_pow_eq_one h1
  refine ⟨L.gen d ^ m, unit_pow hp.pow_eq_one m, th_ext L hd ?_⟩
  rw [th_uu L hd (unit_pow hp.pow_eq_one m), map_pow, hm]
end GlobalTheory.GreenBridge
