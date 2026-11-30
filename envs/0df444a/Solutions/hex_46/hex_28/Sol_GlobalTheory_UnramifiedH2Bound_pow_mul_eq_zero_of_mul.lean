-- Prove2me | solution 1 for GlobalTheory.UnramifiedH2Bound.pow_mul_eq_zero_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:49:59.466601+00:00
-- url     : https://prove2.me/submissions/1e9791b2-77bc-4ee4-a4ff-008bdc89d945

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPowMovesPadicRootOfUnity
import Definitions.hex_23.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulEqZeroOfMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.UnramifiedH2Bound
open GlobalTheory.ShapeNeg GlobalTheory.CyclotomicH2Bound
namespace GlobalTheory.UnramifiedH2Bound
theorem _root_.solution {p : ℕ} (hp : p.Prime) {n m : ℕ} {b : ℤ} (hb : ¬ ((p : ℤ) ^ m ∣ b))
    {x : ZMod (p ^ n)} (hx : (b : ZMod (p ^ n)) * x = 0) : ((p ^ m : ℕ) : ZMod (p ^ n)) * x = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩

  have hbx : b • x = 0 := by rwa [zsmul_eq_mul]
  have h1 : (addOrderOf x : ℤ) ∣ b := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hbx
  have h2 : addOrderOf x ∣ p ^ n := by
    have := addOrderOf_dvd_card (x := x)
    rwa [ZMod.card] at this
  obtain ⟨j, -, hjx⟩ := (Nat.dvd_prime_pow hp).mp h2
  have hjm : j < m := by
    by_contra hcon
    push Not at hcon
    apply hb
    rw [hjx] at h1
    exact (pow_dvd_pow (p : ℤ) hcon).trans (by exact_mod_cast h1)
  have h3 : addOrderOf x ∣ p ^ m := by
    rw [hjx]; exact pow_dvd_pow _ hjm.le
  have h4 : (p ^ m : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h3
  rwa [nsmul_eq_mul] at h4
end GlobalTheory.UnramifiedH2Bound
