-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatPolyB.padic_poly_graded_smul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:07.060528+00:00
-- url     : https://prove2.me/submissions/81691358-fa02-4fe8-85bb-2f80a67dc605

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_e1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedPolyLatticeHyp
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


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
open DividedPowers CrystallineSemistableComparison.Pb Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatPolyB
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatPolyB
theorem _root_.solution (m i : ℕ) (hi : i < m) (a : ℤ_[l][X])
    (b : ℚ_[l][X] ⧸ Ideal.span {(X : ℚ_[l][X]) ^ m})
    (h : ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) a *
      ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) X ^ i =
      ((Ideal.Quotient.mk (Ideal.span {(X : ℚ_[l][X]) ^ m})).comp (Polynomial.mapRingHom (PadicInt.Coe.ringHom (p := l)))) X ^ (i + 1) * b) :
    X ∣ a := by
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X] at h
  rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have h1 : (X : ℚ_[l][X]) ^ (i + 1) ∣ a.map (PadicInt.Coe.ringHom (p := l)) * X ^ i := by
    have h2 : (X : ℚ_[l][X]) ^ (i + 1) ∣ a.map (PadicInt.Coe.ringHom (p := l)) * X ^ i - X ^ (i + 1) * b' :=
      (pow_dvd_pow _ hi).trans h
    exact (dvd_sub_left (Dvd.intro _ rfl)).1 h2
  rw [pow_succ', mul_comm] at h1
  have h3 : (X : ℚ_[l][X]) ∣ a.map (PadicInt.Coe.ringHom (p := l)) :=
    (mul_dvd_mul_iff_left (pow_ne_zero i Polynomial.X_ne_zero)).1 (by simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h1)
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_map] at h3
  rw [Polynomial.X_dvd_iff]
  exact PadicInt.coe_eq_zero.1 h3
end GlobalTheory.CompanionTheory.LatPolyB
