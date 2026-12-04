-- Prove2me | solution 1 for GlobalTheory.ChosenPrimes.norm_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:50:19.4052+00:00
-- url     : https://prove2.me/submissions/e501d72f-d516-4dda-9ecd-736d2403cce8

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Theorems.hex_6d.hex_ee.Thm_GlobalTheory_ChosenPrimes_apply_root
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open scoped Pointwise
open GlobalTheory GlobalTheory.ChosenPrimes
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
namespace GlobalTheory.ChosenPrimes
theorem _root_.solution [IsAlgClosure F Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    {n : ℕ} (hn1 : 1 < n) (hn : ((n : ℕ) : 𝓞 F) ∉ v.asIdeal) {σ : G F Ω} {q : ℕ} (hσ : IsFrob A q σ)
    (h : σ ∈ rootFix F Ω n) : q % n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero (n : Ω) := ⟨Nat.cast_ne_zero.mpr hn0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  have h1 : σ ζ = ζ ^ q := apply_root hA hn0 hn hσ.2 hζ.pow_eq_one
  have h2 : σ ζ = ζ := (show ∀ ζ : Ω, ζ ^ n = 1 → σ ζ = ζ from h) ζ hζ.pow_eq_one
  have h3 : ζ ^ q = ζ ^ 1 := by rw [← h1, h2, pow_one]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  rcases Nat.eq_zero_or_pos q with hq | hq
  ·
    subst hq
    have hd : n ∣ 1 := (hζ.pow_eq_one_iff_dvd 1).mp (by rw [← h3, pow_zero])
    have := Nat.le_of_dvd one_pos hd
    omega
  · have h4 : ζ ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ hζ0
      rw [← pow_succ, Nat.sub_add_cancel hq, h3, pow_one, one_mul]
    have h5 : 1 ≡ q [MOD n] := (Nat.modEq_iff_dvd' hq).mpr ((hζ.pow_eq_one_iff_dvd _).mp h4)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hn1] at h5
    exact h5.symm
end GlobalTheory.ChosenPrimes
