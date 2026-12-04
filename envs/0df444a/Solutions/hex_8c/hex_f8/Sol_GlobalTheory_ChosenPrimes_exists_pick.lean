-- Prove2me | solution 1 for GlobalTheory.ChosenPrimes.exists_pick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:47:33.645211+00:00
-- url     : https://prove2.me/submissions/411d741a-4f47-49ed-b9f4-aed0806ae983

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
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_ChosenPrimes_finite_over
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_TwistDet_isFrob_smul
import Theorems.hex_d7.hex_93.Thm_GlobalTheory_TwistDet_normV_conj
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
import Theorems.hex_01.hex_d3.Thm_ReciprocityTheory_Gal_inv_mul_mem_Ine_of_isFrob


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
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
namespace GlobalTheory.ChosenPrimes
theorem _root_.solution (hC : Cheb) {V : Subgroup (GE N)} (hV : IsOpen (V : Set (GE N))) (hN : V.Normal) (g : GE N)
    {T : Set (PlE D.host)} (hT : T.Finite) : ∃ P, Pick N V g T P := by
  obtain ⟨P, hPA, hdeg, -, B, hB, hBV, σ₀, hσ₀, hσ₀g⟩ :=
    hC D.host.E N.Om V hV hN g (finite_over hT).toFinset
  have hnorm : ∀ w : PlE D.host, Ideal.absNorm w.asIdeal = normV w := fun w => by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have hiff := (GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified D.host.E).1
  refine ⟨P, ?_⟩
  unfold Pick
  refine ⟨fun w hw => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · intro hwT
    apply hPA
    rw [Set.Finite.mem_toFinset]
    exact ⟨w, hwT, GlobalTheory.TwistDet.over_symm hw⟩
  · rcases hw with rfl | hw
    · exact hdeg
    ·
      rw [← hiff, hnorm, GlobalTheory.TwistDet.normV_conj hw, ← hnorm, hiff]
      exact hdeg
  ·
    obtain ⟨k, hk⟩ := ReciprocityTheory.Gal.exists_smul_eq_of_isPlaceOver hB (N.plOm.2 P)
    rw [← hk] at hσ
    have h1 := GlobalTheory.TwistDet.isFrob_smul hσ k⁻¹
    rw [inv_smul_smul] at h1
    have h2 : σ₀⁻¹ * (k⁻¹ * σ * k⁻¹⁻¹) ∈ V := hBV (ReciprocityTheory.Gal.inv_mul_mem_Ine_of_isFrob hσ₀ h1)
    refine ⟨k⁻¹, ?_⟩
    have h3 := V.mul_mem (hN.conj_mem _ h2 σ₀) hσ₀g
    convert h3 using 1
    group
end GlobalTheory.ChosenPrimes
