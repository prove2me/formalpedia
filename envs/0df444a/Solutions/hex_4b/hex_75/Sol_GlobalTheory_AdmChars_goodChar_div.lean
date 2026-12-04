-- Prove2me | solution 1 for GlobalTheory.AdmChars.goodChar_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:20.273485+00:00
-- url     : https://prove2.me/submissions/5c85105c-9e65-4e11-aa5a-70cd4266db5b

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsNumberFieldFg
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Theorems.hex_c3.hex_87.Thm_GlobalTheory_AdmChars_cConj_mem_dec
import Theorems.hex_06.hex_89.Thm_GlobalTheory_AdmChars_moveVal_moveVal
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_07.hex_5f.Thm_GlobalTheory_TwistDet_isConjPl_symm
import Theorems.hex_88.hex_44.Thm_GlobalTheory_TwistDet_isOpen_comap_cConj
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_TwistDet_mem_placesOver_conj
import Theorems.hex_e0.hex_94.Thm_GlobalTheory_TwistDet_ne_of_isSplitPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.QNorm WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.AdmChars
open Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.TwistDet GlobalTheory.AntiRamConj
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
namespace GlobalTheory.AdmChars
theorem _root_.solution {i : X.Tw} {M : ℕ} {P : PlE D.host} (hP : IsSplitPl D.host P)
    {χ : GE N →* Multiplicative (ZMod (X.l i ^ M))} (h1 : IsOpen (χ.ker : Set (GE N))) (h2 : TrivAbove χ (X.l i))
    (h3 : ∀ v, v ≠ P → ∀ A : ValuationSubring N.Om, IsPlaceOver A v → ∀ σ ∈ Ine (F := D.host.E) A, χ σ = 1)
    (h4 : ∀ A : ValuationSubring N.Om, IsPlaceOver A P → ∀ c, ∃ σ ∈ Ine (F := D.host.E) A, χ σ = c) :
    GoodChar X i M P (χ / χ.comp (cConj X)) := by
  have hv : ∀ g, (χ / χ.comp (cConj X)) g = χ g / χ (cConj X g) := fun _ => rfl
  refine ⟨?_, fun g g' hg => ?_, fun v hv' A hA σ hσ => ?_, fun v hv' A hA σ hσ => ?_, fun v hv' A hA c => ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := χ.ker ⊓ χ.ker.comap (cConj X)) (fun g hg => ?_)
      (h1.inter (isOpen_comap_cConj X h1))
    rw [MonoidHom.mem_ker, hv, show χ g = 1 from hg.1, show χ (cConj X g) = 1 from hg.2, div_one]
  · obtain rfl : g' = cConj X g := AlgEquiv.ext hg
    rw [hv, hv, cConj_cConj, inv_div]
  · obtain ⟨w, hw⟩ := exists_isConjPl v
    rw [hv, h2 v hv' A hA σ hσ, h2 w (mem_placesOver_conj hw hv') _ (isPlaceOver_moveVal_cc X hw hA) _
      (cConj_mem_dec X hσ), div_one]
  · obtain ⟨w, hw⟩ := exists_isConjPl v
    rw [hv, h3 v (fun e => hv' (Or.inl e)) A hA σ hσ,
      h3 w (by rintro rfl; exact hv' (Or.inr (isConjPl_symm hw))) _ (isPlaceOver_moveVal_cc X hw hA) _
        (cConj_mem_ine X hσ), div_one]
  · rcases hv' with rfl | hc
    · obtain ⟨w, hw⟩ := exists_isConjPl v
      obtain ⟨σ, hσ, e⟩ := h4 A hA c
      exact ⟨σ, hσ, by rw [hv, e, h3 w (ne_of_isSplitPl hP hw).symm _ (isPlaceOver_moveVal_cc X hw hA) _
        (cConj_mem_ine X hσ), div_one]⟩
    · obtain ⟨σ, hσ, e⟩ := h4 _ (isPlaceOver_moveVal_cc X (isConjPl_symm hc) hA) c⁻¹
      have hσ' := cConj_mem_ine X hσ
      rw [moveVal_moveVal] at hσ'
      exact ⟨_, hσ', by rw [hv, cConj_cConj, e, h3 v (ne_of_isSplitPl hP hc).symm A hA _ hσ', one_div, inv_inv]⟩
end GlobalTheory.AdmChars
