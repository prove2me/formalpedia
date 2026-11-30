-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.exists_isPrimeIdem_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:38:39.601559+00:00
-- url     : https://prove2.me/submissions/fb1089d6-d9db-42c7-b164-f172522fd676

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_91.hex_bc.Thm_GlobalTheory_CMPrimeIdele_under_cP
import Theorems.hex_5f.hex_60.Thm_GlobalTheory_CMPrimeIdele_eq_or_eq_cP
import Theorems.hex_fd.hex_26.Thm_GlobalTheory_CMPrimeIdele_exists_placeIdem
import Theorems.hex_10.hex_e7.Thm_GlobalTheory_CMPrimeIdele_ev_mul
import Theorems.hex_f7.hex_74.Thm_GlobalTheory_CMPrimeIdele_ev_add
import Theorems.hex_0d.hex_6c.Thm_GlobalTheory_CMPrimeIdele_ev_zero
import Theorems.hex_57.hex_45.Thm_P2M_GlobalTheory_CMPrimeIdele_Comp_ext__3b99daa443cc
import Theorems.hex_fe.hex_f9.Thm_GlobalTheory_CMPrimeIdele_exists_delta
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_CMPrimeIdele_delta_unique
import Theorems.hex_05.hex_20.Thm_GlobalTheory_CMPrimeIdele_delta_idem
import Theorems.hex_76.hex_0d.Thm_GlobalTheory_CMPrimeIdele_tie_iff
import Theorems.hex_08.hex_d5.Thm_GlobalTheory_CMPrimeIdele_delta_conj
import Theorems.hex_55.hex_d9.Thm_GlobalTheory_CMPrimeIdele_place_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
variable {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
variable (hΦ : Comp Φ)
include hΦ
namespace GlobalTheory.CMPrimeIdele
theorem _root_.solution (hσ : IsCMExt F E σ) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ e f, e * e = e ∧ IsPrimeIdem σ P e f := by
  obtain ⟨e, he⟩ := exists_delta hΦ P
  obtain ⟨ε, hε⟩ := exists_placeIdem (P.under (𝓞 F))
  obtain ⟨h0, h1, h2⟩ := place_comp hΦ hε
  have hi := delta_idem hΦ he
  have ht := (tie_iff hΦ hi he.1 P).2 he
  by_cases hc : cP hσ P = P
  · refine ⟨e, e, hi, Or.inr ⟨rfl, ⟨_, ε, hε,
      delta_unique hΦ he ⟨h0, h1 P rfl, fun Q hQ => h2 Q fun h => ?_⟩⟩, ht⟩⟩
    exact (eq_or_eq_cP hσ h).elim hQ fun h => hQ (h.trans hc)
  · have he' := delta_conj hΦ hσ he
    refine ⟨e, _, hi, Or.inl ⟨⟨⟨hi, ?_, _, ε, hε, ?_⟩, ht⟩, rfl⟩⟩
    · refine hΦ.ext' (by rw [RingHom.map_mul, he.1, zero_mul, RingHom.map_zero]) fun Q => ?_
      rw [ev_mul, ev_zero]
      by_cases hQ : Q = P
      · subst hQ
        rw [he'.2.2 Q (Ne.symm hc), mul_zero]
      · rw [he.2.2 Q hQ, zero_mul]
    · refine hΦ.ext' (by rw [RingHom.map_add, he.1, he'.1, add_zero, h0]) fun Q => ?_
      rw [ev_add]
      by_cases hQ : Q = P
      · subst hQ
        rw [he.2.1, he'.2.2 Q (Ne.symm hc), add_zero, h1 Q rfl]
      · by_cases hQ' : Q = cP hσ P
        · subst hQ'
          rw [he.2.2 _ hQ, he'.2.1, zero_add, h1 _ (under_cP hσ P)]
        · rw [he.2.2 Q hQ, he'.2.2 Q hQ', add_zero, h2 Q fun h => (eq_or_eq_cP hσ h).elim hQ hQ']
end GlobalTheory.CMPrimeIdele
