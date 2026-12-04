-- Prove2me | solution 1 for GlobalTheory.EtaValues.hv_mem_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:20:59.610749+00:00
-- url     : https://prove2.me/submissions/70143151-6fe7-44ce-b5f2-24cc7441c5af

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_35.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HvMemOfInert
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaValues
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.EtaValues
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F L] (χ : HChar L) (hr : χ.ResEta F)
    {v : HeightOneSpectrum (𝓞 L)} (hu : χ.UnrAt v) (ho : ∀ k : Fˣ, ordF v (upF F k) = ordF (v.under (𝓞 F)) k)
    (h1 : ((v.under (𝓞 F)).asIdeal.primesOver (𝓞 L)).ncard = 1)
    (hN : Ideal.absNorm v.asIdeal = Ideal.absNorm (v.under (𝓞 F)).asIdeal ^ 2) (M : Subfield ℂ) : hv χ v ∈ M := by
  have hab : aboveF (L := L) F (v.under (𝓞 F)) = {v} := by
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.1 h1
    have key : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) = v.under (𝓞 F) → w.asIdeal = Q := fun w hw => by
      have : w.asIdeal ∈ (v.under (𝓞 F)).asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨by rw [← hw]; rfl⟩⟩
      rwa [hQ] at this
    ext P
    rw [aboveF, Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun h => HeightOneSpectrum.ext ((key P h).trans (key v rfl).symm), fun h => by rw [h]; rfl⟩
  have hval : ∀ {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (k : Kˣ),
      IsUnifAt w (atFin w k) ↔ ordF w k = 1 := by
    intro K _ _ w k
    have h : Valued.v ((atFin w k : (w.adicCompletion K)ˣ) : w.adicCompletion K) = w.valuation K (k : K) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (k : K)
    have h0 : w.valuation K (k : K) ≠ 0 := (Valuation.ne_zero_iff _).2 k.ne_zero
    unfold IsUnifAt ordF
    rw [h, ← WithZero.exp_log h0, WithZero.exp_inj, WithZero.log_exp]
    omega
  have hk := (hval _ _).1 (unif_spec (v.under (𝓞 F)))
  have h := hr.1 (v.under (𝓞 F)) (unif (v.under (𝓞 F)))
  rw [HChar.resFin, etaFin, hab, Finset.prod_singleton, MonoidHom.comp_apply, if_pos (Finset.card_singleton _), hk, zpow_one] at h
  have h2 : χ.val v = -1 := (χ.val_eq hu _ ((hval _ _).2 ((ho _).trans hk))).symm.trans h
  unfold hv
  rw [h2, hN, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast, Units.val_neg,
    Units.val_one]
  exact mul_mem (neg_mem (one_mem _)) (inv_mem (natCast_mem _ _))
end GlobalTheory.EtaValues
