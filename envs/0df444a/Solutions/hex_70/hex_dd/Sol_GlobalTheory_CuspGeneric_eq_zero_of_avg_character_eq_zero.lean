-- Prove2me | solution 1 for GlobalTheory.CuspGeneric.eq_zero_of_avg_character_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:31:26.959903+00:00
-- url     : https://prove2.me/submissions/ed8e3197-2376-4177-93ac-8fd774ab21c4

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLatticeStatement
import Definitions.hex_ab.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverageStatement
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Theorems.hex_46.hex_af.Thm_GlobalTheory_CuspGeneric_dot_add_right
import Theorems.hex_eb.hex_1a.Thm_GlobalTheory_CuspGeneric_dot_add_left
import Theorems.hex_eb.hex_3d.Thm_GlobalTheory_CuspGeneric_dot_zero_left
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_CuspGeneric_StdPsi_forall_dot_eq_one_iff
import Theorems.hex_78.hex_80.Thm_GlobalTheory_CuspGeneric_StdPsi_per_twist
import Theorems.hex_0d.hex_12.Thm_GlobalTheory_CuspGeneric_continuous_dot
import Theorems.hex_db.hex_ef.Thm_GlobalTheory_CuspGeneric_isCoLat_ratV
import Theorems.hex_1e.hex_22.Thm_GlobalTheory_SeparatingCharacters_eq_zero_of_coefficients_eq_zero
import Theorems.hex_2f.hex_0f.Thm_GlobalTheory_T_exists_fundamentalDomain_mass_one_cocompactLattice
import Theorems.hex_11.hex_a5.Thm_GlobalTheory_T_setIntegral_fundamentalDomain_eq_mass_mul_average


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
namespace GlobalTheory.CuspGeneric
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι]
    (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ Φ : (ι → Ad E) → ℂ, Per (ratV E ι) Φ →
    (∀ ξ : ι → E, avg (ratV E ι) (fun x => ψ (-dot ξ x) * Φ x) = 0) → Φ = 0 := by
  intro E _ _ ι _ ψ hψ Φ hΦ hco
  letI : MeasurableSpace (ι → Ad E) := borel _
  haveI : BorelSpace (ι → Ad E) := ⟨rfl⟩
  have hL := isCoLat_ratV E ι
  obtain ⟨hd, K, hK, hcov⟩ := id hL
  obtain ⟨μ, 𝓕, hμ, h𝓕, h1⟩ := GlobalTheory.T.exists_fundamentalDomain_mass_one_cocompactLattice (ι → Ad E) (ratV E ι) hL
  haveI := hd
  refine GlobalTheory.SeparatingCharacters.eq_zero_of_coefficients_eq_zero (ι → Ad E) (ratV E ι) K hK hcov (ι → E)
    (fun ξ x => ψ (-dot ξ x)) (fun ξ => hψ.cont.comp (continuous_dot ξ).neg) ?_ ?_ ?_
    (fun ξ x => hψ.norm _) (hψ.forall_dot_eq_one_iff) μ 𝓕 hμ h𝓕 Φ hΦ.1 hΦ.2 ?_
  · intro ξ x y
    rw [dot_add_right, neg_add, AddChar.map_add_eq_mul]
  · intro ξ η x
    rw [dot_add_left, neg_add, AddChar.map_add_eq_mul]
  · intro x
    rw [dot_zero_left, neg_zero, AddChar.map_zero_eq_one]
  · intro ξ
    have h2 := (GlobalTheory.T.setIntegral_fundamentalDomain_eq_mass_mul_average (ι → Ad E) (ratV E ι) hL μ 𝓕 hμ h𝓕 _ (hψ.per_twist hΦ ξ)).2.2.2
    rw [h2, hco ξ, mul_zero]
end GlobalTheory.CuspGeneric
