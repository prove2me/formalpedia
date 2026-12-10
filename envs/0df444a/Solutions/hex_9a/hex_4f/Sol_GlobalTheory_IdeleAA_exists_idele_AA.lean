-- Prove2me | solution 1 for GlobalTheory.IdeleAA.exists_idele_AA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:23.463632+00:00
-- url     : https://prove2.me/submissions/a8da9946-1f10-4a51-8bd8-30591b37890e

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Theorems.hex_b3.hex_0e.Thm_GlobalTheory_IdeleAA_alpha_mul_inv
import Theorems.hex_13.hex_37.Thm_GlobalTheory_IdeleAA_lat_iff
import Theorems.hex_9c.hex_69.Thm_GlobalTheory_IdeleAA_cond_iff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_79.hex_27.Thm_Formalism_FourierDecayAlt_P_A6x3_lat_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8b.hex_1a.Thm_Formalism_FourierDecayAlt_P_Wd1_cond_iff
import Theorems.hex_71.hex_ff.Thm_Formalism_FourierDecayAlt_P_Wd6_cond_iff
import Theorems.hex_e3.hex_8d.Thm_Formalism_FourierDecayAlt_P_Wd7_cond_iff
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_31.hex_81.Thm_GlobalTheory_LatVacFull_AA_ne_zero
import Theorems.hex_dc.hex_6f.Thm_GlobalTheory_T_fractionalIdeal_generated_by_one_almostEverywhere
import Theorems.hex_8b.hex_b1.Thm_GlobalTheory_T_fractionalIdeal_localGenerator_at_basePrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open Classical
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.IdeleAA
variable {D : D7}
namespace GlobalTheory.IdeleAA
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ α : (AE D)ˣ, ∀ x : Pl D, (∀ (S : HSp D) (L : Lat S) (y : Fin S.rank → AE D), y ∈ latA S L (· = x) ↔ ((α⁻¹ : (AE D)ˣ) : AE D) • y ∈ latV S L (· = x)) ∧ ∀ s ∈ idAt D (· = x), ((∀ o ∈ intAt D (· = x), psiE ψ (s * o) = 1) ↔ incA D D.host.xi0⁻¹ * ((α⁻¹ : (AE D)ˣ) : AE D) * cA D ((α⁻¹ : (AE D)ˣ) : AE D) * s ∈ intAt D (· = x)) := by
  intro D ψ hψ
  have hAA := Formalism.L2.Pj.AA_ne_zero Formalism.IndefR.Fin.factPrincipalDatum D
  have hloc := GlobalTheory.T.fractionalIdeal_localGenerator_at_basePrime D D.host.AA hAA
  obtain ⟨S, hS⟩ := GlobalTheory.T.fractionalIdeal_generated_by_one_almostEverywhere D D.host.AA hAA
  let a : Pl D → D.host.E := fun v => if v ∈ S then (hloc v).choose else 1
  have hpos : ∀ v ∈ S, a v = (hloc v).choose := fun v hv => if_pos hv
  have ha : ∀ v ∉ S, a v = 1 := fun v hv => if_neg hv
  have h0 : ∀ v, a v ≠ 0 := fun v => by
    by_cases hv : v ∈ S
    · rw [hpos v hv]; exact (hloc v).choose_spec.1
    · rw [ha v hv]; exact one_ne_zero
  have hgen : ∀ v, ∃ c : 𝓞 D.host.F, c ∉ v.asIdeal ∧ ((c : D.host.F) : D.host.E) * a v ∈ D.host.AA ∧
      ∀ b ∈ D.host.AA, ∃ o : 𝓞 D.host.E, ((c : D.host.F) : D.host.E) * b = a v * (o : D.host.E) := fun v => by
    by_cases hv : v ∈ S
    · rw [hpos v hv]; exact (hloc v).choose_spec.2
    · rw [ha v hv]
      obtain ⟨c, hc, hcA, hcb⟩ := hS v hv
      refine ⟨c, hc, by rwa [mul_one], fun b hb => ?_⟩
      obtain ⟨o, ho⟩ := hcb b hb
      exact ⟨o, by rw [ho, one_mul]⟩
  refine ⟨⟨alpha S a, alpha S (fun v => (a v)⁻¹), alpha_mul_inv S a ha h0, by rw [mul_comm]; exact alpha_mul_inv S a ha h0⟩,
    fun x => ⟨fun Sp L y => lat_iff S a ha h0 hgen Sp L x y, fun s hs => cond_iff hψ S a ha h0 hgen x s hs⟩⟩
end GlobalTheory.IdeleAA
