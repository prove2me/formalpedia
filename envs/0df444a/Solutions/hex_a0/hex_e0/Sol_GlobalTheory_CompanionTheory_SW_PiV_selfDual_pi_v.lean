-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.PiV.selfDual_pi_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:27:49.679059+00:00
-- url     : https://prove2.me/submissions/9d6e8344-6b10-4c7f-a429-a4199f921bcc

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_ea.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HarrisTaylorCardKilledByIdealEqAbsNormPow
import Definitions.hex_79.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_SelfDualLatticeFiltrationCharacter
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_cd.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePi
import Theorems.hex_9a.hex_a1.Thm_GlobalTheory_CompanionTheory_SW_PiV_ball_isCompact
import Theorems.hex_4c.hex_57.Thm_GlobalTheory_CompanionTheory_SW_PiV_ball_isOpen
import Theorems.hex_14.hex_99.Thm_GlobalTheory_CompanionTheory_SW_PiV_exists_ball_of_isCompact
import Theorems.hex_dc.hex_bd.Thm_GlobalTheory_CompanionTheory_SW_PiV_exists_ball_subset
import Theorems.hex_1f.hex_03.Thm_GlobalTheory_CompanionTheory_SW_PiV_psiV_add
import Theorems.hex_c0.hex_86.Thm_GlobalTheory_CompanionTheory_SW_PiV_ann_isCompact
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5a.hex_04.Thm_GlobalTheory_CompanionTheory_AdeleCharLocal_char_nontrivial_at_every_place
import Theorems.hex_b6.hex_50.Thm_GlobalTheory_CompanionTheory_SW_FourierPi_selfDual_pi
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiV
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.CompanionTheory.SW.PiV
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (v : HeightOneSpectrum (𝓞 F)) (k : Measure (Fv F v)), SelfDual k (fun s t => psiV F ψ v (s * t)) → ∀ (ι : Type) [Fintype ι], SelfDual (Measure.pi fun _ : ι => k) (fun x y => psiV F ψ v (x ⬝ᵥ y)) := by
  intro F _ _ ψ hψ v k hk ι _
  obtain ⟨h1, h2, h3, h4, -⟩ := GlobalTheory.CompanionTheory.SW.LocFv.isLocR_Fv F v
  haveI := h1
  haveI := h2
  haveI := h3
  haveI := h4
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  obtain ⟨hc, y, hy⟩ := (GlobalTheory.CompanionTheory.AdeleCharLocal.char_nontrivial_at_every_place F ψ hψ).1 v
  have ha := psiV_add ψ v
  have hn : ∀ x, ‖psiV F ψ v x‖ = 1 := fun x => hψ.2.1 _
  refine GlobalTheory.CompanionTheory.SW.FourierPi.selfDual_pi (Fv F v) (psiV F ψ v) hc ha hn k hk
    ⟨ball v 0, ball_isCompact 0, ball_isOpen 0⟩
    (fun L _ hLo => ann_isCompact hc (GlobalTheory.CompanionTheory.SW.FourierPi.psi_zero ha hn) hy L hLo)
    (fun K hK => ?_) (fun U hU => ?_) ι
  · obtain ⟨m, hm⟩ := exists_ball_of_isCompact K hK
    exact ⟨ball v m, ball_isCompact m, ball_isOpen m, hm⟩
  · obtain ⟨m, hm⟩ := exists_ball_subset U hU
    exact ⟨ball v m, ball_isCompact m, ball_isOpen m, hm⟩
end GlobalTheory.CompanionTheory.SW.PiV
