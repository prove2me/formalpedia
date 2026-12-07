-- Prove2me | solution 1 for GlobalTheory.ThetaCoset.ratFin_mem_scaledInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:06:17.378697+00:00
-- url     : https://prove2.me/submissions/be9d3986-7568-42a0-a35a-308f36dd6cc3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_5d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumCosetLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
noncomputable section
open GlobalTheory GlobalTheory.ThetaCoset
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThetaCoset
theorem _root_.solution {a : F} (ha : a ≠ 0) (ξ : κ → F) :
    ratFin F κ ξ ∈ scaledInt F κ a ↔ ∃ b : κ → 𝓞 F, ξ = fun i => a * (b i : F) := by
  constructor
  · intro h
    have hi : ∀ i, ∃ c : 𝓞 F, (c : F) = a⁻¹ * ξ i := by
      intro i
      obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F (a⁻¹ * ξ i) fun v => by
        have h1 := h i v
        have e : (algebraMap F (v.adicCompletion F) a)⁻¹ * (ratFin F κ ξ i) v =
            algebraMap F (v.adicCompletion F) (a⁻¹ * ξ i) := by
          rw [map_mul, map_inv₀]; rfl
        rw [e, HeightOneSpectrum.mem_adicCompletionIntegers] at h1
        rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact ⟨c, hc⟩
    choose b hb using hi
    refine ⟨b, funext fun i => ?_⟩
    rw [hb i, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · rintro ⟨b, rfl⟩ i v
    have e : (algebraMap F (v.adicCompletion F) a)⁻¹ * (ratFin F κ (fun i => a * (b i : F)) i) v =
        algebraMap F (v.adicCompletion F) ((b i : 𝓞 F) : F) := by
      have e2 : (ratFin F κ (fun i => a * (b i : F)) i) v = algebraMap F (v.adicCompletion F) (a * (b i : F)) := rfl
      rw [e2, map_mul, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 ha), one_mul]
    rw [e, HeightOneSpectrum.mem_adicCompletionIntegers]
    show Valued.v ((((b i : 𝓞 F) : F)) : v.adicCompletion F) ≤ 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact v.valuation_le_one _
end GlobalTheory.ThetaCoset
