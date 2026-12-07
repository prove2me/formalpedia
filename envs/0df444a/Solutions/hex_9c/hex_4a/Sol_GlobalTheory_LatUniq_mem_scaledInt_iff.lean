-- Prove2me | solution 1 for GlobalTheory.LatUniq.mem_scaledInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:42.292736+00:00
-- url     : https://prove2.me/submissions/094032d0-91d6-4132-bd23-b8fd78fdce87

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoissonStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariant
import Theorems.hex_df.hex_05.Thm_GlobalTheory_LatUniq_coe_mem_ints_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f0.hex_3c.Thm_GlobalTheory_EvAdm_mem_scaledInt
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LatUniq
namespace GlobalTheory.LatUniq
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} {a : F} (ha : a ≠ 0) (ξ : κ → F) :
    (fun i => algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) ∈ GlobalTheory.EvAdm.scaledInt F κ a ↔
      ∀ i, ∃ z : 𝓞 F, ξ i = a * (z : F) := by
  rw [GlobalTheory.EvAdm.mem_scaledInt]
  have key : ∀ (i : κ) (v : HeightOneSpectrum (𝓞 F)),
      (algebraMap F (v.adicCompletion F) a)⁻¹ * (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) v =
        ((a⁻¹ * ξ i : F) : v.adicCompletion F) := by
    intro i v
    have h1 : (algebraMap F (FiniteAdeleRing (𝓞 F) F) (ξ i)) v = algebraMap F (v.adicCompletion F) (ξ i) := rfl
    rw [h1, ← map_inv₀, ← map_mul]
    rfl
  constructor
  · intro h i
    have hv : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (a⁻¹ * ξ i) ≤ 1 := fun v => by
      have := h i v
      rw [key] at this
      exact (coe_mem_ints_iff v _).mp this
    obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hv
    refine ⟨z, ?_⟩
    have hz' : ((z : 𝓞 F) : F) = a⁻¹ * ξ i := hz
    rw [hz', ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  · intro h i v
    obtain ⟨z, hz⟩ := h i
    rw [key, hz, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    exact (coe_mem_ints_iff v _).mpr (HeightOneSpectrum.valuation_le_one v z)
end GlobalTheory.LatUniq
