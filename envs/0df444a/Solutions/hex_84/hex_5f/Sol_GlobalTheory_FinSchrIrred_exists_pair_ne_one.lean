-- Prove2me | solution 1 for GlobalTheory.FinSchrIrred.exists_pair_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:45.205811+00:00
-- url     : https://prove2.me/submissions/3df8d4b6-e746-440b-bf00-d05b9ac6db64

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.FinSchrIrred
namespace GlobalTheory.FinSchrIrred
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (ψ : AddChar (AF F) ℂ)
    (hnt : ∀ v : HeightOneSpectrum (𝓞 F), ∃ t : Fv F v, psiLoc ψ v t ≠ 1) {z : κ → Af F} (hz : z ≠ 0) :
    ∃ b : κ → Af F, ψ (finA F (z ⬝ᵥ b)) ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.1 hz
  obtain ⟨v, hv⟩ : ∃ v, evalV F v (z i) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hi (GlobalTheory.AdelicU.af_ext fun u => by rw [h u, map_zero])
  obtain ⟨t, ht⟩ := hnt v
  refine ⟨Pi.single i (GlobalTheory.AdelicU.singleFin v ((evalV F v (z i))⁻¹ * t)), ?_⟩
  have : z ⬝ᵥ Pi.single i (GlobalTheory.AdelicU.singleFin v ((evalV F v (z i))⁻¹ * t)) = GlobalTheory.AdelicU.singleFin v t := by
    rw [dotProduct_single]
    refine GlobalTheory.AdelicU.af_ext fun u => ?_
    rw [map_mul]
    by_cases hu : u = v
    · subst hu
      rw [GlobalTheory.AdelicU.evalV_singleFin_self, GlobalTheory.AdelicU.evalV_singleFin_self, mul_inv_cancel_left₀ hv]
    · rw [GlobalTheory.AdelicU.evalV_singleFin_ne hu, GlobalTheory.AdelicU.evalV_singleFin_ne hu, mul_zero]
  rw [this]
  exact ht
end GlobalTheory.FinSchrIrred
