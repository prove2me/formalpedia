-- Prove2me | solution 1 for GlobalTheory.ConeArchBCont.exists_bound_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:27:42.266164+00:00
-- url     : https://prove2.me/submissions/fde593c9-d28b-40ec-b705-9ca9ad72ad07

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_1d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactZeroInf
import Definitions.hex_78.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEval
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_c5.hex_e9.Thm_GlobalTheory_schwartzMap_barrelledSpace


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine GlobalTheory.ThK.RealB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeArchBCont
open GlobalTheory.ConeArchB GlobalTheory.ArchUniq GlobalTheory.RealWeil
open scoped Classical
namespace GlobalTheory.ConeArchBCont
theorem _root_.solution {D₁ D₂ : Type} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] {ι : Type} (A : ι → SchwartzMap D₁ ℂ →L[ℂ] SchwartzMap D₂ ℂ)
    (h : ∀ f (a n : ℕ), ∃ C : ℝ, ∀ i, SchwartzMap.seminorm ℂ a n (A i f) ≤ C) (a n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), ∀ i f,
      SchwartzMap.seminorm ℂ a n (A i f) ≤ C * (s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f := by
  haveI : BarrelledSpace ℂ (SchwartzMap D₁ ℂ) := GlobalTheory.schwartzMap_barrelledSpace D₁
  have hp := schwartz_withSeminorms ℂ D₁ ℂ
  have hq := schwartz_withSeminorms ℂ D₂ ℂ
  have hUE : UniformEquicontinuous ((↑) ∘ A) := hq.banach_steinhaus fun q x => by
    obtain ⟨C, hC⟩ := h x q.1 q.2
    exact ⟨C, Set.forall_mem_range.2 fun i => hC i⟩
  obtain ⟨p, hpc, hpk⟩ := (hq.uniformEquicontinuous_iff_exists_continuous_seminorm
    (fun i => (A i : SchwartzMap D₁ ℂ →ₗ[ℂ] SchwartzMap D₂ ℂ))).1 hUE (a, n)
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hp p hpc
  refine ⟨s, C, fun i f => ?_⟩
  calc SchwartzMap.seminorm ℂ a n (A i f) ≤ p f := hpk i f
    _ ≤ (C • s.sup (schwartzSeminormFamily ℂ D₁ ℂ)) f := hC f
    _ = _ := by rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
end GlobalTheory.ConeArchBCont
