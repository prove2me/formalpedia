-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.IsoOpen.trace_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:25.220689+00:00
-- url     : https://prove2.me/submissions/b8aa7d01-40ea-4f77-a3cf-bf63f37256e6

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sig_twice
import Theorems.hex_04.hex_ce.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sig_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CompanionTheory.SaGen.IsoOpen
theorem _root_.solution (h : IsCMExt F E σ) (e : E) : ∃ f : F, e + σ e = algebraMap F E f := by
  classical
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  let φ : E →ₗ[F] E := σ.toLinearMap - LinearMap.id
  have hφ : ∀ x, φ x = σ x - x := fun x => rfl
  have hker : (Submodule.span F {(1 : E)}) = LinearMap.ker φ := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearMap.mem_ker, hφ, ← Algebra.algebraMap_eq_smul_one, AlgHom.commutes, sub_self]
    · have h1 := φ.finrank_range_add_finrank_ker
      rw [h.2.2.1] at h1
      have hr : 0 < Module.finrank F (LinearMap.range φ) := by
        obtain ⟨y, hy⟩ := sig_ne h
        refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨φ y, LinearMap.mem_range_self _ _⟩, fun h0 => hy ?_⟩
        have h3 : φ y = 0 := congrArg Subtype.val h0
        rw [hφ] at h3
        exact sub_eq_zero.1 h3
      rw [finrank_span_singleton (one_ne_zero)]
      omega
  have hm : e + σ e ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ, map_add, sig_twice h]
    ring
  rw [← hker] at hm
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.1 hm
  exact ⟨f, by rw [← hf, Algebra.algebraMap_eq_smul_one]⟩
end GlobalTheory.CompanionTheory.SaGen.IsoOpen
