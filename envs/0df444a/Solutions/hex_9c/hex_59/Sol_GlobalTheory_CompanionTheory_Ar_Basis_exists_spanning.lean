-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.exists_spanning
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:05.793555+00:00
-- url     : https://prove2.me/submissions/d1915288-4a75-491e-9997-1a7159ddebca

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
import Theorems.hex_c6.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_image_element

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {R R' B B' ι : Type} [CommRing R] [CommRing R'] [IsDomain R']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R' B'] [Module.IsTorsionFree R' B']
    (φ : R →+* R') (I : ι → Ideal R) (b : ∀ i, I i →ₗ[R] B)
    (hsup : ⨆ i, LinearMap.range (b i) = ⊤) (io : B →ₛₗ[φ] B')
    (hspan : Submodule.span R' (Set.range io) = ⊤) (y : ι → R') (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, (I i).map φ = Ideal.span {y i}) :
    ∃ e : ι → B', Submodule.span R' (Set.range e) = ⊤ := by
  choose e he using fun i => exists_image_element φ (I i) (b i) io (y i)
    (by rw [hy i]; exact Ideal.mem_span_singleton_self _)
  refine ⟨e, ?_⟩
  set S := Submodule.span R' (Set.range e) with hS
  have hle : (⨆ i, LinearMap.range (b i)) ≤ S.comap io := by
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    have hmem : φ a ∈ (I i).map φ := Ideal.mem_map_of_mem φ a.2
    rw [hy i, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, hr⟩ := hmem
    have h1 := he i a
    rw [← hr, mul_comm, mul_smul] at h1
    have h2 : r • e i = io (b i a) := smul_right_injective B' (hy0 i) h1
    change io (b i a) ∈ S
    rw [← h2]
    exact S.smul_mem r (Submodule.subset_span ⟨i, rfl⟩)
  rw [hsup] at hle
  rw [eq_top_iff, ← hspan]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  exact hle (Submodule.mem_top (x := x))
end GlobalTheory.CompanionTheory.Ar.Basis
