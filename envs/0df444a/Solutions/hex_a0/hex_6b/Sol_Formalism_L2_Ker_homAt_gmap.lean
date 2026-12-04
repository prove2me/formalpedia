-- Prove2me | solution 1 for Formalism.L2.Ker.homAt_gmap
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:20:47.275758+00:00
-- url     : https://prove2.me/submissions/95a4132f-e0e4-4e6c-8c79-fde53ba0f352

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem solution {m n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E))) (g : Sp E m ≃ₗ[E] Sp E m) (g' : Sp E n ≃ₗ[E] Sp E n)
    (N : Submodule (𝓞 E) (Sp E m)) (N' : Submodule (𝓞 E) (Sp E n)) :
    homAt S (gmap g N) (gmap g' N') = (homAt S N N').map (conjE g g' : HomE E m n →ₗ[𝓞 E] HomE E m n) := by
  have hsm : ∀ {k : ℕ} (h : Sp E k ≃ₗ[E] Sp E k) (s : 𝓞 E) (v : Sp E k), h (s • v) = s • h v := by
    intro k h s v
    rw [← algebraMap_smul E s v, map_smul, algebraMap_smul]
  have hloc : ∀ {k : ℕ} (h : Sp E k ≃ₗ[E] Sp E k) (M : Submodule (𝓞 E) (Sp E k)) (P : HeightOneSpectrum (𝓞 E))
      (y : Sp E k), y ∈ localization₂ P.asIdeal (gmap h M) ↔ h.symm y ∈ localization₂ P.asIdeal M := by
    intro k h M P y
    change (∃ s ∈ P.asIdeal.primeCompl, s • y ∈ gmap h M) ↔ (∃ s ∈ P.asIdeal.primeCompl, s • h.symm y ∈ M)
    constructor
    · rintro ⟨s, hs, z, hz, hzy⟩
      refine ⟨s, hs, ?_⟩
      have : h.symm (s • y) = z := by
        rw [← hzy]; exact h.symm_apply_apply z
      rw [← hsm h.symm, this]; exact hz
    · rintro ⟨s, hs, hm⟩
      refine ⟨s, hs, _, hm, ?_⟩
      change h (s • h.symm y) = s • y
      rw [hsm h, LinearEquiv.apply_symm_apply]
  ext x
  rw [Submodule.mem_map_equiv]
  change (∀ P ∈ S, ∀ y ∈ localization₂ P.asIdeal (gmap g N), x y ∈ localization₂ P.asIdeal (gmap g' N')) ↔
    (∀ P ∈ S, ∀ y ∈ localization₂ P.asIdeal N, (conjE g g').symm x y ∈ localization₂ P.asIdeal N')
  have hc : ∀ y, (conjE g g').symm x y = g'.symm (x (g y)) := fun y => rfl
  constructor
  · intro hx P hP y hy
    rw [hc, ← hloc]
    apply hx P hP
    rw [hloc, LinearEquiv.symm_apply_apply]; exact hy
  · intro hx P hP y hy
    rw [hloc] at hy ⊢
    have := hx P hP _ hy
    rw [hc, LinearEquiv.apply_symm_apply] at this
    exact this
