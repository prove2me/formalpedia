-- Prove2me | solution 1 for GlobalTheory.formallyUnramified_of_finite_map_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:16.338895+00:00
-- url     : https://prove2.me/submissions/cfd170bf-8025-43e4-a0a4-ab49e544cccf

import Mathlib
import Definitions.hex_ef.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedOfResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    {A B R : Type} [CommRing A] [CommRing B] [IsLocalRing B] [CommRing R] [IsLocalRing R]
    (ι : A →+* B) (ψ : B →+* R) (hψ : ψ.Finite) (hm : (maximalIdeal B).map ψ = maximalIdeal R)
    (hu : ((residue R).comp (ψ.comp ι)).FormallyUnramified) : ψ.FormallyUnramified := by
  have hloc : IsLocalHom ψ := by
    refine ⟨fun b hb => ?_⟩
    by_contra h
    have hb' : b ∈ maximalIdeal B := (mem_maximalIdeal b).2 h
    have : ψ b ∈ maximalIdeal R := hm ▸ Ideal.mem_map_of_mem ψ hb'
    exact (mem_maximalIdeal _).1 this hb
  algebraize [ψ, ι, ψ.comp ι]
  have h1 : Algebra.FormallyUnramified A (ResidueField R) := by
    rw [← RingHom.formallyUnramified_algebraMap]
    exact hu
  have h2 : Algebra.FormallyUnramified B (ResidueField R) := .of_restrictScalars A _ _
  have h3 : Algebra.FormallyUnramified (ResidueField B) (ResidueField R) := .of_restrictScalars B _ _
  have h4 : Algebra.EssFiniteType B (ResidueField R) := .comp _ R _
  have h5 : Algebra.EssFiniteType (ResidueField B) (ResidueField R) := .of_comp B _ _
  have h6 : Algebra.IsSeparable (ResidueField B) (ResidueField R) :=
    Algebra.FormallyUnramified.isSeparable _ _
  have h7 : Algebra.FormallyUnramified B R := Algebra.FormallyUnramified.of_map_maximalIdeal hm
  exact RingHom.formallyUnramified_algebraMap.2 h7
end GlobalTheory
