-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:06:11.190488+00:00
-- url     : https://prove2.me/submissions/d13972dd-8e35-4b80-af97-ad5d1bc6886d

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_85.hex_a5.Thm_GlobalTheory_CompanionTheory_KFin_Flag_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (H : IsHerm c h) {x y : V} {L : Submodule 𝔬 V} (hE : IsEvenInt c 𝔬 h L)
    (hx : x ∈ L) (hy : y ∈ L) (z : V) :
    z ∈ L ↔ h y z ∈ 𝔬 ∧ h x z ∈ 𝔬 ∧ projV H x y z ∈ L := by
  constructor
  · intro hz
    have h1 := hE.1 y hy z hz
    have h2 := hE.1 x hx z hz
    refine ⟨h1, h2, ?_⟩
    rw [projV_apply]
    exact L.sub_mem (L.sub_mem hz (L.smul_of_tower_mem (⟨_, h1⟩ : 𝔬) hx))
      (L.smul_of_tower_mem (⟨_, h2⟩ : 𝔬) hy)
  · rintro ⟨h1, h2, h3⟩
    rw [decomp H x y z]
    exact L.add_mem (L.add_mem (L.smul_of_tower_mem (⟨_, h1⟩ : 𝔬) hx)
      (L.smul_of_tower_mem (⟨_, h2⟩ : 𝔬) hy)) h3
end GlobalTheory.CompanionTheory.KFin.Flag
