-- Prove2me | solution 1 for Formalism.L2.Ker.qe_strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:46.552158+00:00
-- url     : https://prove2.me/submissions/dd8c9f06-bdcb-49d7-a37d-7a8597b10328

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (K : Ideal (RInt F E))
    (hK : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → P'.asIdeal.map (toRInt F E) ⊔ K = ⊤) (I : Ideal (𝓞 E)) :
    I ≠ 0 → ∀ m : ℕ, (P.asIdeal ^ m * I).map (toRInt F E) ≤ K → ∃ n : ℕ, (P.asIdeal ^ n).map (toRInt F E) ≤ K := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ m h
    rw [Ideal.isUnit_iff] at hx
    exact ⟨m, by rwa [hx, Ideal.mul_top] at h⟩
  | h₃ a p ha hp ih =>
    intro _ m h
    by_cases hpP : p = P.asIdeal
    · apply ih ha (m + 1)
      have e : P.asIdeal ^ (m + 1) * a = P.asIdeal ^ m * (p * a) := by rw [hpP]; ring
      rw [e]; exact h
    · have h1 := hK ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ (fun h => hpP (congrArg HeightOneSpectrum.asIdeal h))
      apply ih ha m
      calc (P.asIdeal ^ m * a).map (toRInt F E) = (P.asIdeal ^ m * a).map (toRInt F E) * ⊤ := (Ideal.mul_top _).symm
        _ = (P.asIdeal ^ m * a).map (toRInt F E) * (p.map (toRInt F E) ⊔ K) := by rw [← h1]
        _ = (P.asIdeal ^ m * a).map (toRInt F E) * p.map (toRInt F E) ⊔ (P.asIdeal ^ m * a).map (toRInt F E) * K := Ideal.mul_sup _ _ _
        _ ≤ K := by
          refine sup_le ?_ Ideal.mul_le_right
          rw [← Ideal.map_mul]
          have e : P.asIdeal ^ m * a * p = P.asIdeal ^ m * (p * a) := by ring
          rw [e]; exact h
end Formalism.L2.Ker
