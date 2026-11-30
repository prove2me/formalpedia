-- Prove2me | solution 1 for UpperTheory.V.Ws.Asm.zero_of_allIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:44.914132+00:00
-- url     : https://prove2.me/submissions/a61deb18-716f-49df-a4b7-7bd0ff801a05

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  {a : O →+* Λ} (X : Space Φ a) (J : Ideal X.B)
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution {K : Type} [CommRing K] [IsDomain K] (y : X.A →+* K) {p : Ideal X.A} (h : X.AllIn J p)
    (hp : RingHom.ker y ≤ p) : ∀ b ∈ J, y (algebraMap X.B X.A b) = 0 := fun b hb => by
  haveI := RingHom.ker_isPrime y
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal X.A)) (J := RingHom.ker y) bot_le
  exact hle (h q hq (hle.trans hp) (Ideal.mem_map_of_mem _ hb))
end UpperTheory.V.Ws.Asm
