-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Obs.Sm.coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:56:52.057194+00:00
-- url     : https://prove2.me/submissions/5d654fe7-b39e-41a1-8c36-c0f2b9a994b0

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_87.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriangularConditionAtLOfFirstOrderDeformation
import Definitions.hex_ef.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformD
import Definitions.hex_05.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtDeformU
import Definitions.hex_9f.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsSetLift
import Theorems.hex_55.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_add
import Theorems.hex_39.hex_ba.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_ex_inj
import Theorems.hex_da.hex_65.Thm_UpperTheory_V_UnitaryThreeInertia_Obs_Sm_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Obs
variable {O R N : Type} [CommRing O] [CommRing R] [IsLocalRing R] [Algebra O R] [AddCommGroup N] [Module O N]
  {D : Type} [Group D]
variable {ε : N →ₗ[O] R}
variable (h : Sm ε) (η : D →* ℤˣ) (Ψ : D →* Oˣ)
namespace UpperTheory.V.UnitaryThreeInertia.Obs
namespace Sm
theorem _root_.solution (hε : Function.Injective ε) (s : D → GG 3 R) (hs : ∀ g, (s g).right = η g)
    (hr : ∀ g, EntIn (maximalIdeal R) ((s g).mat - ((r0 η Ψ g).mat).map (algebraMap O R)))
    (K : D × D → Matrix (Fin 3) (Fin 3) N) (hK : ∀ g g', s g * s g' = h.ex (K (g, g')) * s (g * g')) (g g' k : D) :
    act η Ψ g (K (g', k)) - K (g * g', k) + K (g, g' * k) - K (g, g') = 0 := by
  have e1 : s g * s g' * s k = h.ex (K (g, g') + K (g * g', k)) * s (g * (g' * k)) := by
    rw [hK g g', mul_assoc, hK (g * g') k, ← mul_assoc, ← h.ex_add, mul_assoc g g' k]
  have e2 : s g * (s g' * s k) = h.ex (act η Ψ g (K (g', k)) + K (g, g' * k)) * s (g * (g' * k)) := by
    rw [hK g' k, ← mul_assoc, h.conj η Ψ g (s g) (hs g) (hr g), mul_assoc, hK g (g' * k), ← mul_assoc,
      ← h.ex_add]
  have e3 : h.ex (K (g, g') + K (g * g', k)) = h.ex (act η Ψ g (K (g', k)) + K (g, g' * k)) := by
    apply mul_right_cancel (b := s (g * (g' * k)))
    rw [← e1, ← e2, mul_assoc]
  have e4 := h.ex_inj hε e3
  rw [show act η Ψ g (K (g', k)) - K (g * g', k) + K (g, g' * k) - K (g, g') =
      act η Ψ g (K (g', k)) + K (g, g' * k) - (K (g, g') + K (g * g', k)) by abel, ← e4, sub_self]
end Sm
end UpperTheory.V.UnitaryThreeInertia.Obs
