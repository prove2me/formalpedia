-- Prove2me | solution 1 for UpperTheory.Reformulated.B.SpecialLinearTensor.sl_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:40.760779+00:00
-- url     : https://prove2.me/submissions/cbb535c8-9320-4af5-8db3-6a361dfcaa21

import Mathlib
import Definitions.hex_9a.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearMap
import Definitions.hex_75.hex_6a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialLinearTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.SpecialLinearTensor
theorem _root_.solution :
    ∀ {I : Type} [inst : Fintype I] [dI : DecidableEq I] {W : I → Type} [inst_1 : (i : I) → AddCommGroup (W i)]
      [inst_2 : (i : I) → _root_.Module ℂ (W i)] (v : I) (f : (i : I) → Module.Dual ℂ (W i)) (m : (i : I) → W i),
      (UpperTheory.Reformulated.B.SpecialLinearTensor.sl v f : (PiTensorProduct ℂ fun (i : I) ↦ W i) → W v)
          ((PiTensorProduct.tprod ℂ : ((i : I) → W i) → PiTensorProduct ℂ fun (i : I) ↦ W i) m) =
        (∏ i ∈ Finset.univ.erase v, (f i : W i → ℂ) (m i)) • m v := by
  intro I _ _ W _ _ v f m
  exact PiTensorProduct.lift.tprod (φ := UpperTheory.Reformulated.B.SpecialLinearMap.slM v f) m
end UpperTheory.Reformulated.B.SpecialLinearTensor
