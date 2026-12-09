-- Prove2me | solution 1 for Formalism.L2.Ker.xiZ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:38:13.865335+00:00
-- url     : https://prove2.me/submissions/de9263b4-72ad-4648-8db6-a5b904749170

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_5b.hex_1a.Thm_Formalism_L2_Ker_xiZ_unit
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
variable {k K : Type} [CommRing k] [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution (ξ : kˣ →* Kˣ) (a b : k) : xiZ ξ (a * b) = xiZ ξ a * xiZ ξ b := by
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      rw [← Units.val_mul, xiZ_unit, xiZ_unit, xiZ_unit, map_mul, Units.val_mul]
    · have h : ¬ IsUnit (a * b) := fun h => hb (isUnit_of_mul_isUnit_right h)
      unfold xiZ
      rw [dif_neg h, dif_neg hb, mul_zero]
  · have h : ¬ IsUnit (a * b) := fun h => ha (isUnit_of_mul_isUnit_left h)
    unfold xiZ
    rw [dif_neg h, dif_neg ha, zero_mul]
end Formalism.L2.Ker
