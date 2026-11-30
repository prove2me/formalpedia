-- Prove2me | solution 1 for GlobalTheory.DualPairCheck.split_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:27.512153+00:00
-- url     : https://prove2.me/submissions/99696cf7-776e-4892-a2cb-489bc709c664

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualPairCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DualPairCheck
theorem _root_.solution (e : Formalism.L2.Theta.AE D) (he : IsSplitIdem D e) : cA D e ≠ e := by
  obtain ⟨h1, h2, v, ε, ⟨α, hε, hv, -⟩, h3⟩ := he
  intro h
  rw [h, h1] at h2
  rw [h2, map_zero, add_zero] at h3
  have hinj : Function.Injective (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D)) :=
    Algebra.TensorProduct.includeLeft_injective (S := D.host.F) (algebraMap D.host.F D.host.E).injective
  have : ε = 0 := hinj (by rw [← h3, map_zero])
  have hα : α = 0 := by
    rw [hε] at this
    exact congrArg Prod.snd this
  rw [hα, map_zero] at hv
  exact zero_ne_one hv
end GlobalTheory.DualPairCheck
