-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:25.770481+00:00
-- url     : https://prove2.me/submissions/6c6c5dfe-6bb7-42c9-8434-23f141a523e7

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_14.hex_1e.Thm_Formalism_L2_Fam_ThC_lA_eA
import Theorems.hex_2b.hex_b9.Thm_Formalism_L2_Fam_ThC_lA_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesDat A B ι)
variable {d}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {n : GA D B} (T : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) (h1 : HMul.hMul (mt B n) (eA d) = HMul.hMul (eA d) T)
    (h2 : UTri T) (h3 : ∀ x, Perp d x → ∃ a, (mt B n).mulVec (ratV x) = ratV x + (eA d).mulVec a) : Good d n ∧ tM d n = T := by
  have e : tM d n = T := by rw [tM, h1, ← Matrix.mul_assoc, lA_eA, Matrix.one_mul]
  refine ⟨⟨e ▸ h1, e ▸ h2, fun x hx => ?_⟩, e⟩
  obtain ⟨a, ha⟩ := h3 x hx
  rw [bV, ha, add_sub_cancel_left, lA_vec]
end Formalism.L2.Fam.ThC
