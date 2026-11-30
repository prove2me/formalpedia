-- Prove2me | solution 1 for GlobalTheory.HalfAdjLattice.form_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:32:26.855568+00:00
-- url     : https://prove2.me/submissions/ed3bd268-f2df-40a7-9489-cd4dfaf83df3

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}
namespace GlobalTheory.HalfAdjLattice
theorem _root_.solution (S : HSp D) (w v : Fin S.rank → D.host.E) :
    (fun a => star (star ((w ᵥ* S.gram⁻¹) a))) ⬝ᵥ (S.gram *ᵥ v) = w ⬝ᵥ v := by
  have h1 : S.gram⁻¹ * S.gram = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (gram_det_ne S))
  have h2 : (fun a => star (star ((w ᵥ* S.gram⁻¹) a))) = w ᵥ* S.gram⁻¹ := by
    funext a; rw [star_star]
  rw [h2, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
end GlobalTheory.HalfAdjLattice
