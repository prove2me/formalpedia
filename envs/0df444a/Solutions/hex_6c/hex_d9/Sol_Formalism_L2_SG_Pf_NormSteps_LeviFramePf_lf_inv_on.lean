-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_inv_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:44:31.442729+00:00
-- url     : https://prove2.me/submissions/4e0dff77-e3f3-487e-8da7-1b5baad6e7b5

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_13.hex_51.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_one_mem
import Theorems.hex_6d.hex_0b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_det_adj_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (I : AutInst) (g : ℕ) {η : I.E ⊗[I.F] Af I.F} (hηO : η ∈ IntAf I.F I.E)
    (hU : ∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E, η * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = η)
    {κ : Type} [Fintype κ] [DecidableEq κ] (t : Matrix κ κ (I.E ⊗[I.F] Af I.F))
    (ht : ∀ i j, t i j ∈ IntAf I.F I.E) :
    ∃ M : Matrix κ κ (I.E ⊗[I.F] Af I.F), (∀ i j, M i j ∈ IntAf I.F I.E) ∧
      η • ((1 + (g : I.E ⊗[I.F] Af I.F) • t) * M) = η • 1 ∧
      η • (M * (1 + (g : I.E ⊗[I.F] Af I.F) • t)) = η • 1 ∧
      ∀ i j, ZMod' I g (η * M i j - η * (1 : Matrix κ κ (I.E ⊗[I.F] Af I.F)) i j) := by
  obtain ⟨⟨s, hsO, hs⟩, hadj⟩ := lf_det_adj_cong (IntAf I.F I.E) g t ht
  obtain ⟨s', hs'O, hs'⟩ := hU s hsO
  refine ⟨s' • (1 + (g : I.E ⊗[I.F] Af I.F) • t).adjugate, fun i j => ?_, ?_, ?_, fun i j => ?_⟩
  · obtain ⟨r, hrO, hr⟩ := hadj i j
    rw [Matrix.smul_apply, smul_eq_mul, hr]
    exact mul_mem hs'O (add_mem (lf_one_mem I i j) (mul_mem (natCast_mem _ g) hrO))
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, hs, smul_smul, smul_smul]
    congr 1
    linear_combination hs'
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, hs, smul_smul, smul_smul]
    congr 1
    linear_combination hs'
  · obtain ⟨r, hrO, hr⟩ := hadj i j
    refine ⟨η * r - η * s * s' * (1 : Matrix κ κ (I.E ⊗[I.F] Af I.F)) i j -
      (g : I.E ⊗[I.F] Af I.F) * η * s * s' * r, ?_, ?_⟩
    · exact sub_mem (sub_mem (mul_mem hηO hrO) (mul_mem (mul_mem (mul_mem hηO hsO) hs'O) (lf_one_mem I i j)))
        (mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem _ g) hηO) hsO) hs'O) hrO)
    · rw [Matrix.smul_apply, smul_eq_mul, hr]
      linear_combination ((1 : Matrix κ κ (I.E ⊗[I.F] Af I.F)) i j + (g : I.E ⊗[I.F] Af I.F) * r) * hs'
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
