-- Prove2me | solution 1 for GlobalTheory.HatNF.GenPlus.kappa_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:00:43.491771+00:00
-- url     : https://prove2.me/submissions/68204289-565d-4dc6-a927-75cc1728f33d

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fd.hex_cd.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_comm_Tprod
import Theorems.hex_bb.hex_01.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_comm_ofFn
import Theorems.hex_db.hex_ba.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_GG
import Theorems.hex_2e.hex_25.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_GGi
import Theorems.hex_fe.hex_02.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_c
import Theorems.hex_d8.hex_4b.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_cb
import Theorems.hex_b2.hex_48.Thm_Formalism_FourierDecayAlt_R_LevelData_inv_mem_ci
import Theorems.hex_73.hex_7f.Thm_P2M_Formalism_FourierDecayAlt_R_LevelData_inv_mem__b_d9e4f796149b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.GenPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : M.Par} {d : Q.NFData P A}
namespace GlobalTheory.HatNF.GenPlus
theorem _root_.solution (h : HatHyp d) (f : M.Ty P → ℂ) (y : ℂ) :
    Commute (d.κ f) (d.L.Ahat y) ∧ Commute (d.κ f) (d.L.R0 y) := by
  obtain ⟨-, -, hR, -, -, -, hs⟩ := h
  have hf : ∀ g ∈ d.L.fns, Commute (d.κ f) g := fun g hg => hR.2.1 f g (Or.inl hg)
  have hn : Commute (d.κ f) d.L.nab := hR.2.1 f _ (Or.inr (by simp))
  have hp : ∀ l, Commute (d.κ f) (d.L.p l) := fun l => hs f _ (by simp [TL.siteOps])
  have hT := d.L.inv_comm_Tprod hp (fun l => hf _ (d.L.inv_mem_c l)) (fun l => hf _ (d.L.inv_mem_ci l)) y
  have hDr : Commute (d.κ f) d.L.Dr := LevelData.inv_comm_ofFn fun l => hf _ (d.L.inv_mem_c l)
  have hDrb : Commute (d.κ f) d.L.Drb := LevelData.inv_comm_ofFn fun l => hf _ (d.L.inv_mem_cb l)
  have hl0 : Commute (d.κ f) (d.L.l0 y) :=
    hn.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hf _ d.L.inv_mem_ζb).mul_right (hf _ d.L.inv_mem_GGi)))
  exact ⟨hDr.mul_right (hT 0 0),
    (hDrb.mul_right (hf _ d.L.inv_mem_GG)).mul_right ((hl0.mul_right (hT 0 0)).add_right (hT 1 0))⟩
end GlobalTheory.HatNF.GenPlus
