-- Prove2me | solution 1 for GlobalTheory.VacBridge.frame_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:50:21.593185+00:00
-- url     : https://prove2.me/submissions/eb1c9775-a760-4109-8411-f3165542ca59

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_d5.Thm_GlobalTheory_RealLift_KLineProof_frame_inv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem solution (M : Matrix α α ℂ) (A : Matrix α ι ℂ) (J : Matrix ι ι ℂ) (hJ : J * J = 1)
    (h : Aᵀ * M * A.map star = J) (hr : ∃ A' : Matrix ι α ℂ, A * A' = 1) :
    ∃ A' : Matrix ι α ℂ, A' * A = 1 ∧ A * A' = 1 := by
  obtain ⟨A', hA'⟩ := hr
  let L : Matrix ι α ℂ := (M * A.map star * J)ᵀ
  have h1 : Aᵀ * (M * A.map star * J) = 1 := by
    calc Aᵀ * (M * A.map star * J) = (Aᵀ * M * A.map star) * J := by simp only [Matrix.mul_assoc]
      _ = J * J := by rw [h]
      _ = 1 := hJ
  have hLA : L * A = 1 := by
    have h2 := congr_arg Matrix.transpose h1
    simpa [L, Matrix.transpose_mul] using h2
  have hLA' : L = A' := by
    calc L = L * (A * A') := by rw [hA', Matrix.mul_one]
      _ = (L * A) * A' := by rw [Matrix.mul_assoc]
      _ = A' := by rw [hLA, Matrix.one_mul]
  exact ⟨A', hLA' ▸ hLA, hA'⟩
