-- Prove2me | solution 1 for GlobalTheory.LeviHC.RightTr.gelfA_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:24:35.376511+00:00
-- url     : https://prove2.me/submissions/a5b6344d-dfab-4cac-87dc-8e7670325667

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GelfandTransposeEqOfInvariantWords
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslates
import Theorems.hex_9e.hex_1f.Thm_GlobalTheory_LeviHC_RightTr_prod_ofFn_mul_comm
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.RightTr
variable {A : Type} [Ring A]
namespace GlobalTheory.LeviHC.RightTr
theorem _root_.solution [Algebra ℂ A] {n : ℕ} (X Y : Fin n → Fin n → A) (R : A)
    (h : ∀ a b, X a b * R = R * Y a b) (k : ℕ) :
    GlobalTheory.SmoothForms.gelfA X k * R = R * GlobalTheory.SmoothForms.gelfA Y k := by
  rw [GlobalTheory.SmoothForms.gelfA, GlobalTheory.SmoothForms.gelfA, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ => prod_ofFn_mul_comm R _ _ _ fun i => h _ _
end GlobalTheory.LeviHC.RightTr
