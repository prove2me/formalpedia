-- Prove2me | solution 1 for GlobalTheory.TowU.FourWeyl.compS_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:00:09.647772+00:00
-- url     : https://prove2.me/submissions/4dd31e3f-b422-427f-a6ee-0e6e9374301b

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
import Theorems.hex_0a.hex_4c.Thm_GlobalTheory_TowU_FourWeyl_diag_mul_self
import Theorems.hex_c2.hex_ad.Thm_GlobalTheory_TowU_FourWeyl_compS_eq
import Theorems.hex_4d.hex_61.Thm_GlobalTheory_AdelicSvNLevi_comp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable [DecidableEq κ]
namespace GlobalTheory.TowU.FourWeyl
theorem _root_.solution (ε : κ → ℤˣ) {φ : (κ → AF F) → ℂ} (hφ : φ ∈ schA F κ) : compS F ε φ ∈ schA F κ := by
  rw [compS_eq]
  exact comp_mem _ _ (diag_mul_self ε) (diag_mul_self ε) φ hφ
end GlobalTheory.TowU.FourWeyl
