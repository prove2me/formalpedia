-- Prove2me | solution 1 for GlobalTheory.DblGenV.KD_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T21:06:09.693353+00:00
-- url     : https://prove2.me/submissions/21f0e8b5-711f-4851-b734-4bd667af5290

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_2a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerBigCellFactorizatiStatement
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentCornerIsUnitInertPlaceStatement
import Definitions.hex_90.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBoxTensorLeftFixedLinearApply
import Theorems.hex_9c.hex_f2.Thm_GlobalTheory_DblVacFactor_KD_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblGenV
open Matrix GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F} {g : UD σ W} (hg : g ∈ KD σ W v) :
    g⁻¹ ∈ KD σ W v := by
  first
    | exact GlobalTheory.DblVacFactor.KD_inv
    | (apply GlobalTheory.DblVacFactor.KD_inv <;> assumption)
    | (refine GlobalTheory.DblVacFactor.KD_inv ?_ <;> assumption)
    | simpa using GlobalTheory.DblVacFactor.KD_inv
