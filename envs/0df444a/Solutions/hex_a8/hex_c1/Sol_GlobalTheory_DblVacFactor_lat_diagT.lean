-- Prove2me | solution 1 for GlobalTheory.DblVacFactor.lat_diagT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:34.118066+00:00
-- url     : https://prove2.me/submissions/d5a6b4fe-97a4-483a-8da7-69f81bba8197

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFactorisationDoubledUnitaryGroup
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumLatticeStabilizerBigCellFactorizati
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
open GlobalTheory GlobalTheory.DblVacFactor
open Matrix GlobalTheory.DblVac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d : ℕ} {W : Spc F E d} {v : Pl F}
namespace GlobalTheory.DblVacFactor
theorem _root_.solution {z : Fin d ⊕ Fin d → AE F E} (hz : z ∈ latD W v) :
    (fromCols (1 : Matrix (Fin d) (Fin d) (AE F E)) 1) *ᵥ z ∈ GlobalTheory.InertSph.latAt W v := by
  rw [fromCols_mulVec, one_mulVec, one_mulVec]
  exact add_mem hz.1 hz.2
end GlobalTheory.DblVacFactor
