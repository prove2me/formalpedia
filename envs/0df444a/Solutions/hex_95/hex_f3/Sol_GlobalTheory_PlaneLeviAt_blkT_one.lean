-- Prove2me | solution 1 for GlobalTheory.PlaneLeviAt.blkT_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:11:03.610833+00:00
-- url     : https://prove2.me/submissions/6eb045b6-3acc-46f5-ae47-0c27276b7884

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution {d₁ : ℕ} (σ : E →ₐ[F] E) : blkT σ (1 : (AE F E)ˣ) (1 : Matrix (Fin d₁) (Fin d₁) (AE F E)) = 1 := by
  have hdg : dg σ (1 : (AE F E)ˣ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dg]
  rw [blkT, hdg, Matrix.fromBlocks_one]
