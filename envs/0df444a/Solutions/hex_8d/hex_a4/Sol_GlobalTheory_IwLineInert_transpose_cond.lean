-- Prove2me | solution 1 for GlobalTheory.IwLineInert.transpose_cond
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:29:25.338099+00:00
-- url     : https://prove2.me/submissions/20a7ddd4-c378-42f9-9b57-f5f5bb9cc52f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Definitions.hex_26.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlaceStatement
import Definitions.hex_b7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEmbeddingRangeCharacterizationStatement
import Definitions.hex_8a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerPreservesAdelicLatticeStatement
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerIsotropicDecompositionStatement
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlace
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
noncomputable section
open GlobalTheory GlobalTheory.IwLineInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {A : Type} [CommRing A] {n : ℕ} (s : A → A) (c : A) (hc : IsUnit c)
    (N G : Matrix (Fin n) (Fin n) A) :
    (G.map s)ᵀ * (c • Nᵀ) * G = c • Nᵀ ↔ Gᵀ * N * G.map s = N := by
  have key : ((G.map s)ᵀ * (c • Nᵀ) * G)ᵀ = c • (Gᵀ * N * G.map s) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  constructor
  · intro h
    have h2 := congrArg Matrix.transpose h
    rw [key, Matrix.transpose_smul, Matrix.transpose_transpose] at h2
    exact hc.smul_left_cancel.1 h2
  · intro h
    apply Matrix.transpose_injective
    rw [key, h, Matrix.transpose_smul, Matrix.transpose_transpose]
