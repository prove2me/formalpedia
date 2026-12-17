-- Prove2me | solution 1 for GlobalTheory.HermConstLift.conj_mem_UAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:38:17.44066+00:00
-- url     : https://prove2.me/submissions/d8056a89-71b9-4d69-90f6-b116b02aac9f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationDetOneStatement
import Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
import Definitions.hex_8d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SingleDotMulVecSingle
import Definitions.hex_a2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterSplitPlaces
import Definitions.hex_95.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicInvariantSplitPlacesConst
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.HermConstLift
namespace GlobalTheory.HermConstLift
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {V : Spc F E n} {R : Type} [Zero R] {ev : AF F → R} {k : UA σ V.J} (hk : k ∈ UAt σ V ev) (g : UA σ V.J) :
    g⁻¹ * k * g ∈ UAt σ V ev := by
  intro u hu
  have h : u • (mat k - 1) = 0 := hk u hu
  have h1 : mat g⁻¹ * mat g = 1 := by
    rw [← show mat (g⁻¹ * g) = mat g⁻¹ * mat g from rfl, inv_mul_cancel]; rfl
  have e : mat (g⁻¹ * k * g) - 1 = mat g⁻¹ * (mat k - 1) * mat g := by
    rw [show mat (g⁻¹ * k * g) = mat g⁻¹ * mat k * mat g from rfl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  show u • (mat (g⁻¹ * k * g) - 1) = 0
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, h, Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.HermConstLift
