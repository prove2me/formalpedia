-- Prove2me | solution 1 for GlobalTheory.T.exists_witt_frame_first_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:31.063294+00:00
-- url     : https://prove2.me/submissions/86e36e28-b3c3-49be-aec4-1fe6c286615d

import Mathlib
import Definitions.hex_25.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumn
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittFrameFirstColumnStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_18.hex_62.Thm_GlobalTheory_PlaneWitt_exists_isWittFrame_col0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (n n₁ : ℕ) (V : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (V₁ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n₁)
    (r s i₀ i₁ : ℕ) (H : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Plane E n n₁), B.IsGood σ → V.IsHerm σ B r s → H.IsAdapted σ B V V₁ i₀ i₁ →
    ∃ (m : ℕ) (X Y : Matrix (Fin n) (Fin (m + 1)) E), IsWittFrame σ V.Jᵀ X Y ∧
      col0 X = Matrix.of (fun i (_ : Fin 1) => H.x i) := by
  first | exact @GlobalTheory.PlaneWitt.exists_isWittFrame_col0 | exact GlobalTheory.PlaneWitt.exists_isWittFrame_col0 | (intros; apply GlobalTheory.PlaneWitt.exists_isWittFrame_col0 <;> assumption)
end _root_.GlobalTheory.T
