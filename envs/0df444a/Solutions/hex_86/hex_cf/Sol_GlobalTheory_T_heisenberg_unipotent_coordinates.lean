-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_unipotent_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:43.273038+00:00
-- url     : https://prove2.me/submissions/b26fb625-2ee9-49c0-9d7c-687f8c5d6ae3

import Mathlib
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinates
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_75.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinatesStatement
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_be.hex_e5.Thm_GlobalTheory_UnipCoord_exists_coord_unip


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → Y.IsHerm σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ →
  ∃ (Φ : unip σ Y H ≃ₜ (Fin n₁ → AE F E) × AF F) (β : (Fin n₁ → AE F E) → (Fin n₁ → AE F E) → AF F), Continuous (Function.uncurry β) ∧
    (∀ u v, Φ (u * v) = ((Φ u).1 + (Φ v).1, (Φ u).2 + (Φ v).2 + β (Φ u).1 (Φ v).1)) ∧
    ∀ (t : (AE F E)ˣ) (m : UA σ Y.J), IsLevi (W₁ := Y₁) H (Units.map (cA σ : AE F E →* AE F E) t) 1 m →
      ∀ u : unip σ Y H, ∃ h : m * u.1 * m⁻¹ ∈ unip σ Y H,
        Φ ⟨m * u.1 * m⁻¹, h⟩ = (cA σ (t : AE F E) • (Φ u).1, Algebra.norm (AF F) (t : AE F E) * (Φ u).2) := by
  first | exact @GlobalTheory.UnipCoord.exists_coord_unip | exact GlobalTheory.UnipCoord.exists_coord_unip | (intros; apply GlobalTheory.UnipCoord.exists_coord_unip <;> assumption)
end _root_.GlobalTheory.T
