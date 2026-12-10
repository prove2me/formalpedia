-- Prove2me | solution 1 for GlobalTheory.T.exists_unitary_stabilizer_scaling_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:47:38.199934+00:00
-- url     : https://prove2.me/submissions/eb22e78e-68ee-4e6a-9bf7-d9325e588f54

import Mathlib
import Definitions.hex_1c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropic
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_50.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropicStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_e4.hex_53.Thm_GlobalTheory_UnipKill_exists_isUStab_hypRot
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (ξ η : Fin N → E) (d : ℕ) (ε : E) (c : 𝓞 E), 0 < d → ξ ∈ X.Λ → η ∈ X.Λ → herm X.Gm ξ ξ = 0 → herm X.Gm η η = 0 → herm X.Gm ξ η = d → cc ε = ε → ε ≠ 0 → IsIntegral ℤ ε → IsIntegral ℤ ε⁻¹ → ε - 1 = d * X.den * c → ∃ g : GL (Fin N) E, IsUStab X.Gm X.Λ g ∧ (g : Matrix (Fin N) (Fin N) E).mulVec ξ = ε • ξ := by
  first | exact @GlobalTheory.UnipKill.exists_isUStab_hypRot | exact GlobalTheory.UnipKill.exists_isUStab_hypRot | (intros; apply GlobalTheory.UnipKill.exists_isUStab_hypRot <;> assumption)
end _root_.GlobalTheory.T
