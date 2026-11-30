-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.inhabitant_but_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:12:16.94949+00:00
-- url     : https://prove2.me/submissions/4c9c922c-4223-4d4d-97ab-e173f735476c

import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_8b.hex_9a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_MkLeOfDenseRange
import Definitions.hex_bb.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Inert57
import Definitions.hex_9e.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_RelativeIndexIdentityLatticeDiscSeven
import Theorems.hex_b2.hex_da.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_relative_index_identity_lattice_disc_seven
import Theorems.hex_df.hex_82.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_isometry_identity_hermitian_disc_seven
import Theorems.hex_e4.hex_17.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_is_hermitian_lattice_disc_seven
import Theorems.hex_91.hex_b6.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_cmOK_7
import Theorems.hex_f8.hex_dc.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_exists_iota
import Theorems.hex_43.hex_ce.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_inert_5_7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution :
    CmOK 1 1 2 7 ∧ ¬ 5 ∣ 7 ∧ (¬ ∃ a : ZMod 5, a ^ 2 = -((7 : ℕ) : ZMod 5)) ∧
    (haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩; Nonempty (ℂ ≃+* ℂ_[5])) ∧
    IsLatH L7 1 7 h7 (stdLat L7 (Fin 1)) (LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) ∧
    IsIsom (matH (blk4 h7)) (stdH L7 (Fin 4 × Fin 1))
      ((LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) : (Fin 4 × Fin 1 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 1 → ℂ)) ∧
    ¬ 5 ∣ relIdx (stdLat L7 (Fin 4 × Fin 1))
      (imgLat ((LinearEquiv.refl ℂ (Fin 4 × Fin 1 → ℂ)) : (Fin 4 × Fin 1 → ℂ) →ₗ[ℂ] (Fin 4 × Fin 1 → ℂ))
        (pow4 (stdLat L7 (Fin 1)))) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨cmOK_7, by norm_num, inert_5_7, exists_iota 5, is_hermitian_lattice_disc_seven, isometry_identity_hermitian_disc_seven, ?_⟩
  rw [relative_index_identity_lattice_disc_seven]; norm_num
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
