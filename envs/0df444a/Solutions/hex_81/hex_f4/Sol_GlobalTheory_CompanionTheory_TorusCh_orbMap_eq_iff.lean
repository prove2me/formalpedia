-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.orbMap_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:24:44.117303+00:00
-- url     : https://prove2.me/submissions/0db2e67c-a2c3-474c-b38e-3776a6630eaa

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_ad.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReduction
import Theorems.hex_31.hex_63.Thm_GlobalTheory_CompanionTheory_TorusCh_double_coset_eq_iff
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.TorusCh
theorem _root_.solution (d : GL (Fin n) E) (g g' : GA E n) :
    orbMap d g = orbMap d g' ↔ g⁻¹ * g' ∈ adCent d := by
  have hm : g⁻¹ * g' ∈ adCent d ↔
      (g⁻¹ * g')⁻¹ * ratGL E n d * thetaA E n (g⁻¹ * g') = ratGL E n d := Iff.rfl
  rw [hm, map_mul, map_inv]
  exact double_coset_eq_iff _ _ _ _ _
end GlobalTheory.CompanionTheory.TorusCh
