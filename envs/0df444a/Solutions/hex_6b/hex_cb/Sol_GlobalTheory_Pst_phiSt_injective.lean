-- Prove2me | solution 1 for GlobalTheory.Pst.phiSt_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:52.106802+00:00
-- url     : https://prove2.me/submissions/b0bfccc3-ff4b-49ef-812d-51cafacaebec

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Theorems.hex_d9.hex_93.Thm_GlobalTheory_Pst_phiB_injective
import Theorems.hex_82.hex_81.Thm_GlobalTheory_Pst_stHom_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.Pst
theorem _root_.solution : Function.Injective (phiSt P) := by
  intro p q hpq
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have e : ∀ r : Bst P, (phiSt P r).comp (C (algebraMap ℚ_[l] P.R.B (l : ℚ_[l])⁻¹) * X) =
      r.map (P.φB : P.R.B →+* P.R.B) := by
    intro r
    rw [phiSt, stHom_apply, comp_assoc, mul_comp, natCast_comp, X_comp, ← mul_assoc, ← map_natCast C,
      ← map_mul, ← map_natCast (algebraMap ℚ_[l] P.R.B), ← map_mul, mul_inv_cancel₀ hl, map_one,
      map_one, one_mul, comp_X]
  exact map_injective (P.φB : P.R.B →+* P.R.B) (phiB_injective P) (by rw [← e, ← e, hpq])
end GlobalTheory.Pst
