-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.IsW.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:16.8701+00:00
-- url     : https://prove2.me/submissions/ff74d0ff-3d2e-403b-b60f-acf2040b5c6e

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {K : Type} [Field K] [NumberField K]
variable {t : (Af K)ˣ} {θ κ₁ κ₂ : K}
namespace GlobalTheory.RoadE.ConjLat
namespace IsW
theorem _root_.solution {D D' : ℕ} {W : Matrix (Fin 2) (Fin 2) ℤ} (h : IsW t θ κ₁ κ₂ D W) (hd : D' ∣ D) : IsW t θ κ₁ κ₂ D' W := by
  obtain ⟨m, rfl⟩ := hd
  obtain ⟨⟨w, hw, e⟩, ⟨w', hw', e'⟩⟩ := h
  exact ⟨⟨m * w, mul_mem (natCast_mem _ m) hw, by rw [e]; push_cast; ring⟩,
    ⟨m * w', mul_mem (natCast_mem _ m) hw', by rw [e']; push_cast; ring⟩⟩
end IsW
end GlobalTheory.RoadE.ConjLat
