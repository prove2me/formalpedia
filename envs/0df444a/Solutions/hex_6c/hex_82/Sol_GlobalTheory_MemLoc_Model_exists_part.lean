-- Prove2me | solution 1 for GlobalTheory.MemLoc.Model.exists_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:28.077489+00:00
-- url     : https://prove2.me/submissions/59f0ada3-bbf8-411f-aee0-5ffb1ce8a62c

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_MemLoc_Model_exists_zeta
import Theorems.hex_43.hex_36.Thm_GlobalTheory_MemLoc_Model_exists_tilt
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_MemLoc_Model_isEps_of_root
import Theorems.hex_74.hex_79.Thm_GlobalTheory_MemLoc_Model_exists_isLogA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.Model
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.Model
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∃ (ζ : ℕ → Om l) (ε : Per.Fl l) (t : Per.Acris l),
    ζ 0 = 1 ∧ (∀ m, ζ (m + 1) ^ l = ζ m) ∧ ζ 1 ≠ 1 ∧
    (∀ m, (rootT ε m : ℂ_[l]) = algebraMap (Om l) ℂ_[l] (ζ m)) ∧ IsLogA ε t := by
  obtain ⟨ζ, h0, hs, h1⟩ := exists_zeta l
  obtain ⟨ε, h⟩ := exists_tilt ζ h0 hs
  obtain ⟨t, ht⟩ := exists_isLogA (isEps_of_root h0 h1 h).1
  exact ⟨ζ, ε, t, h0, hs, h1, h, ht⟩
end GlobalTheory.MemLoc.Model
