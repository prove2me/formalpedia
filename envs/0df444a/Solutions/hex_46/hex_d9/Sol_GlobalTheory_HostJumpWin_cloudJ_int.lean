-- Prove2me | solution 1 for GlobalTheory.HostJumpWin.cloudJ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:31:30.974556+00:00
-- url     : https://prove2.me/submissions/b638a388-8e2e-4afa-b3e2-2784c3b53b16

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmJumpSetup
import Theorems.hex_17.hex_61.Thm_GlobalTheory_HostJumpWin_exists_int_eq_jumpBlockCentreOffset
import Theorems.hex_47.hex_e5.Thm_GlobalTheory_HostJumpWin_sz_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.HostJumpWin
open Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.HostJumpWin
theorem _root_.solution (j : ℕ) (ρ : D.what₂.Tau) : ∀ q ∈ cloudJ D j ρ, ∃ z : ℤ, q = z := by
  rintro q ⟨a, rfl⟩
  obtain ⟨z1, h1⟩ := sz_int (D := D) j ρ
  obtain ⟨z2, h2⟩ := (D.hc ρ).v_int a
  obtain ⟨z3, h3⟩ := exists_int_eq_jumpBlockCentreOffset (D := D)
  exact ⟨z1 + z2 + z3, by rw [h1, h2, h3]; push_cast; ring⟩
end GlobalTheory.HostJumpWin
