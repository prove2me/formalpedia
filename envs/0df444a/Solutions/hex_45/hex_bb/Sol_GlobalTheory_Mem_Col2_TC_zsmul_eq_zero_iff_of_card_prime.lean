-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.zsmul_eq_zero_iff_of_card_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:01.384978+00:00
-- url     : https://prove2.me/submissions/bf46a1e2-d708-4262-a711-90139b1eb9d1

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalChartLastStepClasses
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActsBySameIntegerStatement
import Definitions.hex_e0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalDualEqAddSpanStatement
import Definitions.hex_76.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCarryDualStatement
import Definitions.hex_61.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroLevelTypePrimeOrientationFramesFunctiona
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution {A : Type} [AddCommGroup A] {T : ℕ} (hT : T.Prime) (hA : Nat.card A = T)
    {a : A} (ha : a ≠ 0) (k : ℤ) : k • a = 0 ↔ (T : ℤ) ∣ k := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (hA ▸ hT.ne_zero)
  have h1 : addOrderOf a = T := by
    rcases (Nat.dvd_prime hT).1 (hA ▸ addOrderOf_dvd_natCard a) with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) ha
    · exact h
  rw [← h1, addOrderOf_dvd_iff_zsmul_eq_zero]
end GlobalTheory.Mem.Col2.TC
