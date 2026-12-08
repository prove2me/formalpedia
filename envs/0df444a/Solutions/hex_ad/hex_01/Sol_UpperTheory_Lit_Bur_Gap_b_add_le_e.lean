-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Gap.b_add_le_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:04:13.297253+00:00
-- url     : https://prove2.me/submissions/f404dd1d-6cb2-491e-a1f0-258eabce5921

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_97.hex_1b.Thm_UpperTheory_Lit_Bur_Gap_b_spec
import Theorems.hex_77.hex_a4.Thm_UpperTheory_Lit_Bur_Gap_e_spec
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Gap
open GlobalTheory.SignedHC GlobalTheory.PairLift
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
namespace UpperTheory.Lit.Bur.Gap
theorem _root_.solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) :
    ((num D C τ).b l : ℚ) + ((D.R.t : ℚ) + 3) / 2 ≤ (num D C τ).e l := by
  obtain ⟨a, rfl⟩ : ∃ a, l = a + 1 := ⟨l - 1, by omega⟩
  have h := (D.hc τ).gap_be ⟨a, by omega⟩
  rw [e_spec D C τ (by omega), b_spec D C τ (by omega)] at h
  linarith
end UpperTheory.Lit.Bur.Gap
