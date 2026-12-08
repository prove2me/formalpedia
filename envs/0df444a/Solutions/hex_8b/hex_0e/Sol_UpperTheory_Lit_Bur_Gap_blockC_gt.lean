-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Gap.blockC_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:15:32.112862+00:00
-- url     : https://prove2.me/submissions/d2793a29-8c5c-4e12-ae96-2234dc28bf45

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_18.hex_da.Thm_UpperTheory_Lit_Bur_Gap_cloud_gt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_d5.hex_54.Thm_GlobalTheory_FunObj_cloud_gt
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_Grid_isLeast_gap
import Theorems.hex_69.hex_83.Thm_GlobalTheory_SepRows_All_gap
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block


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
variable {D}
namespace UpperTheory.Lit.Bur.Gap
theorem _root_.solution {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ D.R.m) {x : ℚ} (h : x ∈ (num D C τ).blockC a) :
    -((num D C τ).b 1 : ℚ) < x := by
  have hb := abs_le.1 (abs_sub_le_of_mem_block (c := ((num D C τ).cen a : ℚ)) (t := sLen D) h)
  have hn := abs_le.1 ((num_nearMid D C τ) a (Finset.mem_Icc.2 ⟨h1, h2⟩))
  rw [(num D C τ).mid_eq h1] at hn
  have hg : 2 * bigN D ^ 3 + 2 * sLen D + 2 < gap D C := (isLeast_gap D C).1.2.1
  have hg' : 2 * (sLen D : ℚ) + 2 ≤ (gap D C : ℚ) := by
    have : 2 * sLen D + 2 ≤ gap D C := by omega
    exact_mod_cast this
  have hs0 : (0 : ℚ) ≤ sLen D := by positivity
  have hga : ((num D C τ).ga : ℚ) = gap D C := rfl
  have ha : (num D C τ).a a = ((num D C τ).v 2 : ℚ) + 1 / 2 + (((num D C τ).m : ℚ) + 1 - a) * gap D C := by
    rw [GlobalTheory.SignedHC.GridData.a, hga]
  have hma : (a : ℚ) ≤ ((num D C τ).m : ℚ) := by exact_mod_cast h2
  have hmul : (gap D C : ℚ) ≤ (((num D C τ).m : ℚ) + 1 - a) * gap D C := by
    have : (0 : ℚ) ≤ gap D C := by positivity
    nlinarith
  have hv : -((num D C τ).b 1 : ℚ) < (num D C τ).v 2 := by
    have hk : D.R.m + 3 ≤ D.R.k := D.R.m_add_three_le_k
    exact cloud_gt D C τ (GlobalTheory.SignedHC.GridData.mem_cloud.2 ⟨2, le_rfl, by show 2 ≤ D.R.k; omega, rfl⟩)
  rw [ha, hga] at hn
  linarith [hb.1, hn.1]
end UpperTheory.Lit.Bur.Gap
