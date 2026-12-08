-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Gap.fit_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T02:45:38.96122+00:00
-- url     : https://prove2.me/submissions/0bd118b8-8d00-4231-af60-692923466266

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_23.hex_87.Thm_UpperTheory_Lit_Bur_Gap_gapOver_shift
import Theorems.hex_08.hex_19.Thm_UpperTheory_Lit_Bur_Gap_gapOver_parD
import Theorems.hex_45.hex_36.Thm_UpperTheory_Lit_Bur_Gap_gapAtLeast_of_gapOver
import Theorems.hex_1e.hex_3f.Thm_UpperTheory_Lit_Bur_Gap_lowsOver_of_sizeRows
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_92.hex_fd.Thm_GlobalTheory_FunObj_node_isV
import Theorems.hex_36.hex_e7.Thm_GlobalTheory_SepRows_isHCParam_dual_parV
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
namespace UpperTheory.Lit.Bur.Gap
theorem _root_.solution {D : D7} (large₂ : SizeData₂ D) (hs : SizeRows large₂) {T : Type} {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) {sc : Consts}
    (hsc : sc.cGap = 1) (G : GridData L sc) (MB : DSModel (G.V (.grid D.R.m 0)) (GlobalTheory.SepRows.parRow D sc.cGap D.R.m))
    (τ : D.what₂.Tau) :
    Formalism.QuantumDeterminants.IsHCParam (MB.lam τ) ∧ ∃ h : ℝ, 120 * ((G.V (.grid D.R.m 0)).rank : ℝ) ^ 3 ≤ h ∧
      Formalism.QuantumDeterminants.GapAtLeast (MB.ε τ) (MB.lam τ) h := by
  have hX : (Node.grid D.R.m 0).InRange D.R.m := ⟨le_rfl, Nat.zero_le _⟩
  have hr : (G.V (.grid D.R.m 0)).rank = rankV D D.R.m 0 := (node_isV G hL hX).rank
  have hE : IsEnum (dualPar (parV D sc.cGap D.R.m 0 τ)) (MB.lam τ) (MB.ε τ) := MB.enum τ
  have hG : GlobalTheory.PairLift.GapOver (parV D sc.cGap D.R.m 0 τ) (120 * (rankV D D.R.m 0 : ℚ) ^ 3) := by
    unfold parV
    exact gapOver_shift _ (gapOver_parD sc.cGap (lowsOver_of_sizeRows large₂ hs) τ 0 le_rfl)
  have hE1 : IsEnum (dualPar (parV D 1 D.R.m 0 τ)) (MB.lam τ) (MB.ε τ) := by
    rw [← hsc]
    exact hE
  refine ⟨GlobalTheory.SepRows.isHCParam_dual_parV D D.R.m 0 τ _ _ hr hE1, _, ?_, gapAtLeast_of_gapOver hE hG⟩
  rw [hr]
  push_cast
  exact le_rfl
end UpperTheory.Lit.Bur.Gap
