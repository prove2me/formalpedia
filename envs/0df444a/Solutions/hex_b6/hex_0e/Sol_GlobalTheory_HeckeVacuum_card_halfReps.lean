-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.card_halfReps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:32:34.069958+00:00
-- url     : https://prove2.me/submissions/0f27eb61-e7ed-4b36-ab95-f4c4a896a5bf

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_8e.hex_84.Thm_Formalism_L2_JoinChr_locU_val
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_2d.hex_4d.Thm_GlobalTheory_HeckeVacuum_card_parity_sign_length_of_eq
import Theorems.hex_e7.hex_ca.Thm_GlobalTheory_HeckeVacuum_card_reps
import Theorems.hex_07.hex_8e.Thm_GlobalTheory_HeckeVacuum_inv_act_mem
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ce.hex_4c.Thm_GlobalTheory_SplitDetValue_det_modulus_chi
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_SplitLinear_absFin_of_mul_conj
import Theorems.hex_02.hex_e6.Thm_GlobalTheory_SplitLinear_det_conj
import Theorems.hex_41.hex_c7.Thm_GlobalTheory_SplitLinear_sqrt_index
import Theorems.hex_18.hex_f4.Thm_GlobalTheory_SplitLinear_suppAt_one
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {e : AE D} {P : Pl D.host.E} {ϖ : 𝓞 D.host.E} {k : ℕ} {α : GA D T}
theorem solution (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (hL : (ΛT : Set _) = L0c D T)
    (hP : IsIdemAt e P) (hϖ : ϖ ∈ P.asIdeal) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (hα : IsHeckeElt T e (ϖ : D.host.E) k α)
    {Δ : Finset (WO S T)} (hΔ : IsHalfReps (latO S T ΛS ΛT fun _ => True) (cA D e) α Δ) :
    Δ.card = Ideal.absNorm P.asIdeal ^ (k * S.rank) := by
  have he := hP.1
  have he' := GlobalTheory.SplitScalar.isSplitIdem_conj he
  have hle : ∀ w ∈ latO S T ΛS ΛT (fun _ => True), IsHalf (cA D e) w →
      actO S T 1⁻¹ α⁻¹ w ∈ latO S T ΛS ΛT (fun _ => True) := by
    rw [hL, inv_one]; exact inv_act_mem he hα
  have h1 := GlobalTheory.SplitLinear.sqrt_index hS.1 hT.1 he' (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 S 1)
    (GlobalTheory.VecInv.isDetAt_detAt _ he'.1 T α) hle
  rw [inv_one, ← card_reps ((latO S T ΛS ΛT fun _ => True) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
    ((latO S T ΛS ΛT fun _ => True).comap (GlobalTheory.SplitHecke.actAdd S T 1 α⁻¹) ⊓ GlobalTheory.PlaceModel.half S T (cA D e))
    (R := Δ) (fun u hu => ⟨(hΔ.1 u hu).1, (GlobalTheory.PlaceModel.isHalf_iff S T).1 (hΔ.1 u hu).2⟩)
    fun w hw => (existsUnique_congr fun v => and_congr_right fun hv => ⟨fun h => ⟨h, (GlobalTheory.PlaceModel.half S T (cA D e)).sub_mem hw.2
      ((GlobalTheory.PlaceModel.isHalf_iff S T).1 (hΔ.1 v hv).2)⟩, fun h => h.1⟩).1 (hΔ.2 w hw.1)] at h1
  have hϖ0 : (ϖ : D.host.E) ≠ 0 := fun h => hϖ2 (by rw [show ϖ = 0 from RingOfIntegers.ext h]; exact zero_mem _)
  have hone : (1 : GA D T) ∈ Formalism.IndefR.Mult.locPart T (KsphC T ∅) e := by
    refine ⟨⟨one_mem _, fun y => ?_, by simp⟩, GlobalTheory.SplitLinear.suppAt_one e T⟩
    have h3 : finMat D.sp.cm.sig T.gram (1 : GA D T) = 1 := by
      change (mt T 1).map (finPart D) = 1
      rw [mt_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h3, Matrix.one_mulVec]
  have h2 := (GlobalTheory.SplitDetValue.det_modulus_chi D T P e hP ϖ hϖ hϖ2 (Formalism.L2.JoinChr.locU he.1 (Units.mk0 _ hϖ0))
    (by rw [Formalism.L2.JoinChr.locU_val, Formalism.L2.JoinChr.locE, Units.val_mk0]; ring) k α hα 1
    hone 1 hone
    (GlobalTheory.VecInv.detAt e he.1 T α) (by rw [one_mul, mul_one]; exact GlobalTheory.VecInv.isDetAt_detAt _ he.1 T α)).1
  rw [map_one, GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.modFac,
    GlobalTheory.SplitLinear.absFin_of_mul_conj (GlobalTheory.SplitLinear.det_conj he'.1 (GlobalTheory.VecInv.isDetAt_detAt _ he.1 T α)), h2,
    inv_inv, show GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin D 1 = 1 by simp [GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absFin, GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm.absV],
    Real.one_rpow, one_mul] at h1
  exact card_parity_sign_length_of_eq (Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)) h1
