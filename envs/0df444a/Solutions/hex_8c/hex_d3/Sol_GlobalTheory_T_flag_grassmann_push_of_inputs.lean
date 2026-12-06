-- Prove2me | solution 1 for GlobalTheory.T.flag_grassmann_push_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:11:34.383903+00:00
-- url     : https://prove2.me/submissions/22b8698d-688b-46fa-8b52-ebcf08e96329

import Mathlib
import Definitions.hex_66.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGrassmannPushOfInputs
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_ac.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassPush
import Definitions.hex_d9.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGrassmannPushOfInputsStatement
import Theorems.hex_e2.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_linLine_jForms
import Theorems.hex_4e.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_prod_jForms
import Theorems.hex_4a.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_pts_linForms
import Theorems.hex_62.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_pts_neg_eq
import Theorems.hex_30.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ptsIntegral_projection
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_projFormula
import Theorems.hex_60.hex_3d.Thm_GlobalTheory_T_flag_points_integral_product_formula
import Theorems.hex_e0.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_GrassArithVar_full_7fbacb112391
import Theorems.hex_fe.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FA_eq_prod_e63b2ef9c8d1
import Theorems.hex_9d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_proof_f8c994b2caa3
import Theorems.hex_03.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_proof_65b2910f11fe
import Theorems.hex_b3.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_proof_1a1133e1c155
import Theorems.hex_dd.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HFlProdLinear_proof_64f9c94d5b0c
import Theorems.hex_76.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandCount_proof_926647cd8ce3
import Theorems.hex_f9.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_full_7fc55abaafba
import Theorems.hex_99.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Targets_genFibreExists_e637f7e552f2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Forms
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
theorem flagInt_C_mul (c : ℚ) (P : RootPoly Ψ N) : flagInt Ψ N (C c * P) = c * flagInt Ψ N P := by
  have h : antisym Ψ N (C c * P) = C c * antisym Ψ N P := by
    unfold antisym
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, rename_C, mul_smul_comm]
  unfold flagInt
  rw [h, coeff_C_mul]
end Forms
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Proj
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
omit [DecidableEq Ψ]
theorem isBlockMap_grFl (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsBlockMap (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN) := by
  have hκ : Function.Injective (grFlKappa Ψ N j hj hjN) := fun t t' h =>
    (Fintype.equivFin Ψ).symm.injective (congrArg Prod.fst h)
  refine ⟨hκ, ?_, fun _ => rfl, ?_⟩
  · rintro ⟨t, I⟩ ⟨t', I'⟩ h
    simp only [grFlV, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hκ h1
    obtain rfl := plToIncr_injective _ _ (eq_of_heq h2)
    rfl
  · rintro ⟨q, A⟩ ⟨t, rfl⟩
    obtain ⟨I, hI⟩ := plToIncr_surjective (m := N - j) (N := N)
      (s := ((grFlKappa Ψ N j hj hjN t).2 : ℕ) + 1) (by show j - 1 + 1 = j; omega) (by omega) A
    exact ⟨⟨t, I⟩, congrArg (Sigma.mk _) hI⟩
end Proj
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Proj
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
theorem linDeg_muForm_apply (τ : Ψ) (i : Fin (N - 1)) :
    linDeg Ψ N (muForm Ψ N j) (τ, i) = if (i : ℕ) + 1 = j then -1 else 0 := by
  have hi := i.isLt
  unfold linDeg
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single τ (fun τ' hτ' => by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [xDeg, Ne.symm hτ'])]
  simp only [xDeg, if_true, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin N, muForm Ψ N j (τ, a) * (if (i : ℕ) = a then 1 else 0) =
      if (i : ℕ) < j then 0 else 1 := by
    rw [Fintype.sum_eq_single ⟨i, by omega⟩]
    · simp [muForm]
    · intro a ha
      have : (i : ℕ) ≠ a := fun h => ha (Fin.ext h.symm)
      simp [this]
  have h2 : ∑ a : Fin N, muForm Ψ N j (τ, a) * (if (i : ℕ) + 1 = a then 1 else 0) =
      if (i : ℕ) + 1 < j then 0 else 1 := by
    rw [Fintype.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
    · simp [muForm]
    · intro a ha
      have : (i : ℕ) + 1 ≠ a := fun h => ha (Fin.ext h.symm)
      simp [this]
  rw [h1, h2]
  split_ifs <;> omega
end Proj
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Proj
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
theorem linDeg_muForm (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    linDeg Ψ N (muForm Ψ N j) = pullDeg (grFlKappa Ψ N j hj hjN) (fun _ => -1) := by
  have hκ : Function.Injective (grFlKappa Ψ N j hj hjN) := (isBlockMap_grFl hj hjN).1
  funext ⟨τ, i⟩
  rw [linDeg_muForm_apply]
  unfold pullDeg
  by_cases h : (i : ℕ) + 1 = j
  · have hq : (τ, i) = grFlKappa Ψ N j hj hjN (Fintype.equivFin Ψ τ) := by
      simp only [grFlKappa, Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
      exact Fin.ext (by simp; omega)
    rw [if_pos h, hq, hκ.extend_apply]
  · rw [if_neg h, Function.extend_apply']
    · rfl
    · rintro ⟨t, ht⟩
      apply h
      have := congrArg (fun q : FlBlock Ψ N => (q.2 : ℕ)) ht
      simp only [grFlKappa] at this
      omega
end Proj
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Proj
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
theorem isPullHerm_mu (hj : 1 ≤ j) (hjN : j ≤ N - 1) :
    IsPullHerm (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN)
      (fsHerm (plBlocks (Fintype.card Ψ) j (N - j)) (fun _ => -1)) (linLine Ψ N (muForm Ψ N j)) := by
  refine ⟨linDeg_muForm hj hjN, fun z => ?_⟩
  show refNorm (linDeg Ψ N (muForm Ψ N j)) z = refNorm (fun _ => (-1 : ℤ)) (fun p => z (grFlV Ψ N j hj hjN p))
  unfold refNorm
  rw [Fintype.prod_prod_type]
  refine (Equiv.prod_comp (Fintype.equivFin Ψ).symm _).symm.trans (Finset.prod_congr rfl fun t _ => ?_)
  have hlt : j - 1 < N - 1 := by omega
  rw [Fintype.prod_eq_single ⟨j - 1, hlt⟩ (fun i hi => by
    rw [linDeg_muForm_apply, if_neg (fun h => hi (Fin.ext (by simp; omega)))]
    simp)]
  rw [linDeg_muForm_apply, if_pos (by simp; omega)]
  congr 1
  exact (Equiv.sum_comp (plIncrEquiv (m := N - j) (N := N) (s := j - 1 + 1) (by omega) (by omega))
    (fun A => ‖z ⟨((Fintype.equivFin Ψ).symm t, ⟨j - 1, hlt⟩), A⟩‖ ^ 2)).symm
end Proj
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section Forms
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
theorem linLine_faForms :
    (fun i => linLine Ψ N (faForms Ψ N j i)) =
      Fin.append (fun _ : Fin (dimN Ψ N j + 1) => linLine Ψ N (muForm Ψ N j)) (vandLine Ψ N j) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [faForms]
  · simp [faForms, vandLine]
end Forms
end GroundTheory.Heights₂.Heights.LowerBoundFree
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem flagGrassPush : GlobalTheory.CompanionTheory.Ar.PB.Inputs → ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement →
    GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGrassPush.Statement := by
  intro hIn hSys II Ψ _ _ _ N j cf hII hN hj hjN
  have hcnt : dimN Ψ N j + vandCount Ψ N j = dimFl Ψ N := VandCount.proof Ψ N j (by omega)
  have hAr0 : IsArithVar (PFl Ψ N) (dimFl Ψ N + 1) := FlagArithVar.proof Ψ N hN
  have hArFl : IsArithVar (PFl Ψ N) (dimN Ψ N j + 1 + vandCount Ψ N j) := by
    rwa [show dimFl Ψ N + 1 = dimN Ψ N j + 1 + vandCount Ψ N j by omega] at hAr0
  have hArFl' : IsArithVar (PFl Ψ N) (dimN Ψ N j + vandCount Ψ N j + 1) := by
    rwa [show dimN Ψ N j + 1 + vandCount Ψ N j = dimN Ψ N j + vandCount Ψ N j + 1 by omega] at hArFl
  have hArGr : IsArithVar (grassIdeal (Fintype.card Ψ) j (N - j)) (dimN Ψ N j + 1) :=
    GrassArithVar.full (Fintype.card Ψ) j (N - j) Fintype.card_pos
  have hIm := FlagImageGrass.proof Ψ N j hj hjN
  have hArIm : IsArithVar (imageZ (grFlV Ψ N j hj hjN) (PFl Ψ N)) (dimN Ψ N j + 1) := by
    rw [hIm]
    exact hArGr
  have hb := isBlockMap_grFl (Ψ := Ψ) (N := N) (j := j) hj hjN
  obtain ⟨G⟩ := Targets.genFibreExists _ _ _ _ _ _ (PFl Ψ N) _ hb hArFl
  obtain ⟨J, hJ, -⟩ := Targets.ExistsUnique.full G.Φ (fibreIdx (FlIdx Ψ N) (grFlKappa Ψ N j hj hjN))

  have hPF := hIn.projFormula II hII (Fin (Fintype.card Ψ)) (plBlocks (Fintype.card Ψ) j (N - j))
    (FlBlock Ψ N) (FlIdx Ψ N) (grFlKappa Ψ N j hj hjN) (grFlV Ψ N j hj hjN) (PFl Ψ N) (dimN Ψ N j + 1)
    (vandCount Ψ N j) G J (fun _ => fsHerm (plBlocks (Fintype.card Ψ) j (N - j)) (fun _ => -1))
    (fun _ => linLine Ψ N (muForm Ψ N j)) (vandLine Ψ N j) hb hArFl hArIm hJ
    (fun _ => isSmoothHerm_fsHerm _) (fun _ => isPullHerm_mu hj hjN) (fun _ => isSmoothHerm_fsHerm _)
  rw [hIm] at hPF
  have hprod := HFlProdLinear.proof FlagArithVar.proof II Ψ N (dimN Ψ N j + 1 + vandCount Ψ N j) cf
    (faForms Ψ N j) hII hN (by omega)
  rw [linLine_faForms Ψ N j, hPF, ← FA_eq_prod] at hprod
  have hinv := FsInvPow.proof II (Fin (Fintype.card Ψ)) (plBlocks (Fintype.card Ψ) j (N - j))
    (grassIdeal (Fintype.card Ψ) j (N - j)) (dimN Ψ N j + 1) hII hArGr

  have hgeo := ptsIntegral_projection hIn.projFormula ⟨II, hII⟩ (Fin (Fintype.card Ψ))
    (plBlocks (Fintype.card Ψ) j (N - j)) (FlBlock Ψ N) (FlIdx Ψ N) (grFlKappa Ψ N j hj hjN)
    (grFlV Ψ N j hj hjN) (PFl Ψ N) (dimN Ψ N j) (vandCount Ψ N j) G J
    (fun _ => fsHerm (plBlocks (Fintype.card Ψ) j (N - j)) (fun _ => -1))
    (fun _ => linLine Ψ N (muForm Ψ N j)) (vandLine Ψ N j) hb hArFl' hArIm hJ
    (fun _ => isSmoothHerm_fsHerm _) (fun _ => isPullHerm_mu hj hjN) (fun _ => isSmoothHerm_fsHerm _)
  rw [hIm, pts_neg_eq (hII _ _) hArGr, ← linLine_jForms,
    pts_linForms Ψ N II hII hN (fun w => GlobalTheory.T.flag_points_integral_product_formula hIn hSys Ψ N w hN) _ hcnt, prod_jForms] at hgeo
  have hJint : (Jint Ψ N j cf : ℝ) =
      (cf : ℝ) * ((flagInt Ψ N (muPoly Ψ N j ^ dimN Ψ N j * vandBlocks Ψ N j) : ℚ) : ℝ) := by
    unfold Jint fib
    rw [show muPoly Ψ N j ^ dimN Ψ N j * (C cf * vandBlocks Ψ N j) =
      C cf * (muPoly Ψ N j ^ dimN Ψ N j * vandBlocks Ψ N j) by ring, flagInt_C_mul]
    push_cast
    rfl
  rw [hprod, hinv, hJint, hgeo]
  ring
end GlobalTheory.CompanionTheory.Ar.Giv
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.CompanionTheory.Ar.PB.Inputs → ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGrassPush.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.flagGrassPush | exact GlobalTheory.CompanionTheory.Ar.Giv.flagGrassPush | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.flagGrassPush <;> assumption)
