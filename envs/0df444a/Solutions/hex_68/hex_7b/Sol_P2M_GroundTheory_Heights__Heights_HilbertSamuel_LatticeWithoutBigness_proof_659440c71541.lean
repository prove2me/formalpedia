-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_proof_659440c71541
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:06.669223+00:00
-- url     : https://prove2.me/submissions/b3c6156e-fb90-444b-9e7c-5960e7858be9

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PPtsIntegralZeroLowerNE
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_eb.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsSmallOfArVolPPos
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isSmoothHerm_twist_ebe1d6205211
import Theorems.hex_81.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isSemipositiveRel_twist_9a5c6caa874f
import Theorems.hex_06.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_isConjInvariantH_twist_a0337fd2b11d
import Theorems.hex_3a.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_nefOnFibres_twist_28922df68a20
import Theorems.hex_00.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_exists_small_section_of_arithmeticVolume_pos_14c083c343c4
import Theorems.hex_c6.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_exists_gt_of_lt_f335ef322597
import Theorems.hex_b6.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
import Theorems.hex_69.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_12.hex_18.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveComplexPoint_full_e5b7437fc745
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679
import Theorems.hex_c9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_OrbitDegree_full_f938816fbbe2
import Theorems.hex_94.hex_36.Thm_P2M_GroundTheory_Heights__Heights_PtsIntegralZeroLowerNE_proof_865dae93a4ea
import Theorems.hex_64.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_one
import Theorems.hex_67.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_metricChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open LatticeWithoutBigness
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LatticeWithoutBigness
theorem _root_.solution (hG : ArithmeticVolumeBigRefined.Statement) (hT : TopConstantTwist.Statement)
    (hM : BirationalModelExists.Statement) (hS : SmallSectionPointHeight.Statement)
    (hfin : CurvePointsFinite.Statement) : LatticeWithoutBigness.Statement := by
  intro K _ ι _ P P0 D A e' F II hII har hP0 hsemi hnef hconj hF hdense
  have hA : IsSmoothHerm A := hsemi.1
  have : Nonempty K := har.1

  have hdeg : ∀ W : Ideal (MRing ι), IsArithVar W 1 → (0 : ℝ) < degC W := by
    intro W hW
    have : Finite (projPts W) := hfin K ι W hW
    obtain ⟨z, hz⟩ := IndefiniteRowSideFullHecke.HeightsSet.CurveComplexPoint.full K ι W hW
    have : Nonempty (projPts W) := ⟨Quot.mk _ ⟨z, hz⟩⟩
    have : 0 < Nat.card (projPts W) := Nat.card_pos
    exact_mod_cast this

  have hmc : ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∀ c : ℝ, II K ι W 1 ![A.tensor (constLine c)] =
      II K ι W 1 ![A] - ptsIntegral (e := 0) W (pot (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)) (fun _ => c) := by
    intro W hW c
    have h := metricChange K ι (II K ι) (hII K ι) W 0 ![] A (fun _ => c) (fun _ _ _ => rfl) hW
      (fun j => j.elim0) hA contDiffOn_const
    have e1 : ∀ B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι, (Fin.snoc (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) B : Fin (0 + 1) → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) = ![B] :=
      fun B => by
        funext i
        fin_cases i
        rfl
    rw [e1, e1] at h
    exact h
  have hlow : ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∀ c : ℝ,
      c * degC W ≤ ptsIntegral (e := 0) W (pot (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)) (fun _ => c) := by
    intro W hW c
    exact PtsIntegralZeroLowerNE.proof K ι W _ (fun _ => c) c hW.2.1.2.1 (hfin K ι W hW)
      (fun _ _ _ _ => rfl) (fun _ _ => le_rfl)
  have h1P : (1 : MRing ι) ∉ P := fun h => har.2.1.1.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have hfun : ∀ B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι, (fun _ : Fin 1 => B) = ![B] := fun B => by
    funext i
    fin_cases i
    rfl
  rcases Nat.eq_zero_or_pos D with hD | hD
  ·
    subst hD
    obtain ⟨W, hWF, -⟩ := hdense 1 ⟨fun _ => 0, isMultiHomog_one⟩ h1P
    obtain ⟨hW, hPW, hle⟩ := hF W hWF
    have : P.IsPrime := har.2.1.1
    have hWP : P = W :=
      CurveIsOrbit.eq_of_le_of_ringKrullDim_eq (d := 1 + Fintype.card K) hPW har.2.2.2 hW.2.2.2
    rw [← hWP] at hle
    have htw : II K ι P 1 (fun _ => A.tensor (constLine e')) =
        II K ι P 1 (fun _ => A) - ((1 : ℕ) : ℝ) * e' * geomDeg P A 0 := hT K ι P 0 A e' II hII har hA
    rw [hfun, hfun] at htw
    have hm := hmc P har e'
    have hl := hlow P har e'
    show II K ι P 1 (fun _ => A) ≤ ((1 : ℕ) : ℝ) * e' * geomDeg P A 0
    rw [hfun]
    push_cast at htw ⊢
    linarith
  ·
    obtain ⟨Ω, _, y, hyP, hbir⟩ := hM K ι P (D + 1) har
    subst hyP
    by_contra hlt
    push Not at hlt
    obtain ⟨e'', hgt, htop⟩ := exists_gt_of_lt (N := ((D + 1 : ℕ) : ℝ)) (by positivity) hlt
    have htw := hT K ι (mCoordIdeal y) D A e'' II hII har hA
    have hvol := hG K ι Ω y D (A.tensor (constLine e'')) P0 II hD hII har hbir hP0
      (isSemipositiveRel_twist hsemi e'') (nefOnFibres_twist hnef e'') (isConjInvariantH_twist hconj e'')
    have hpos : 0 < arVolP (IsSmallH (mCoordIdeal y) y (A.tensor (constLine e'')))
        (chartLatNm y (A.tensor (constLine e'')).a) 1 D := by
      linarith
    obtain ⟨τ, hτ, s, hsL, hs0, hsm⟩ := exists_small_section_of_arithmeticVolume_pos hpos
    obtain ⟨f, hfh, hfP, hfW⟩ := hS K ι Ω y D (A.tensor (constLine e'')) τ s II hII har hbir
      (isSmoothHerm_twist hA e'') hτ hsL hs0 hsm
    obtain ⟨W, hWF, hfW'⟩ := hdense f hfh hfP
    obtain ⟨hW, hPW, hle⟩ := hF W hWF
    have h0 := hfW W hW hPW hfW'
    have hm := hmc W hW e''
    have hl := hlow W hW e''
    have hd := hdeg W hW
    nlinarith [mul_pos (sub_pos.mpr hgt) hd]
end LatticeWithoutBigness
end GroundTheory.Heights₂.Heights.HilbertSamuel
