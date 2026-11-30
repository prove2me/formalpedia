-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ZIntAdd_proof_7f1acd357d60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:47:07.914734+00:00
-- url     : https://prove2.me/submissions/2039eec8-92ae-473e-ac2e-4eadcc962dd2

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_89.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StZIntAdd
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_40.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZIntAdd
import Theorems.hex_9c.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_locDens_congr_germ_cdbb9f70069d
import Theorems.hex_82.hex_79.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_Res_isPotential_pot_9d0d1fc4fb7a
import Theorems.hex_88.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_Res_liftAt_mem_61d8fb3d277f
import Theorems.hex_5a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothPot_logH_9659036c08e0
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_b4.hex_9f.Thm_ReciprocityTheory_AnForm_M_PLAux_mInt_congr
import Theorems.hex_e8.hex_b1.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr
import Theorems.hex_6f.hex_95.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr_phi
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open ReciprocityTheory.AnForm.M Topology
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace ZIntAdd
theorem _root_.solution : ZIntAdd.Statement := by
  intro K _ _ ι _ P e L A B hP hR hL hA hB
  unfold zInt
  rw [dif_pos hR, dif_pos hR, dif_pos hR]
  set R := hR.some
  unfold Res.int
  have hpA := R.isPotential_pot (isSmoothPot_logH hA)
  have hpB := R.isPotential_pot (isSmoothPot_logH hB)
  have hpL : ∀ j, IsPotential R.atlas (R.pot (logH (L j))) :=
    fun j => R.isPotential_pot (isSmoothPot_logH (hL j))
  have hcons : ∀ Q : LocPot R.R.M, IsPotential R.atlas Q →
      ∀ i, IsPotential R.atlas ((Fin.cons Q fun j => R.pot (logH (L j)) :
        Fin (e + 1) → LocPot R.R.M) i) := by
    intro Q hQ i
    cases i using Fin.cases
    · exact hQ
    · exact hpL _
  have e1 : ∀ φ0 : MCone ι → ℝ,
      mInt R.atlas (fun j => R.pot ((Fin.cons φ0 fun j => logH (L j) : Fin (e + 1) → MCone ι → ℝ) j))
        (fun x => (fun _ => (1 : ℝ)) (R.pt x)) =
      mInt R.atlas (Fin.cons (R.pot φ0) fun j => R.pot (logH (L j))) (fun _ => 1) := by
    intro φ0
    refine ReciprocityTheory.AnForm.M.PLC.mInt_congr_phi _ _ _ (fun i a b => ?_) _
    cases i using Fin.cases <;> rfl
  rw [e1, e1, e1, ← mIntAdd R.atlas (R.pot (logH A)) (R.pot (logH B)) _ hpA hpB hpL _
    (mIntegrableCont _ _ (hcons _ hpA) _ continuous_const)
    (mIntegrableCont _ _ (hcons _ hpB) _ continuous_const)]
  refine ReciprocityTheory.AnForm.M.PLAux.mInt_congr fun j y hy => ?_
  congr 1
  refine locDens_congr_germ _ _ _ j y fun k => ?_
  cases k using Fin.cases
  · set x0 := (R.atlas.chart j).symm y
    have hopen : (R.atlas.chart j).target ∩ (R.atlas.chart j).symm ⁻¹' R.R.src (R.idx x0) ∈ 𝓝 y :=
      ((R.atlas.chart j).continuousOn_symm.isOpen_inter_preimage (R.atlas.chart j).open_target
        (R.R.isOpen_alt_bis _)).mem_nhds ⟨hy, R.mem_src_idx x0⟩
    filter_upwards [hopen] with y' hy'
    have hz : ∀ k, ∃ i, R.liftAt x0 ((R.atlas.chart j).symm y') ⟨k, i⟩ ≠ 0 := (R.liftAt_mem hy'.2).1
    show Real.log (A.h _ * B.h _) = Real.log (A.h _) + Real.log (B.h _)
    exact Real.log_mul (A.pos _ hz).ne' (B.pos _ hz).ne'
  · rfl
end ZIntAdd
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
