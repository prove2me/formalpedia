-- Prove2me | solution 1 for GlobalTheory.Mem.SJ.seam_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:51.051483+00:00
-- url     : https://prove2.me/submissions/f4e9e2bd-60af-4005-ad83-0a32f1fffed1

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeamExLinCpt
import Theorems.hex_cc.hex_70.Thm_GlobalTheory_Mem_SJ_seamEx_coords
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_Mem_SJ_seamEx_lin_cpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ
theorem solution (D : D7) (Bs : DefBase D.what₂.LL) (A : DefAmb Bs) (X : CxData A) (fc : DefSub A → DefFace Bs)
    (s : Bool) (R : Read D X fc s) (cr : Crd A fc) : Nonempty (Seam R cr) := by
  choose cφ hφ using fun u => seamEx_coords D.what₂.embLL (D.jN u) (D.div.Nu u).b (R.eNu u) (D.jN_basis u)
  obtain ⟨c, hc⟩ := seamEx_coords D.what₂.embLL D.jEE D.div.RR.b R.eRR D.jEE_basis
  refine ⟨{ cφ := cφ
            cF := lin (fun k => R.jV (Pi.single k 1))
            eR :=
              { toFun := fun F => X.iC cr true Bs.μ0 (cjv s (c F))
                map_add' := fun F G => ?_
                map_smul' := fun a F => ?_ }
            cφ_eq := hφ
            cF_eq := fun y => seamEx_lin_cpt _ _ y
            eR_eq := fun y => ?_ }⟩
  · rw [← map_add]
    congr 1
    funext i
    simp [cjv]
  · rw [← map_smul]
    congr 1
    funext i
    simp [cjv]
  · show X.iC cr true Bs.μ0 (cjv s (c _)) = _
    rw [← hc, LinearEquiv.apply_symm_apply]
    congr 1
    funext i
    simp [cjv, cpt, R.twist]
