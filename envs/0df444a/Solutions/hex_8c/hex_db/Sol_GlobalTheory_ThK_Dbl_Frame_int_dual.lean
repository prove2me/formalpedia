-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Frame.int_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:30.751306+00:00
-- url     : https://prove2.me/submissions/84dd8161-cafa-4f4d-a88d-a92031ebd22f

import Mathlib
import Definitions.hex_f0.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameB
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSiegelHProjArchEq
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open Formalism.UG (bc)
variable {S R β : Type} [CommRing S] [CommRing R] [Fintype β] [DecidableEq β]
namespace GlobalTheory.ThK.Dbl.Frame
theorem _root_.solution {A : Subring S} {c : S →+* S} (hc : ∀ z, c (c z) = z) (hA : ∀ z ∈ A, c z ∈ A) {G G' : Matrix β β S} {T : GL β S}
    (h : Int A G) (h' : Int A G') (e : G' * G = 1) (e' : G * T.1.map c = 1) : Int A T.1 ∧ Int A (T⁻¹).1 := by
  have e1 : T.1.map c = G' := by rw [← Matrix.one_mul (T.1.map c), ← e, Matrix.mul_assoc, e', Matrix.mul_one]
  have e2 : (T⁻¹).1.map c = G := by
    rw [← Matrix.one_mul ((T⁻¹).1.map c), ← e', Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  exact ⟨fun i j => hc (T.1 i j) ▸ hA _ ((e1 ▸ h') i j), fun i j => hc ((T⁻¹).1 i j) ▸ hA _ ((e2 ▸ h) i j)⟩
end GlobalTheory.ThK.Dbl.Frame
