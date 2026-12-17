-- Prove2me | solution 2 for GlobalTheory.ChernReg.JetSmooth.contDiffOn_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:18:04.14354+00:00
-- url     : https://prove2.me/submissions/fc45f2ca-70d0-4a9e-afc6-363810f1ee6e

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.JetSmooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
theorem _root_.solution {A : E → Matrix (Fin d) (Fin d) ℂ} {S : Set E}
    (hA : ∀ k l, ContDiffOn ℝ ∞ (fun z => A z k l) S) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) S := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hA _ _)
