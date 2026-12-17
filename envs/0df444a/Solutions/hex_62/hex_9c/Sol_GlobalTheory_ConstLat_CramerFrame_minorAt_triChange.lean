-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.minorAt_triChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:55.365488+00:00
-- url     : https://prove2.me/submissions/60310695-da9f-483d-b549-1871595deef8

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulUpperTriangular
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_WholeFlag_Glue_minorAt_mul_upperTriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame
namespace GlobalTheory.ConstLat.CramerFrame
theorem _root_.solution {K : Type} [Field K] {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) K)
    (Tm : Matrix (Fin g) (Fin g) K) (hT : Tm.BlockTriangular id) (hd : ∀ i, Tm i i ≠ 0)
    (k : ℕ) (hk : k ≤ g) (τ : Fin k → Fin (g + g)) :
    minorAt H k hk τ = minorAt (H * Tm⁻¹) k hk τ * ∏ i : Fin k, Tm (Fin.castLE hk i) (Fin.castLE hk i) := by
  have hdet : IsUnit Tm.det := by
    rw [Matrix.det_of_upperTriangular hT]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hd i).isUnit
  have hH : H * Tm⁻¹ * Tm = H := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Tm hdet, Matrix.mul_one]
  conv_lhs => rw [← hH]
  exact minorAt_mul_upperTriangular (H * Tm⁻¹) Tm hT k hk τ
end GlobalTheory.ConstLat.CramerFrame
