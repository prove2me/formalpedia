-- Prove2me | solution 1 for GlobalTheory.LocM.LatGr.valR_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:31:15.99527+00:00
-- url     : https://prove2.me/submissions/06d52a41-99e4-4d6f-a8e8-ab821b4f466e

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_79.hex_4e.Thm_GlobalTheory_GradedPieces_diagAt_iff
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_LocM_LatChart_isTr_tr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open GlobalTheory.GradedPieces GlobalTheory.Points GlobalTheory.LieMet
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatGr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B}
variable (hex : ∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
  ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val)
include hex
namespace GlobalTheory.LocM.LatGr
theorem _root_.solution (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) {k : Type} [Field k]
    (x : Sp k ⟶ Z.X) {u u' : Vecs Dw (Y Z.i).t k} (hu : q.FrameAt x u) (hu' : q'.FrameAt x u')
    (d : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → k)
    (hd : ∀ σ, Diag (fun i => tanOf (tan_of_flagAt hu'.2.1 σ i)) (fun i => tanOf (tan_of_flagAt hu.2.1 σ i)) (d σ)) :
    valR x _ (q.tr q' e).val = ∏ σ, ∏ i, d σ i ^ e σ i :=
  LatChart.isTr_tr (hex q q' e) k x u u' d hu hu' fun σ => (diagAt_iff _ _ _).2 (hd σ)
end GlobalTheory.LocM.LatGr
