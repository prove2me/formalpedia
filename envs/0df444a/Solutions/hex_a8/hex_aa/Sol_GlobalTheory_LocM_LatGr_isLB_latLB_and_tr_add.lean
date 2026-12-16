-- Prove2me | solution 1 for GlobalTheory.LocM.LatGr.isLB_latLB_and_tr_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:21.178517+00:00
-- url     : https://prove2.me/submissions/6a6bd73c-3877-472d-bc84-d9a4f3d4c86c

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Theorems.hex_91.hex_3a.Thm_GlobalTheory_LocM_LatGr_isLB_latLB
import Theorems.hex_b8.hex_13.Thm_GlobalTheory_LocM_LatGr_tr_add
import Theorems.hex_a9.hex_30.Thm_GlobalTheory_TwistSplit_tr_add
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
open GlobalTheory.LocM.LatGr
namespace GlobalTheory.LocM.LatGr
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ),
    p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z B : Mdl Y i₀) (L : Lat B),
    HasLatFlags Z L → (∀ (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
      ∃ a : Γ(Z.X, q.U ⊓ q'.U)ˣ, q.IsTr q' e a.val) →
    (∀ e, (latLB Z L e).IsLB) ∧ ∀ (q q' : LatChart Z L) (e e' : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ),
      q.tr q' (e + e') = q.tr q' e * q.tr q' e' :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hex => ⟨fun e => isLB_latLB hex hL e, fun q q' e e' => tr_add hex hL q q' e e'⟩
end GlobalTheory.LocM.LatGr
