-- Prove2me | solution 1 for GlobalTheory.ShFam.LocTie.pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:14:25.219122+00:00
-- url     : https://prove2.me/submissions/0e84671b-dd07-48c0-b68a-447337ba6b5f

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PeriodComparisonProvisional
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_ShFam_pt_eq_of_heq
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}
variable {T : Top D} (h : LawsP T) {F : SrcFam (ambOf T.Q h.pins.1)} (t : ParTie T.Q h.pins.1 F) {L : CmList (ambOf T.Q h.pins.1)}
  {C : CxSt D.what₂.LL} (K : CutSt C) (R : ResSt C) {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg}
  (k : Kits F L C jC ng)
variable {h t K R k}
namespace GlobalTheory.ShFam
namespace LocTie
theorem _root_.solution (H : LocTie h k) : PtsTie h k := fun j h1 hm p =>
  pt_eq_of_heq (rk_dat_eq h F.κg h1 hm) (jj_dat_eq h F.κg h1 hm) (H j h1 hm p)
end LocTie
end GlobalTheory.ShFam
