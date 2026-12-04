-- Prove2me | solution 1 for Formalism.L2.SG.Pf.pt_eq_of_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:53.59193+00:00
-- url     : https://prove2.me/submissions/2933795b-709d-481f-b01e-d96db1e58c48

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_f6.hex_c0.Thm_Formalism_L2_SG_Pf_cell_rep_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hCP : CellPointUniq) (hTF : TermFun D u u') (hrows : IsRowReps D F0 what₂)
    (t : Term D u u' F0 what₂) {F₁ F₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
    (h₁ : TermDef.Rep t.lam (lf D F0) (PD D t.lam (lf D F0) u') t.cls F₁)
    (h₂ : TermDef.Rep t.lam (lf D F0) (PD D t.lam (lf D F0) u') t.cls F₂) {w w' : Point D.host.E (D.R.rS + 1)}
    (c₁ : IsInCell (ZhatOM (ZhatL (lf D F0) F₁)) w) (c₂ : IsInCell (ZhatOM (ZhatL (lf D F0) F₂)) w') : w = w' := by
  have hC := (hTF F0 t.lam (hrows.1 _ t.mem)).2.1
  have c₂' := (cell_rep_iff hC h₁ h₂ w').mpr c₂
  obtain ⟨L, U, hL, hU, e⟩ := c₁
  obtain ⟨L', U', hL', hU', e'⟩ := c₂'
  exact hCP _ _ w w' L U L' U' hL hU hL' hU' (e.symm.trans e')
end Formalism.L2.SG.Pf
