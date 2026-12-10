-- Prove2me | solution 1 for Formalism.L2.DIV.linkDIVt_closedK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:19:05.034596+00:00
-- url     : https://prove2.me/submissions/73992266-f19d-4d4c-a493-4d0897bde03b

import Mathlib
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Definitions.hex_f6.hex_f5.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeMkF
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_78.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeSel
import Theorems.hex_1f.hex_91.Thm_Formalism_L2_DIV_linkDIVt_of_rowsK
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.MainNotions Formalism.L2.Rows
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
namespace Formalism.L2.DIV
theorem _root_.solution (𝒟 : FamClass) (Cabs : ℝ)
    (Rk : ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm →
      Σ' x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, DivisionRowsKernel (Fm.ex x hx i))
    (h : Closed 𝒟 (fun Fm CH => ∀ hc : 𝒟 Fm, TuSize Fm → DGamSize Fm → BridgeRowsK Fm (Rk Fm hc) Cabs CH)) :
    Closed 𝒟 (fun Fm CH => TuSize Fm → DGamSize Fm → LinkDIVt Fm Cabs CH) := by
  obtain ⟨ε1, hε1, hK⟩ := h
  refine ⟨ε1, hε1, fun eps he he1 => ?_⟩
  obtain ⟨K, hKP⟩ := hK eps he he1
  exact ⟨K, fun Fm CH hc hL hT hG => linkDIVt_of_rowsK Fm (Rk Fm hc) Cabs CH (hKP Fm CH hc hL hc hT hG)⟩
end Formalism.L2.DIV
