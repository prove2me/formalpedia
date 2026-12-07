-- Prove2me | solution 1 for GlobalTheory.FlipRun.exists_classes_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:33.723681+00:00
-- url     : https://prove2.me/submissions/c190ed05-3fb0-46ab-b389-5d5ef73929d3

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_ec.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotalTensorThetaLiftEqOfSchwartzEqStatement
import Definitions.hex_d6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBiStatement
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClassSumSchwartzProductsGridPathStatement
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridSquareFlipSmallRouteEqInvSmulBigRoute
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e8.hex_f7.Thm_GlobalTheory_FlipRun_pathArgs_of_notMem
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_fc.hex_90.Thm_GlobalTheory_T_exists_classSum_schwartzProducts_gridPath
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.FlipRun
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) {W : G.Weil} (B : Frames G) (ρ : RealMatch W) (t : T) {e : AE D}
    (he : IsIdemSum e (locPl G t)) (n : Pl D.host.E → ℕ) {X Y X' Y' : Node} (p : Path T X Y) (q : Path T X' Y')
    (hp : OnGrid D.R.m t p) (hq : OnGrid D.R.m t q) (np : (edges p).Nodup) (nq : (edges q).Nodup)
    (hpq : ∀ b ∈ edges q, b ∉ edges p) {U : Type} (K : (∀ w, (locGrid G t w).Args) → U → ℂ)
    (h1 : ∀ (x z : ∀ w, (locGrid G t w).Args) (y : U), (∀ w ∈ locPl G t, ∀ b,
      z w b ∈ SplitFlip.matLat _ (unifAt w ^ n w • SplitFlip.stdLat (Kw w) _)) → K (x + z) y = K x y)
    (h2 : ∀ (x : ∀ w, (locGrid G t w).Args) (y : U), K x y ≠ 0 → ∀ w ∈ locPl G t, ∀ b, b ∈ edges p ∨ b ∈ edges q →
      x w b ∈ SplitFlip.matLat _ (SplitFlip.stdLat (Kw w) _)) :
    ∃ (ι : Type) (s : Finset ι) (φ d : ι → PureT G p) (φ' d' : ι → PureT G q) (r : ι → ArgT G p) (r' : ι → ArgT G q),
      (∀ κ ∈ s, VecAll ρ e p (φ κ) (d κ)) ∧ (∀ κ ∈ s, VecAll ρ e q (φ' κ) (d' κ)) ∧
      ∀ x x' y, HalfAll e p x → HalfAll e q x' → K (fun w => pathArgs B t w p x + pathArgs B t w q x') y =
        ∑ κ ∈ s, famProd p (φ κ) x * famProd q (φ' κ) x' * K (fun w => pathArgs B t w p (r κ) + pathArgs B t w q (r' κ)) y := by
  obtain ⟨ι, s, φ, d, r, a1, a2⟩ := GlobalTheory.T.exists_classSum_schwartzProducts_gridPath hL B ρ t he n p hp np (U := ArgT G q × U)
    (fun x y => K (x + fun w => pathArgs B t w q y.1) y.2) (fun x z y hz => by rw [add_right_comm, h1 _ z _ hz])
    fun x y h w hw b hb => by
      have := h2 _ _ h w hw b (.inl hb)
      rwa [Pi.add_apply, Pi.add_apply, pathArgs_of_notMem B t w q _ b fun h' => hpq b h' hb, add_zero] at this
  obtain ⟨ι', s', φ', d', r', b1, b2⟩ := GlobalTheory.T.exists_classSum_schwartzProducts_gridPath hL B ρ t he n q hq nq (U := ι × U)
    (fun x y => K ((fun w => pathArgs B t w p (r y.1)) + x) y.2) (fun x z y hz => by rw [← add_assoc, h1 _ z _ hz])
    fun x y h w hw b hb => by
      have := h2 _ _ h w hw b (.inr hb)
      rwa [Pi.add_apply, Pi.add_apply, pathArgs_of_notMem B t w p _ b (hpq b hb), zero_add] at this
  refine ⟨ι × ι', s ×ˢ s', fun κ => φ κ.1, fun κ => d κ.1, fun κ => φ' κ.2, fun κ => d' κ.2, fun κ => r κ.1, fun κ => r' κ.2,
    fun κ hκ => a1 _ (Finset.mem_product.1 hκ).1, fun κ hκ => b1 _ (Finset.mem_product.1 hκ).2, fun x x' y hx hx' => ?_⟩
  refine (a2 x (x', y) hx).trans ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun κ _ => ?_
  refine (congrArg _ (b2 x' (κ, y) hx')).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
end GlobalTheory.FlipRun
