-- Prove2me | solution 1 for PositivityTheory.HtPt.Mk.char_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:44.183079+00:00
-- url     : https://prove2.me/submissions/0ce50881-ffec-4887-be7a-453b69fefcdb

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_06.hex_59.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MkWeil
import Theorems.hex_78.hex_d2.Thm_PositivityTheory_HtPt_Mk_card_char_le
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution {T K K' : Type} [Group T] [Finite T] [Field K] [Field K'] (i : K →+* K')
    (hsep : ∀ t : T, (∀ χ : T →* Kˣ, χ t = 1) → t = 1) (χ' : T →* K'ˣ) :
    ∃ χ : T →* Kˣ, ∀ t, (χ' t : K') = i (χ t) := by
  obtain ⟨h1, -⟩ := card_char_le T K
  obtain ⟨h2, c2⟩ := card_char_le T K'
  obtain ⟨h3, c3⟩ := card_char_le (T →* Kˣ) K
  let ev : T →* ((T →* Kˣ) →* Kˣ) := MonoidHom.mk' (fun t => MonoidHom.mk' (fun χ => χ t) fun _ _ => rfl)
    fun a b => MonoidHom.ext fun χ => map_mul χ a b
  have hev : Function.Injective ev := (injective_iff_map_eq_one ev).2 fun t h =>
    hsep t fun χ => DFunLike.congr_fun h χ
  have c4 := Nat.card_le_card_of_injective _ hev
  let m : (T →* Kˣ) → (T →* K'ˣ) := fun χ => (Units.map i.toMonoidHom).comp χ
  have hm : Function.Injective m := fun a b h =>
    MonoidHom.ext fun t => Units.ext (i.injective (congrArg Units.val (DFunLike.congr_fun h t)))
  have hb := hm.bijective_of_nat_card_le (c2.trans (c4.trans c3))
  obtain ⟨χ, rfl⟩ := hb.2 χ'
  exact ⟨χ, fun t => rfl⟩
end PositivityTheory.HtPt.Mk
