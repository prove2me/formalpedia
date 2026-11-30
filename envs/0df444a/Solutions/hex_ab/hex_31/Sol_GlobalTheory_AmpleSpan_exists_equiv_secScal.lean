-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.exists_equiv_secScal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:56:33.706676+00:00
-- url     : https://prove2.me/submissions/665c3f09-d747-4e06-893d-436717d5128c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_76.hex_92.Thm_GlobalTheory_AmpleSpan_existsUnique_secScal
import Theorems.hex_30.hex_c3.Thm_GlobalTheory_AmpleSpan_secScal_symm
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_AmpleSpan_formEq_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y' ⟶ X)} {ε' : K' → ℤ} {h : Y' ⟶ Y}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (hL : L.IsLB) [IsIso h] (e : FormEq (fun k => h ≫ φ k) ε φ' ε') :
    ∃ E : LB.Sec (LB.LinComb L φ ε) ≃ LB.Sec (LB.LinComb L φ' ε'),
      ∀ s s', GeneratorPullback.SecScal L φ' ε' s' φ ε s h 1 ↔ E s = s' := by
  have e' : FormEq (fun k => inv h ≫ φ' k) ε' φ ε := fun U _ v => by
    have := formEq_comp e (inv h) U v
    simp only [IsIso.inv_hom_id_assoc] at this
    exact this.symm
  choose F hF uF using existsUnique_secScal hL e
  choose G hG uG using existsUnique_secScal hL e'
  refine ⟨⟨F, G, fun s => (uG _ _ (secScal_symm hL (hF s) (IsIso.inv_hom_id h))).symm,
    fun s => (uF _ _ (secScal_symm hL (hG s) (IsIso.hom_inv_id h))).symm⟩,
    fun s s' => ⟨fun H => (uF s s' H).symm, ?_⟩⟩
  rintro rfl
  exact hF s
end GlobalTheory.AmpleSpan
