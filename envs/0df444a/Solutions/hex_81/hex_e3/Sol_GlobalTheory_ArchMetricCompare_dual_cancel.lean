-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.dual_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:54:27.430485+00:00
-- url     : https://prove2.me/submissions/14946d09-6a21-478d-97a5-26c84f7b6179

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_95.hex_6f.Thm_GlobalTheory_ArchMetricCompare_dualMap_injective
import Theorems.hex_2f.hex_2c.Thm_GlobalTheory_ArchMetricCompare_subsingleton_dual
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
variable {K : Type} [Field K] {σ : K →+* ℂ} {G : Over (Sp K)} [GrpObj G] {φ : A.left ⟶ G.left}
  {t : epsR K ⟶ G} {t' : epsR ℂ ⟶ A}
omit u
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution (σ : K →+* ℂ) {X : Scheme.{0}} {x y : Sp (DualNumber K) ⟶ X}
    (e : spMap (dualMap σ) ≫ x = spMap (dualMap σ) ≫ y) : x = y := by
  have := subsingleton_dual K
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (DualNumber ℂ)) := inferInstance
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := (spMap (dualMap σ) ≫ x) p) (U := ⊤) trivial
  have k : ∀ z : Sp (DualNumber K) ⟶ X, (spMap (dualMap σ) ≫ z) p ∈ U → ⊤ ≤ z ⁻¹ᵁ U := fun z hz q _ => by
    rw [Subsingleton.elim (α := PrimeSpectrum (DualNumber K)) q (spMap (dualMap σ) p)]
    exact hz
  have h₁ := k x hx
  have h₂ := k y (e ▸ hx)
  refine TangentOrigin.ext_evalPt hU h₁ h₂ (RingHom.ext fun f => dualMap_injective σ ?_)
  have c : ∀ (a b : Sp (DualNumber ℂ) ⟶ X) (ha : ⊤ ≤ a ⁻¹ᵁ U) (hb : ⊤ ≤ b ⁻¹ᵁ U), a = b →
      TangentOrigin.evalPt a U ha f = TangentOrigin.evalPt b U hb f := by
    rintro a _ _ _ rfl
    rfl
  have l : ∀ z : Sp (DualNumber K) ⟶ X, ⊤ ≤ z ⁻¹ᵁ U → ⊤ ≤ (spMap (dualMap σ) ≫ z) ⁻¹ᵁ U := fun z hz q _ =>
    hz (show spMap (dualMap σ) q ∈ (⊤ : (Sp (DualNumber K)).Opens) from trivial)
  exact (TangentOrigin.evalPt_spMap_comp _ x U h₁ (l x h₁) f).symm.trans ((c _ _ _ _ e).trans
    (TangentOrigin.evalPt_spMap_comp _ y U h₂ (l y h₂) f))
end GlobalTheory.ArchMetricCompare
