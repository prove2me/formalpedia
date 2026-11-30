-- Prove2me | solution 1 for GlobalTheory.FrameFinite.gm_eq_of_pa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:07:44.578898+00:00
-- url     : https://prove2.me/submissions/99767110-27ab-45fb-97d1-c1d7f79af5a0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_00.hex_69.Thm_P2M_GlobalTheory_FrameFinite_pa___bijective_1a146d92cb58
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
namespace GlobalTheory.FrameFinite
theorem _root_.solution {X Z : Scheme.{0}} (q : X ⟶ Z) {W V V' : X.Opens} {U : Z.Opens} (l₁ : W ≤ V) (l₂ : W ≤ V')
    (l₃ : W ≤ q ⁻¹ᵁ U) (u : Γ(X, V)ˣ) (u' : Γ(X, V')ˣ) (g : Γ(Z, U)ˣ) (l₄ : ⊤ ≤ (W.ι ≫ q) ⁻¹ᵁ U)
    (h : pa W.ι (top_le l₁) u.val = pa (W.ι ≫ q) l₄ g.val * pa W.ι (top_le l₂) u'.val) (x : X) (hx : x ∈ W) :
    gm (𝟙 X) x V u = gm (𝟙 X ≫ q) x U g * gm (𝟙 X) x V' u' := by
  have e : rs l₁ u.val = pa q l₃ g.val * rs l₂ u'.val := (pa_ι_bijective W).1 (by
    rw [map_mul, pa_rs, pa_rs, pa_pa q W.ι l₃ _ _ rfl l₄]
    exact h)
  apply Units.ext
  rw [Units.val_mul, ← gs_unit (𝟙 X) x _ (l₁ hx), ← gs_unit (𝟙 X) x _ (l₂ hx), ← gs_unit (𝟙 X ≫ q) x _ (l₃ hx),
    ← gs_res (𝟙 X) x l₁ hx, ← gs_res (𝟙 X) x l₂ hx, ← Geo.Tor.gs_appLE q _ W l₃ (𝟙 X) x hx,
    ← gs_mul (𝟙 X) x W hx]
  exact congrArg (gs (𝟙 X) x W) e
end GlobalTheory.FrameFinite
