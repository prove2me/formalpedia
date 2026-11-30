-- Prove2me | solution 1 for GlobalTheory.DeRham.crysToDR_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:35:23.519497+00:00
-- url     : https://prove2.me/submissions/855e4aa7-0bf1-485e-9296-3bdbed229455

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Cris_IsMor_pullback1_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (κ : DividedPowers I) {t : S ⟶ Sp R} {A₀ B₀ : Over S} [GrpObj A₀] [GrpObj B₀]
  {A A' A'' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj A''] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {i'' : A₀.left ⟶ A''.left} {j : B₀.left ⟶ B.left}
namespace GlobalTheory.DeRham
theorem _root_.solution (h : IsGrpPullback A₀ A t i) {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'}
    {C₀ : Over S'} [GrpObj C₀] {C : Over (Sp R')} [GrpObj C] {l : C₀.left ⟶ C.left}
    (h' : IsGrpPullback C₀ C t' l) {σ : R →+* R'} {b₀ : S' ⟶ S} {b : Sp R' ⟶ Sp R}
    {φ₀ : C₀.left ⟶ A₀.left} {φ : C.left ⟶ A.left} (m : GrpMor κ t A₀ κ' t' C₀ σ b₀ φ₀)
    (n : GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) C σ b φ) (e : l ≫ φ = φ₀ ≫ i) {d : Crys κ t A₀}
    {d' : Crys κ' t' C₀} (hd : m.Corr d d') : n.Corr (crysToDR κ h d) (crysToDR κ' h' d') := by
  intro c
  show d' ((liftMor κ' h').pull (n.pull c)) = σ (d ((liftMor κ h).pull c))
  rw [← hd ((liftMor κ h).pull c)]
  have H := n.isMor.comp (liftMor κ' h').isMor
  exact congrArg d' (Subtype.ext
    ((IsMor.pullback1_comp n.isMor (liftMor κ' h').isMor H (fun _ ↦ rfl) rfl c.1).trans
      (IsMor.pullback1_comp (liftMor κ h).isMor m.isMor H (fun _ ↦ rfl) e.symm c.1).symm))
end GlobalTheory.DeRham
