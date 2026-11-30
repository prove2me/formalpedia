-- Prove2me | solution 1 for GlobalTheory.CechDR.pullForm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:41.168841+00:00
-- url     : https://prove2.me/submissions/0455f58b-5433-454a-af58-6163a3f68546

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_bd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupId
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_CechDR_cechTripleRestrictComposite_injective_cohomology_forms
import Theorems.hex_d5.hex_bc.Thm_GlobalTheory_CechDR_tri_pull_pullO
import Theorems.hex_80.hex_91.Thm_GlobalTheory_CechDR_tri_res_pullO
import Theorems.hex_b2.hex_88.Thm_GlobalTheory_CechDR_tri_res_resO
import Theorems.hex_10.hex_90.Thm_GlobalTheory_CechDR_IsPullForm_eq_pullForm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_CechDR_isPullForm_pullForm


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechDR
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {X X' X'' : Scheme.{0}}
  {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {s'' : X'' ⟶ Sp R''} {σ : R →+* R'} {τ : R' →+* R''}
  {ψ : X'' ⟶ X'} {φ : X' ⟶ X}
namespace GlobalTheory.CechDR
theorem _root_.solution (h : φ ≫ s = s' ≫ spMap σ) (h' : ψ ≫ s' = s'' ≫ spMap τ)
    (h'' : (ψ ≫ φ) ≫ s = s'' ≫ spMap (τ.comp σ)) (a : GlobForm s) :
    pullForm h' (pullForm h a) = pullForm h'' a := by
  refine IsPullForm.eq_pullForm h'' ((cechTripleRestrictComposite_injective_cohomology_forms ψ φ s'').2.2 ?_)
  have p0 : pullGlob1 (pairPull h) a = pullGlob1 (pairRes φ s') (pullForm h a) := isPullForm_pullForm h a
  have p1 : pullGlob1 (pairPull h') (pullForm h a) = pullGlob1 (pairRes ψ s'') (pullForm h' (pullForm h a)) :=
    isPullForm_pullForm h' _
  rw [(tri_pull_pullO h h' h'').2.2, p0, (tri_res_pullO h').2.2, p1, (tri_res_resO ψ φ s'').2.2]
end GlobalTheory.CechDR
