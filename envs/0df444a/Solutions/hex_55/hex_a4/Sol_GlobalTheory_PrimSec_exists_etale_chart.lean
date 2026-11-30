-- Prove2me | solution 1 for GlobalTheory.PrimSec.exists_etale_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:57.929614+00:00
-- url     : https://prove2.me/submissions/83cc9893-2c87-44c9-8161-aedc065892c0

import Mathlib
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingExistsAssociatedOfSumEqZero
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Theorems.hex_5d.hex_6e.Thm_GlobalTheory_PrimSec_mem_basicOpen_iff
import Theorems.hex_72.hex_12.Thm_GlobalTheory_PrimSec_cst_smooth
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrimSec
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
namespace GlobalTheory.PrimSec
theorem _root_.solution (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {U : X.Opens} {x : X} (hx : x ∈ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U ∧ ∃ (n : ℕ) (φ : MvPolynomial (Fin n) R →+* Γ(X, V)),
      φ.comp MvPolynomial.C = AbLaw.cst f V ∧ φ.Etale := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hW : IsAffineOpen W := hW
  letI := (AbLaw.cst f W).toAlgebra
  haveI : Algebra.Smooth R Γ(X, W) := cst_smooth f hW
  obtain ⟨g, hg, hs⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have hxg : x ∈ X.basicOpen g := by
    exact (mem_basicOpen_iff hW ⟨x, hxW⟩ g).2 hg
  haveI := hW.isLocalization_basicOpen g
  letI := (AbLaw.cst f (X.basicOpen g)).toAlgebra
  haveI : IsScalarTower R Γ(X, W) Γ(X, X.basicOpen g) :=
    .of_algebraMap_eq fun r => (rs_cst f (X.basicOpen_le g) r).symm
  have h2 : Algebra.IsStandardSmooth R Γ(X, X.basicOpen g) :=
    .of_algEquiv ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(X, X.basicOpen g)).restrictScalars R)
  obtain ⟨n, φ, h3, h4⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial (f := AbLaw.cst f (X.basicOpen g)) h2
  exact ⟨_, hW.basicOpen g, hxg, (X.basicOpen_le g).trans hWU, n, φ, h3, h4⟩
end GlobalTheory.PrimSec
