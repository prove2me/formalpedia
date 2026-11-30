-- Prove2me | solution 1 for GlobalTheory.DeRham.GrpMor.pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:38:59.503051+00:00
-- url     : https://prove2.me/submissions/537620a9-1915-4507-a0cf-a8593d453e58

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_Cris_IsMor_pullback1_comp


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
open GlobalTheory.DeRham.GrpMor
variable {κ : DividedPowers I} {t : S ⟶ Sp R} {A : Over S} [GrpObj A]
  {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' : Over S'} [GrpObj A']
  {κ'' : DividedPowers I''} {t'' : S'' ⟶ Sp R''} {A'' : Over S''} [GrpObj A'']
  {σ : R →+* R'} {b : S' ⟶ S} {φ : A'.left ⟶ A.left}
namespace GlobalTheory.DeRham.GrpMor
theorem _root_.solution {τ : R' →+* R''} {b' : S'' ⟶ S'} {ψ : A''.left ⟶ A'.left} {ρ : R →+* R''}
    {b'' : S'' ⟶ S} {χ : A''.left ⟶ A.left} (m : GrpMor κ t A κ' t' A' σ b φ)
    (m' : GrpMor κ' t' A' κ'' t'' A'' τ b' ψ) (m'' : GrpMor κ t A κ'' t'' A'' ρ b'' χ)
    (e : ∀ r, τ (σ r) = ρ r) (e' : ψ ≫ φ = χ) (c : prim κ t A) : m'.pull (m.pull c) = m''.pull c :=
  Subtype.ext (IsMor.pullback1_comp m.isMor m'.isMor m''.isMor e e' c.1)
end GlobalTheory.DeRham.GrpMor
