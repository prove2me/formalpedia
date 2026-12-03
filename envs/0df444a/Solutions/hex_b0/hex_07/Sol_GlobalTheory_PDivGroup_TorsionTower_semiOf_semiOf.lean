-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.semiOf_semiOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:56:02.833383+00:00
-- url     : https://prove2.me/submissions/569574b1-602a-4c4d-a086-6b8891d1659a

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
  {κ : DividedPowers I} {κ' : DividedPowers I'} {u : Sp O ⟶ Sp R} {u' : Sp O' ⟶ Sp R'}
  {ρ : R →+* R'} {σ : O →+* O'} {G' : PDivGroup p O'} {A' : Over (Sp O')} [GrpObj A']
  {φ : A'.left ⟶ A.left} (t' : G'.TorsionTower A') (t : G.TorsionTower A)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution {τ : O' →+* O''} {υ : O →+* O''} {G'' : PDivGroup p O''}
    {A'' : Over (Sp O'')} [GrpObj A''] {ψ : A''.left ⟶ A'.left} (t'' : G''.TorsionTower A'')
    {s : SemiHom σ G' G} {s' : SemiHom τ G'' G'} {s'' : SemiHom υ G'' G}
    (h : ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t'.y n).left ≫ φ)
    (h' : ∀ n, spMap (s'.app n).toRingHom ≫ (t'.y n).left = (t''.y n).left ≫ ψ)
    (h'' : ∀ n, spMap (s''.app n).toRingHom ≫ (t.y n).left = (t''.y n).left ≫ ψ ≫ φ)
    (n : ℕ) (a : G.A n) : s''.app n a = s'.app n (s.app n a) :=
  RingHom.congr_fun (t.ringHom_ext (g := (s'.app n).toRingHom.comp (s.app n).toRingHom) (by
    rw [Cris.spMap_comp, Category.assoc, h, h'', ← Category.assoc, ← Category.assoc, h'])) a
end GlobalTheory.PDivGroup.TorsionTower
