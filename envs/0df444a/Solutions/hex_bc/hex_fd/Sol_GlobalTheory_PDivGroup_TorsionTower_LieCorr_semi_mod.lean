-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.LieCorr.semi_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:14.330919+00:00
-- url     : https://prove2.me/submissions/d1f31578-be49-4df8-ab52-855cab5d96a0

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁)
variable {v v' : epsR O ⟶ A}
variable {t} {x x' : G.Lie}
namespace GlobalTheory.PDivGroup.TorsionTower
namespace LieCorr
theorem _root_.solution {σ : O →+* O'} {G' : PDivGroup p O'} {A' : Over (Sp O')} [GrpObj A']
    {t' : G'.TorsionTower A'} {φ : A'.left ⟶ A.left} {s : SemiHom σ G' G}
    (hs : ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t'.y n).left ≫ φ)
    {x' : G'.Lie} {v' : epsR O' ⟶ A'} (h : t.LieCorr x v) (h' : t'.LieCorr x' v')
    (e : v'.left ≫ φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR σ) ≫ v.left) (w : G.omega) (n : ℕ) :
    (Ideal.Quotient.mk _ (x' (s.omega w)) : ModPow p O' n) = Ideal.Quotient.mk _ (σ (x w)) := by
  obtain ⟨ψ, h1, h2⟩ := h.2 n
  obtain ⟨ψ', h1', h2'⟩ := h'.2 n
  obtain ⟨a, ha⟩ := AugCot.d_surjective _ (w.1 n)
  let τ : ModPow p O n →+* ModPow p O' n := Ideal.quotientMap _ σ (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, map_natCast]
    exact Ideal.mem_span_singleton_self _)
  have k1 : spMap (ψ : G.A n →+* DualNumber (ModPow p O n)) ≫ (t.y n).left =
    spMap (epsTo O (ModPow p O n)).toRingHom ≫ v.left := congrArg Over.Hom.left h1
  have k2 : spMap (ψ' : G'.A n →+* DualNumber (ModPow p O' n)) ≫ (t'.y n).left =
    spMap (epsTo O' (ModPow p O' n)).toRingHom ≫ v'.left := congrArg Over.Hom.left h1'
  have k := t.ringHom_ext
    (f := (ψ' : G'.A n →+* DualNumber (ModPow p O' n)).comp (s.app n).toRingHom)
    (g := (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR τ).comp (ψ : G.A n →+* DualNumber (ModPow p O n))) (by
      rw [Cris.spMap_comp, Cris.spMap_comp, Category.assoc, Category.assoc, hs, k1,
        reassoc_of% k2, e, ← Category.assoc, ← Category.assoc, ← Cris.spMap_comp,
        ← Cris.spMap_comp]
      refine congrArg (spMap · ≫ v.left) (RingHom.ext fun z => TrivSqZeroExt.ext ?_ ?_)
      · exact (fst_epsTo ..).trans ((congrArg _ (add_zero _)).trans
          ((add_zero _).trans (congrArg τ (fst_epsTo _ z))).symm)
      · exact (snd_epsTo ..).trans ((congrArg _ (zero_add _)).trans
          ((zero_add _).trans (congrArg τ (snd_epsTo _ z))).symm))
  rw [h2' _ (s.app n a) (by rw [SemiHom.omega_val, ← ha, SemiBialgHom.cot_d])]
  exact (congrArg TrivSqZeroExt.snd (RingHom.congr_fun k a)).trans
    ((zero_add _).trans (congrArg τ (h2 w a ha).symm))
end LieCorr
end GlobalTheory.PDivGroup.TorsionTower
