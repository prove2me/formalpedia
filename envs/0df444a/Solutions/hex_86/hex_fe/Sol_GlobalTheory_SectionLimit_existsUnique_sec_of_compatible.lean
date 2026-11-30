-- Prove2me | solution 1 for GlobalTheory.SectionLimit.existsUnique_sec_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:02:19.18226+00:00
-- url     : https://prove2.me/submissions/4f62e489-ff89-4a72-bf91-33069bb84bb3

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Theorems.hex_4f.hex_3b.Thm_GlobalTheory_SectionLimit_exists_lim
import Theorems.hex_f9.hex_56.Thm_GlobalTheory_SectionLimit_eq_of_mk_eq
import Theorems.hex_64.hex_98.Thm_GlobalTheory_SectionLimit_sval_linSec
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SectionLimit
namespace GlobalTheory.SectionLimit
theorem _root_.solution : SecBaseChangeSt → ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R] (P : PolAV (Spec (CommRingCat.of R))) (n : ℕ), 1 ≤ n → ∀ s : ∀ e : ℕ, LB.Sec (LB.LinComb P.L (K := Fin 1) (fun _ => (fstG I e P.A).left) (fun _ => (n : ℤ))), (∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z) (J : (Z ⟶ P.A.left) → P.L.ι), Geo.Tor.Good P.L z J → Geo.Tor.sval (s (e + 1)) (r ≫ thickMap R I e P.A) z J = Geo.Tor.sval (s e) r z J) → ∃! σ : H0 P.L n, ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e P.A).left) (z : Z) (J : (Z ⟶ P.A.left) → P.L.ι), Geo.Tor.Good P.L z J → Geo.Tor.sval σ (r ≫ (fstG I e P.A).left) z J = Geo.Tor.sval (s e) r z J := by
  intro hS R _ _ _ I _ P n hn s hs
  have hL := P.isLB
  obtain ⟨N, β, hβ⟩ := exists_basis hS R P n hn
  have hpe : ∀ e, IsPullback (thickObj R I e P.A).hom (fstG I e P.A).left (thick R I e) P.A.hom :=
    fun e => (IsPullback.of_hasPullback P.A.hom (thick R I e)).flip
  choose c hc hcu using fun e => hβ _ _ _ _ _ (hpe e) (s e)
  have hcomp : ∀ e i, Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))) (c (e + 1) i) = c e i :=
    fun e => congrFun (hcu e (fun i => Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (e + 1)))
      (c (e + 1) i)) fun Z r z J hJ => by
        have h₁ : thickMap R I e P.A ≫ (thickObj R I (e + 1) P.A).hom =
            (thickObj R I e P.A).hom ≫ thickTrans R I e := pullback.lift_snd _ _ _
        have h₂ : thickMap R I e P.A ≫ (fstG I (e + 1) P.A).left = (fstG I e P.A).left :=
          (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        rw [← hs e Z r z J hJ, hc (e + 1) Z _ z J hJ, Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc]
        exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (cst_comp _ _ _ _))
  choose a ha using fun i => exists_lim I (fun e => c e i) (fun e => hcomp e i)
  have down : ∀ (σ : H0 P.L n) (a : Fin N → R), Rep (𝟙 _) P.A.hom β σ a → ∀ (e : ℕ) (Z : Scheme.{0})
      (r : Z ⟶ (thickObj R I e P.A).left) (z : Z) (J : (Z ⟶ P.A.left) → P.L.ι), Good P.L z J →
      sval σ (r ≫ (fstG I e P.A).left) z J = ∑ i, cst (r ≫ (thickObj R I e P.A).hom) z
        (Ideal.Quotient.mk (I ^ (e + 1)) (a i)) * sval (β i) (r ≫ (fstG I e P.A).left) z J :=
    fun σ a h e Z r z J hJ => by
      rw [h Z _ z J hJ, Category.comp_id, Category.assoc, ← (hpe e).w, ← Category.assoc]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (cst_comp _ _ _ _)
  have hlin : Rep (𝟙 _) P.A.hom β (linSec (fun i => scal P.A.hom (a i)) β) a := fun Z r z J hJ => by
    rw [sval_linSec _ _ _ _ _ hJ, Category.comp_id]
  refine ⟨linSec (fun i => scal P.A.hom (a i)) β, fun e Z r z J hJ => ?_, fun σ hσ => ?_⟩
  · rw [down _ a hlin e Z r z J hJ, hc e Z r z J hJ]
    simp only [ha]
  · obtain ⟨a', ha', -⟩ := hβ R (𝟙 _) _ (𝟙 _) P.A.hom (IsPullback.of_vert_isIso ⟨by simp⟩) σ
    have : a' = a := funext fun i => eq_of_mk_eq I fun e => by
      rw [ha]
      exact congrFun (hcu e (fun i => Ideal.Quotient.mk (I ^ (e + 1)) (a' i)) fun Z r z J hJ =>
        (hσ e Z r z J hJ).symm.trans (down σ a' ha' e Z r z J hJ)) i
    subst this
    exact SecOps.sec_ext (sec_ext_val hL fun y J hJ => (ha' _ _ y J hJ).trans (hlin _ _ y J hJ).symm)
end GlobalTheory.SectionLimit
