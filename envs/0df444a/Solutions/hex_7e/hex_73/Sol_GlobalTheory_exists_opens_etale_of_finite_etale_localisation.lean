-- Prove2me | solution 1 for GlobalTheory.exists_opens_etale_of_finite_etale_localisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:00:42.747717+00:00
-- url     : https://prove2.me/submissions/265d9d84-fd35-4420-a8fa-160f8a516a72

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOpensEtaleOfUniqueClassicalPoints
import Theorems.hex_2e.hex_da.Thm_GlobalTheory_exists_opens_etale_of_finite_etale_localisation_of_isIntegral
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
set_option backward.isDefEq.respectTransparency false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π]
    (hN : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X) (W : Scheme.{0}) [IsIntegral W] (u : W ⟶ X)
    [LocallyOfFiniteType u] [IsDominant u] (w : W) (U : W.Opens) (hw : IsClosed ({w} : Set W))
    (hU : (U : Set W).Nonempty)
    (huniq : ∀ (p : ℕ) [Fact p.Prime] (a a' : Sp (OO p) ⟶ W), a ≫ u = a' ≫ u → a (cPt p) = w →
      spMap (IsLocalRing.residue (OO p)) ≫ a = spMap (IsLocalRing.residue (OO p)) ≫ a' →
        Set.range (gPt p ≫ a) ⊆ U → Set.range (gPt p ≫ a') ⊆ U → a = a')
    {T V : Scheme.{0}} (g : T ⟶ X) [Etale g] (h : V ⟶ W) [Etale h] (f : V ⟶ T)
    [IsFinite f] (sq : h ≫ u = f ≫ g)
    (hmono : ∀ (Z : Scheme.{0}) (a b : Z ⟶ V), a ≫ h = b ≫ h → a ≫ f = b ≫ f → a = b)
    (v : V) (hv : h v = w)
    (hgeo : ∀ (K : Type) [Field K] (a b : Spec (.of K) ⟶ V), a ≫ f = b ≫ f →
      (a ≫ f) (IsLocalRing.closedPoint K) = f v →
        a ≫ h = b ≫ h ∧ (a ≫ h) (IsLocalRing.closedPoint K) = w) :
    ∃ V : W.Opens, w ∈ V ∧ Etale (V.ι ≫ u) := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (g ≫ π)
  have := IsNormalScheme.of_pred hN
  have := isNormalScheme_of_smooth g
  let T' : T.Opens :=
    IsNormalScheme.component ⟨_, irreducibleComponent_mem_irreducibleComponents (f v)⟩
  have hv' : v ∈ f ⁻¹ᵁ T' := mem_irreducibleComponent
  have hcomp : ∀ {Z : Scheme.{0}} {a b : Z ⟶ (f ⁻¹ᵁ T').toScheme}, a ≫ f ∣_ T' = b ≫ f ∣_ T' →
      (a ≫ (f ⁻¹ᵁ T').ι) ≫ f = (b ≫ (f ⁻¹ᵁ T').ι) ≫ f := fun e => by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, reassoc_of% e]
  refine exists_opens_etale_of_finite_etale_localisation_of_isIntegral X π hN W u w U hw hU huniq
    (T'.ι ≫ g) ((f ⁻¹ᵁ T').ι ≫ h) (f ∣_ T') ?_ (fun Z a b e₁ e₂ => ?_) ⟨v, hv'⟩ ?_
    fun K _ a b e hc => ?_
  · rw [Category.assoc, sq, morphismRestrict_ι_assoc]
  · rw [← cancel_mono (f ⁻¹ᵁ T').ι]
    exact hmono _ _ _ (by simpa only [Category.assoc] using e₁) (hcomp e₂)
  · rw [Scheme.Hom.comp_apply]
    exact hv
  · have := hgeo K _ _ (hcomp e) (by
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, Scheme.Hom.comp_apply, hc,
        ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      rfl)
    simpa only [Category.assoc] using this
end GlobalTheory
