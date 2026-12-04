-- Prove2me | solution 1 for GlobalTheory.FormalValue.map_secVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:03.482858+00:00
-- url     : https://prove2.me/submissions/d7f01794-dff7-434e-96cf-abedd58ef57a

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_17.hex_21.Thm_GlobalTheory_FormalValue_expandsAt_value
import Theorems.hex_37.hex_da.Thm_GlobalTheory_FormalValue_map_tau_mul_wVal
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable (U)
namespace GlobalTheory.FormalValue
theorem _root_.solution {e k : ℕ} {σ : H0 U.LG.L k} {f : ∀ α : D.toPre.X, D.toPre.SecB k α}
    (h : U.ExpandsAt e k σ f) : ∃ F : Finset D.toPre.X, ∀ (S : Type) [CommRing S] [IsLocalRing S] (J : Ideal S)
      [IsAdicComplete J S] (s : Sp S ⟶ Sp R) (g : GtPt D.toPre (Over.mk s)) (x : Sp S ⟶ G.left),
      IsFormalPt U J g x → ∀ (T : Type) [CommRing T] [IsLocalRing T] (ρ : S →+* T), J ^ (e + 1) ≤ RingHom.ker ρ →
      (∀ α ∉ F, ∀ jf, ⊤ ≤ basePt g ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) jf → ρ (famVal g (f α) jf) = 0) ∧
      ∀ (F' : Finset D.toPre.X) (jL : U.LG.L.ι) (jM : D.toPre.P.L.ι) (jf jt : D.toPre.X → Fin 4 → D.toPre.P.L.ι),
        F ⊆ F' → ⊤ ≤ x ⁻¹ᵁ U.LG.L.U jL → ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM →
        (∀ α ∈ F', CohCharts g α jM (jf α) (jt α)) →
        ρ (secVal U σ x jL) =
          ρ ((tau U J x jL jM).val ^ k * ∑ α ∈ F', famVal g (f α) (jf α) * coordVal g α (jt α)) := by
  obtain ⟨F, hF⟩ := expandsAt_value U h
  refine ⟨F, fun S _ _ J _ s g x hx T _ _ ρ hρ => ?_⟩
  obtain ⟨y, hy⟩ := hx e
  have hπ : spMap (Ideal.Quotient.lift _ ρ hρ) ≫ thick S J e = spMap ρ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have H := hπ ▸ hy.comp (spMap (Ideal.Quotient.lift _ ρ hρ))
  obtain ⟨h₀, h₁⟩ := hF S s g x T ρ _ H
  refine ⟨h₀, fun F' jL jM jf jt hFF hL hM hc => ?_⟩
  have e₁ : ρ (∑ α ∈ F', famVal g (f α) (jf α) * coordVal g α (jt α)) =
      ρ (∑ α ∈ F, famVal g (f α) (jf α) * coordVal g α (jt α)) := by
    rw [map_sum, map_sum]
    refine (Finset.sum_subset hFF fun α hα hα' => ?_).symm
    rw [map_mul, h₀ α hα' _ (hc α hα).1, zero_mul]
  rw [map_mul, e₁, ← h₁ jL jM jf jt hL hM fun α hα => hc α (hFF hα), map_pow, ← _root_.mul_assoc, ← mul_pow,
    map_tau_mul_wVal hx hL hM ρ hρ H.1, one_pow, _root_.one_mul]
end GlobalTheory.FormalValue
