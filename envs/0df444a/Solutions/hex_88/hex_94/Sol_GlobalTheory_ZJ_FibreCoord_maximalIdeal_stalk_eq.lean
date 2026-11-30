-- Prove2me | solution 1 for GlobalTheory.ZJ.FibreCoord.maximalIdeal_stalk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:18.815628+00:00
-- url     : https://prove2.me/submissions/0addc86a-95ea-4815-b876-0e09ab1910ca

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalCoordinates
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_a8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoordReducedFibreClosedPoint
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.FibreCoord
namespace GlobalTheory.ZJ.FibreCoord
theorem _root_.solution {G Z : Scheme.{0}} (f : G ⟶ Z) {V : Z.Opens} {W : G.Opens} (hW : IsAffineOpen W)
    (hle : W ≤ f ⁻¹ᵁ V) (w : G) (hw : w ∈ W) {g : ℕ} (u : Fin g → Γ(G, W)) (s : Γ(G, W)) (m : Ideal Γ(G, W))
    (hm : m = (hW.primeIdealOf ⟨w, hw⟩).asIdeal) (hs : s ∉ m) (hu : ∀ i, u i ∈ m)
    (H : ∀ a ∈ m, s * a ∈ Ideal.span (Set.range u) ⊔
      ((m.comap (f.appLE V W hle).hom).map (f.appLE V W hle).hom).radical) :
    IsLocalRing.maximalIdeal (G.presheaf.stalk w) =
      Ideal.span (Set.range fun i => (G.presheaf.germ W w hw).hom (u i)) ⊔
        ((IsLocalRing.maximalIdeal (Z.presheaf.stalk (f w))).map (f.stalkMap w).hom).radical := by
  subst hm
  letI := G.presheaf.algebra_section_stalk (⟨w, hw⟩ : W)
  haveI := hW.isLocalization_stalk ⟨w, hw⟩
  have hmem : ∀ a : Γ(G, W), (G.presheaf.germ W w hw).hom a ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk w) ↔
      a ∈ (hW.primeIdealOf ⟨w, hw⟩).asIdeal := fun a =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff (G.presheaf.stalk w) (hW.primeIdealOf ⟨w, hw⟩).asIdeal a
  apply le_antisymm
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (hW.primeIdealOf ⟨w, hw⟩).asIdeal (G.presheaf.stalk w),
      Ideal.map_le_iff_le_comap]
    intro a ha
    have h1 := Ideal.mem_map_of_mem (G.presheaf.germ W w hw).hom (H a ha)
    have hsu : IsUnit ((G.presheaf.germ W w hw).hom s) := by
      by_contra hn
      exact hs ((hmem s).mp hn)
    rw [map_mul, Ideal.unit_mul_mem_iff_mem _ hsu, Ideal.map_sup, Ideal.map_span, ← Set.range_comp] at h1
    refine SetLike.le_def.mp (sup_le_sup_left (le_trans (Ideal.map_radical_le _) (Ideal.radical_mono ?_)) _) h1
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro r hr
    have e : (G.presheaf.germ W w hw).hom ((f.appLE V W hle).hom r) =
        (f.stalkMap w).hom ((Z.presheaf.germ V (f w) (hle hw)).hom r) := by
      have e' : f.appLE V W hle ≫ G.presheaf.germ W w hw = Z.presheaf.germ V (f w) (hle hw) ≫ f.stalkMap w := by
        refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap f V w (hle hw)).symm
        rw [Scheme.Hom.appLE, Category.assoc, G.presheaf.germ_res]
      exact congr($(e').hom r)
    have h2 := (hmem _).mpr hr
    rw [Ideal.mem_comap, RingHom.comp_apply]
    rw [e] at h2 ⊢
    exact Ideal.mem_map_of_mem _ fun hn => h2 (hn.map _)
  · refine sup_le (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (hmem _).mpr (hu i)
    · rw [Ideal.IsPrime.radical_le_iff inferInstance]
      exact IsLocalRing.map_maximalIdeal_le _
end GlobalTheory.ZJ.FibreCoord
