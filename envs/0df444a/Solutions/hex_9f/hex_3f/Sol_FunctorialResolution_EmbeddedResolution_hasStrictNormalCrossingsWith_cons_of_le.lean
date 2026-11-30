-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.hasStrictNormalCrossingsWith_cons_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:28:47.804319+00:00
-- url     : https://prove2.me/submissions/651a4e41-99df-4bed-895b-0540b5192eec

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AdaptedParameters
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_88.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderAtGenericPoint
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_37.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsAddHypersurface
import Theorems.hex_f8.hex_fe.Thm_FunctorialResolution_EmbeddedResolution_span_image_update_sum_eq
import Theorems.hex_67.hex_7a.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_span_image_map_of_le
import Theorems.hex_7c.hex_e8.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleCharts_of_inStrictNormalCrossingPosition_cons
import Theorems.hex_82.hex_a2.Thm_FunctorialResolution_EmbeddedResolution_exists_coord_eq_sum_coeff_not_mem_of_le
import Theorems.hex_6c.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_update_coord
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_7d.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ideal_eq_span_coord
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_db.hex_22.Thm_FunctorialResolution_EmbeddedResolution_hasStrictNormalCrossingsWith_of_forall_exists_etaleChart
import Theorems.hex_e3.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_primeIdealOf
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_5a.hex_18.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_coordIdeal_of_ideal_eq_span
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem ideal_eq_span_coord_of_restrictIdeal_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : EtaleChart p U m) (I : X.IdealSheafData) (j : Fin m)
    (h : restrictIdeal I U = c.coordIdeal {j}) :
    I.ideal ⟨U, hU⟩ = Ideal.span ({c.coord j} : Set Γ(X, U)) := by
  rw [c.ideal_eq_span_coord hU I {j} h, Finset.coe_singleton, Set.image_singleton]
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z H : X.IdealSheafData)
    (N : List X.IdealSheafData) (hN : InStrictNormalCrossingPosition p (H :: N)) (hZ : HasStrictNormalCrossingsWith p Z N)
    (hHZ : H ≤ Z) : HasStrictNormalCrossingsWith p Z (H :: N) := by
  refine hasStrictNormalCrossingsWith_of_forall_exists_etaleChart ?_
  intro x hx
  obtain ⟨U, hU, hxU, m, c, lab, S, m', c', j0, lab', hZU, hHU, hlab, hlabinj, hlab', hj0⟩ :=
    exists_etaleCharts_of_inStrictNormalCrossingPosition_cons p Z H N hN hZ hHZ x hx
  obtain ⟨a, ha, j, hjS, hajP, hjlab⟩ :=
    exists_coord_eq_sum_coeff_not_mem_of_le p hU hxU c lab S c' j0 lab' Z H N hx hlab hZU hHU hlab' hj0 hHZ
  have hZideal : Z.ideal ⟨U, hU⟩ = Ideal.span (c.coord '' (S : Set (Fin m))) :=
    c.ideal_eq_span_coord hU Z S hZU
  have hHideal : H.ideal ⟨U, hU⟩ = Ideal.span ({c'.coord j0} : Set Γ(X, U)) :=
    ideal_eq_span_coord_of_restrictIdeal_eq hU c' H j0 hHU
  have hcP : ∀ i ∈ S, c.coord i ∈ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal := by
    intro i hi
    refine ideal_le_primeIdealOf Z hU hxU hx ?_
    rw [hZideal]
    exact Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
  obtain ⟨V, hV, hVU, hxV, c2, hc2ne, hc2j, hc2unit⟩ :=
    exists_etaleChart_update_coord p hU c hxU S a j hjS hcP hajP
  have hcoordfun : c2.coord = Function.update
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord i)) j
      (∑ i ∈ S, (X.presheaf.map (homOfLE hVU).op).hom (a i) *
        (X.presheaf.map (homOfLE hVU).op).hom (c.coord i)) := by
    funext i
    by_cases hij : i = j
    · rw [Function.update_apply, if_pos hij, hij, hc2j, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_mul _ _ _
    · rw [Function.update_apply, if_neg hij]
      exact hc2ne i hij
  have hupd : Ideal.span (c2.coord '' (S : Set (Fin m)))
      = Ideal.span ((fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord i)) ''
        (S : Set (Fin m))) := by
    rw [hcoordfun]
    exact span_image_update_sum_eq
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (c.coord i)) S
      (fun i : Fin m => (X.presheaf.map (homOfLE hVU).op).hom (a i)) j hjS hc2unit
  have hZVspan : Z.ideal ⟨V, hV⟩ = Ideal.span (c2.coord '' (S : Set (Fin m))) := by
    rw [hupd, ideal_eq_span_image_map_of_le Z hU hV hVU (c.coord '' (S : Set (Fin m))) hZideal,
      Set.image_image]
  have hZVcoord : restrictIdeal Z V = c2.coordIdeal S :=
    restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV c2 Z S hZVspan
  have hHVspan : H.ideal ⟨V, hV⟩
      = Ideal.span (c2.coord '' ((({j} : Finset (Fin m))) : Set (Fin m))) := by
    rw [Finset.coe_singleton, Set.image_singleton,
      ideal_eq_span_image_map_of_le H hU hV hVU ({c'.coord j0} : Set Γ(X, U)) hHideal,
      Set.image_singleton, ha, ← hc2j]
  have hHVcoord : restrictIdeal H V = c2.coordIdeal {j} :=
    restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV c2 H {j} hHVspan
  have hNVcoord : ∀ (i : ℕ) (hi : i < N.length) (t : Fin m), lab i = some t →
      restrictIdeal (N[i]'hi) V = c2.coordIdeal {t} := by
    intro i hi t hlt
    have htj : t ≠ j := by
      intro hcon
      exact hjlab i hi (by rw [hlt, hcon])
    have hUeq : restrictIdeal (N[i]'hi) U = c.coordIdeal {t} := (hlab i hi).2 t hlt
    have hideal : (N[i]'hi).ideal ⟨U, hU⟩ = Ideal.span ({c.coord t} : Set Γ(X, U)) :=
      ideal_eq_span_coord_of_restrictIdeal_eq hU c (N[i]'hi) t hUeq
    have hspanV : (N[i]'hi).ideal ⟨V, hV⟩
        = Ideal.span (c2.coord '' ((({t} : Finset (Fin m))) : Set (Fin m))) := by
      rw [Finset.coe_singleton, Set.image_singleton, hc2ne t htj,
        ideal_eq_span_image_map_of_le (N[i]'hi) hU hV hVU ({c.coord t} : Set Γ(X, U)) hideal,
        Set.image_singleton]
    exact restrictIdeal_eq_coordIdeal_of_ideal_eq_span hV c2 (N[i]'hi) {t} hspanV
  have hNVtop : ∀ (i : ℕ) (hi : i < N.length), lab i = none →
      restrictIdeal (N[i]'hi) V = ⊤ := by
    intro i hi hn
    exact restrictIdeal_eq_top_of_le (N[i]'hi) hVU ((hlab i hi).1 hn)
  obtain ⟨relab, hnl0, hnls⟩ :
      ∃ nl : ℕ → Option (Fin m), nl 0 = some j ∧ ∀ i : ℕ, nl (i + 1) = lab i :=
    ⟨fun i => if i = 0 then some j else lab (i - 1), by simp, fun i => by simp⟩
  refine ⟨V, hxV, m, c2, relab, S, ?_, ?_, ?_, hZVcoord⟩
  · intro i hi i' hi' t h1 h2
    rcases i with _ | i1
    · rcases i' with _ | i1'
      · rfl
      · exfalso
        rw [hnl0] at h1
        rw [hnls i1'] at h2
        have hb : i1' < N.length := by
          simp only [List.length_cons] at hi'
          omega
        exact hjlab i1' hb (h2.trans h1.symm)
    · rcases i' with _ | i1'
      · exfalso
        rw [hnl0] at h2
        rw [hnls i1] at h1
        have hb : i1 < N.length := by
          simp only [List.length_cons] at hi
          omega
        exact hjlab i1 hb (h1.trans h2.symm)
      · rw [hnls i1] at h1
        rw [hnls i1'] at h2
        have hb1 : i1 < N.length := by
          simp only [List.length_cons] at hi
          omega
        have hb2 : i1' < N.length := by
          simp only [List.length_cons] at hi'
          omega
        have hee := hlabinj i1 i1' hb1 hb2 t h1 h2
        omega
  · intro i hi hn
    rcases i with _ | i1
    · rw [hnl0] at hn
      exact absurd hn (Option.some_ne_none j)
    · rw [hnls i1] at hn
      have hb : i1 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact hNVtop i1 hb hn
  · intro i hi t hs
    rcases i with _ | i1
    · rw [hnl0] at hs
      have htj : t = j := (Option.some.inj hs).symm
      subst htj
      exact hHVcoord
    · rw [hnls i1] at hs
      have hb : i1 < N.length := by
        simp only [List.length_cons] at hi
        omega
      exact hNVcoord i1 hb t hs
end FunctorialResolution.EmbeddedResolution
