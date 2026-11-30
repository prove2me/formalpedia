-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.EffLat.len_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:35:27.037172+00:00
-- url     : https://prove2.me/submissions/c056b1a3-5ecd-4b06-acea-1b14cd18b070

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_48.hex_7b.Def_Development_WeilBound_CoreStatements_FlagImmersions_PointsIntegralSectionSnoc
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_c9.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionRecursion
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617
import Theorems.hex_b5.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_sup_span_mul_9bb1c97ab66a
import Theorems.hex_ff.hex_78.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_localizedQuot_subsingleton_of_not_le_5e934b8b52e3
import Theorems.hex_42.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_minimalPrimes_sup_span_mul_4461e376663a
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul
import Theorems.hex_c7.hex_3d.Thm_PositivityTheory_HtPt_Gf_hom_of_eq
import Theorems.hex_18.hex_8a.Thm_PositivityTheory_HtPt_Gf_hom_sub
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal
import Theorems.hex_04.hex_a8.Thm_PositivityTheory_HtPt_Gf_mon_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.EffLat
open PositivityTheory.HtPt.Gf (hom_mul hom_add hom_mon hom_of_eq hom_sub aeval_mon mon_not_mem mem_mCoordIdeal mon)
open GroundTheory.Heights₂.Heights.NumbersDVR (length_localizedQuot_ne_top mem_minimalPrimes_sup_span_mul
  length_localizedQuot_sup_span_mul localizedQuot_subsingleton_of_not_le)
namespace GlobalTheory.CompanionTheory.Ar.Top.EffLat
theorem _root_.solution {A : Type*} [CommRing A] [IsNoetherianRing A] {P W : Ideal A} [hP : P.IsPrime]
    [hWp : W.IsPrime] {g h t r : A} (hg : g ∉ P) (ht : t ∉ W) (hrel : t * g - r * h ∈ P)
    (hW : W ∈ (P ⊔ Ideal.span {h}).minimalPrimes) :
    W ∈ (P ⊔ Ideal.span {g}).minimalPrimes ∧
      (Module.length (Localization.AtPrime W)
        (LocalizedModule W.primeCompl (A ⧸ (P ⊔ Ideal.span {h})))).toNat ≤
      (Module.length (Localization.AtPrime W)
        (LocalizedModule W.primeCompl (A ⧸ (P ⊔ Ideal.span {g})))).toNat := by
  have hPW : P ≤ W := le_sup_left.trans hW.1.2
  have htP : t ∉ P := fun h' => ht (hPW h')
  have hrP : r ∉ P := by
    intro hr
    have h1 : t * g ∈ P := by
      have := P.add_mem hrel (P.mul_mem_right h hr)
      rwa [sub_add_cancel] at this
    exact (hP.mem_or_mem h1).elim htP hg
  have hm := mem_minimalPrimes_sup_span_mul (P := P) (x := h) (y := r) hrP hW
  have heq : P ⊔ Ideal.span {h * r} = P ⊔ Ideal.span {t * g} := by
    apply le_antisymm
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have e : h * r = t * g - (t * g - r * h) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_left hrel)
    · refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have e : t * g = (t * g - r * h) + h * r := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hrel)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  rw [heq] at hm
  have htg : t * g ∈ W := hm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hgW : g ∈ W := (hWp.mem_or_mem htg).resolve_left ht
  have hWg : W ∈ (P ⊔ Ideal.span {g}).minimalPrimes := by
    refine ⟨⟨hWp, sup_le hPW ((Ideal.span_singleton_le_iff_mem _).mpr hgW)⟩, fun Q hQ hQW => ?_⟩
    refine hm.2 ⟨hQ.1, sup_le (le_sup_left.trans hQ.2)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩ hQW
    exact Q.mul_mem_left t (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  refine ⟨hWg, ?_⟩
  have e1 := length_localizedQuot_sup_span_mul P W (x := t) g htP
  have e2 := length_localizedQuot_sup_span_mul P W (x := r) h hrP
  have heq' : P ⊔ Ideal.span {r * h} = P ⊔ Ideal.span {t * g} := by rw [mul_comm r h, heq]
  rw [heq'] at e2
  have ht0 : Module.length (Localization.AtPrime W)
      (LocalizedModule W.primeCompl (A ⧸ (P ⊔ Ideal.span {t}))) = 0 := by
    have hnle : ¬ (P ⊔ Ideal.span {t}) ≤ W := fun h' =>
      ht (h' (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have := localizedQuot_subsingleton_of_not_le (P ⊔ Ideal.span {t}) W hnle
    exact Module.length_eq_zero_iff.mpr this
  rw [ht0, add_zero] at e1
  have hfin := length_localizedQuot_ne_top _ W hm
  rw [e1] at hfin e2
  refine ENat.toNat_le_toNat ?_ hfin
  rw [e2]
  exact le_self_add
end GlobalTheory.CompanionTheory.Ar.Top.EffLat
