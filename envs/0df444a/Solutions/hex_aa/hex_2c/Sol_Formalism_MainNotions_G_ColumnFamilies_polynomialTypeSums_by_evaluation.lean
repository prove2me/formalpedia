-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.polynomialTypeSums_by_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:04.60621+00:00
-- url     : https://prove2.me/submissions/2d258e38-a55c-4d7e-8717-3e24f6071084

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_37.hex_34.Thm_Formalism_MainNotions_G_ColumnFamilies_glOperatorsEmbedded_isGLRep
import Theorems.hex_c0.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_evalSpec_glOperators_intertwine
import Theorems.hex_0e.hex_9a.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_components_iff
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_79.hex_7b.Thm_Formalism_MainNotions_G_Joints_isGLRep_glOps
import Theorems.hex_c7.hex_d7.Thm_Formalism_MainNotions_G_Joints_isoDecomp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_81.hex_78.Thm_Formalism_MainNotions_LemmaBAlt_exists_Tev_ne
import Theorems.hex_d4.hex_2d.Thm_Formalism_MainNotions_LemmaBAlt_inter_iso
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : TypeSumsByEvaluation := by
  intro F _ _ N m k LL S e dcd hd1 hd2 pi x
  have he : Function.Injective e := fun a b h => by
    have := hd1 a
    rw [h, hd1] at this
    exact (Option.some.inj this).symm
  obtain ⟨prE, sysE⟩ := isoDecomp (glOpsE F LL S e) D (weight_condition_from_integral_form D) (glOperatorsEmbedded_isGLRep LL S e he)
  obtain ⟨prm, sysm⟩ := isoDecomp (glOps F m LL S) D (weight_condition_from_integral_form D) (isGLRep_glOps F (Fin N) LL m S)
  have hiso : ∀ y c z, z ∈ isoSub (glOpsE F LL S e) c →
      (Tev dcd y).toLinearMap z ∈ isoSub (glOps F m LL S) c :=
    fun y c z hz => inter_iso (glOpsE F LL S e) (glOps F m LL S) (Tev dcd y).toLinearMap
      (evalSpec_glOperators_intertwine LL S e dcd hd1 hd2 y) c z hz
  constructor
  · intro hx y
    have hle : (⨆ a ∈ pi, isoSub (glOpsE F LL S e) a) ≤
        (⨆ a ∈ pi, isoSub (glOps F m LL S) a).comap (Tev dcd y).toLinearMap :=
      iSup₂_le fun a ha z hz =>
        (le_iSup₂ (f := fun a (_ : a ∈ pi) => isoSub (glOps F m LL S) a) a ha) (hiso y a z hz)
    exact hle hx
  · intro h
    refine (mem_iSup_components_iff sysE pi x).2 fun a ha => ?_
    by_contra hne
    obtain ⟨y, hy⟩ := exists_Tev_ne e dcd hd2 _ hne
    apply hy
    have key : (Tev dcd y).toLinearMap (prE a x) = prm a ((Tev dcd y).toLinearMap x) := by
      obtain ⟨T, hTx⟩ := sysE.cover x
      have h2 : prm a ((Tev dcd y).toLinearMap x) =
          ∑ c ∈ T, prm a ((Tev dcd y).toLinearMap (prE c x)) := by
        conv_lhs => rw [hTx]
        rw [map_sum, map_sum]
      rw [h2]
      by_cases haT : a ∈ T
      · rw [Finset.sum_eq_single_of_mem a haT fun c _ hc => sysm.zero_on a c hc _ (hiso y c _ (sysE.mem c x))]
        exact (sysm.id_on a _ (hiso y a _ (sysE.mem a x))).symm
      · rw [sysE.zero_of_not_mem hTx haT, map_zero]
        exact (Finset.sum_eq_zero fun c hc =>
          sysm.zero_on a c (fun hh : c = a => haT (hh ▸ hc)) _ (hiso y c _ (sysE.mem c x))).symm
    have key' : Tev dcd y (prE a x) = prm a (Tev dcd y x) := key
    rw [key']
    exact (mem_iSup_components_iff sysm pi _).1 (h y) a ha
end Formalism.MainNotions.G.ColumnFamilies
