-- Prove2me | solution 1 for GlobalTheory.GaugeEx.TsProd.twoStep_isProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:54.86724+00:00
-- url     : https://prove2.me/submissions/fadf1f71-de83-4008-b5e1-0c28f705fe35

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSectionStatement
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_d4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaChangeSetsOutsideFiniteSetStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactorsStatement
import Definitions.hex_36.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMulStatement
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegralOrthogonalComplementPairStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentsAdelicUnitaryElementStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureIsRestrictedProductLocal
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_GaugeEx_TsProd_measurableSet_latV
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_GaugeEx_TsProd_isProd_of_large
import Theorems.hex_6c.hex_cf.Thm_GlobalTheory_GaugeEx_TsProd_measurableSet_cyl
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_GaugeEx_TsProd_exists_sec
import Theorems.hex_3a.hex_91.Thm_GlobalTheory_GaugeEx_TsProd_good_ae
import Theorems.hex_d5.hex_c1.Thm_GlobalTheory_GaugeEx_TsProd_mass_mul
import Theorems.hex_08.hex_28.Thm_GlobalTheory_GaugeEx_TsProd_adelic_orbit
import Theorems.hex_39.hex_81.Thm_GlobalTheory_GaugeEx_TsProd_inner_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_0d.hex_b4.Thm_Formalism_HN_Rerealization_inner_eq
import Theorems.hex_df.hex_5e.Thm_Formalism_LFunctionChainParameters_characterSumData_inner_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_GaugeEx_nice_ainf_fv
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_T_measurableEmbedding_adelicTuple_localComponents
import Theorems.hex_75.hex_07.Thm_GlobalTheory_T_tailProd_mul_of_lattice_mass_mul
import Theorems.hex_af.hex_f3.Thm_GlobalTheory_T_twoStep_pair_measure_finite_on_compacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TsProd
namespace GlobalTheory.GaugeEx.TsProd
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (M : ℕ) (J : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (x : Fin 1 → Fin (M + 1) → E) (a : F) (B : Matrix (Fin (M + 1)) (Fin M) E) (J' : Matrix (Fin M) (Fin M) E) (ν : Measure (Fin 1 → Fin (M + 1) → AF F ⊗[F] E)) (mi : Measure (Fin 1 → Fin (M + 1) → Ainf F ⊗[F] E)) (mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E)) (ν' : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) (mi' : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (mv' : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (N : Measure (Fin 2 → Fin (M + 1) → AF F ⊗[F] E)) (Ni : Measure (Fin 2 → Fin (M + 1) → Ainf F ⊗[F] E)) (Nv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 2 → Fin (M + 1) → Fv F v ⊗[F] E)), StepData σ J x a B J' → IsProd b ν mi mv → IsProd b ν' mi' mv' → OnOrbit (Ainf F) σ J x mi → (∀ v, OnOrbit (Fv F v) σ J x (mv v)) → IsInvTup (Ainf F) σ J' mi' → (∀ v, IsInvTup (Fv F v) σ J' (mv' v)) → TwoStep (Ainf F) σ J x B mi mi' Ni → (∀ v, TwoStep (Fv F v) σ J x B (mv v) (mv' v) (Nv v)) → TwoStep (AF F) σ J x B ν ν' N → IsProd b N Ni Nv := by
  intro F E _ _ _ _ _ σ hCM d b M J x a B J' ν mi mv ν' mi' mv' N Ni Nv hS hν hν' hoi hov hii hiv
    hNi hNv hN
  have hfin := Filter.eventually_cofinite.1 (good_ae b hCM hS)
  have hg : ∀ v ∉ hfin.toFinset, ∀ (y : Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E) (g : HA (Fv F v) σ J),
      g • ratTup (F := F) (Fv F v) x = y → y ∈ latV b v →
      mv' v {y' | pairOf (Fv F v) σ J B y g y' ∈ latV b v} = mv' v (latV b v) := by
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hv
    exact hv _ (hiv v)
  obtain ⟨hsum, htail⟩ := GlobalTheory.T.tailProd_mul_of_lattice_mass_mul F E d b _ _ _ _ _ _ mi mv mi' mv' Nv hfin.toFinset hν.1 hν'.1
    (fun v hv => mass_mul b (hov v) (hNv v) (hg v hv))
  have hnice := nice_ainf_fv F
  refine isProd_of_large b σ N Ni Nv hfin.toFinset
    ⟨GlobalTheory.T.twoStep_pair_measure_finite_on_compacts F E σ hCM (Ainf F) hnice.1 M J x a B J' mi mi' Ni hS hoi hν.1.1 hν'.1.1 hii hNi,
     fun v => GlobalTheory.T.twoStep_pair_measure_finite_on_compacts F E σ hCM (Fv F v) (hnice.2 v) M J x a B J' (mv v) (mv' v) (Nv v) hS (hov v)
      (hν.1.2.1 v) (hν'.1.2.1 v) (hiv v) (hNv v), hsum⟩ fun S hSS fi fv hfi hfv => ?_
  obtain ⟨-, s, hs, -⟩ := exists_sec (σ := σ) (J := J) (B := B) (AF F) x
  obtain ⟨-, si, hsi, hsi'⟩ := exists_sec (σ := σ) (J := J) (B := B) (Ainf F) x
  choose sv hsv hsv' using fun v : HeightOneSpectrum (𝓞 F) =>
    (exists_sec (σ := σ) (J := J) (B := B) (Fv F v) x).2
  have hG := GlobalTheory.T.measurableEmbedding_adelicTuple_localComponents F E d b 2 (M + 1)
  have hG1 := GlobalTheory.T.measurableEmbedding_adelicTuple_localComponents F E d b 1 (M + 1)
  have hc2 := measurableSet_cyl b S _ fun v => measurableSet_latV b σ v 2 (M + 1)
  have hc1 := measurableSet_cyl b S _ fun v => measurableSet_latV b σ v 1 (M + 1)
  have hFi := hsi' mi' hν'.1.1 fi hfi
  have hFv := fun v => hsv' v (mv' v) (hν'.1.2.1 v) (fv v) (hfv v)
  have hm : Measurable fun X : Fin 2 → Fin (M + 1) → AF F ⊗[F] E =>
      fi (projInf X) * ∏ v ∈ S, fv v (projV v (projFin X)) :=
    (hfi.comp hG.2.2.1.measurable).mul
      (Finset.measurable_prod _ fun v _ => (hfv v).comp (hG.2.2.2 v).measurable)
  rw [← lintegral_indicator hc2, hN _ (hm.indicator hc2) s hs, hNi fi hfi si hsi,
    Finset.prod_congr rfl fun v _ => hNv v (fv v) (hfv v) (sv v) (hsv v), htail S hSS, ← mul_assoc,
    ← hν.2 S _ _ hFi hFv, ← lintegral_indicator hc1, ← lintegral_mul_const' (tailProd b mv' S) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [adelic_orbit b hCM hS hν hoi hov] with y hy
  exact inner_eq b hCM hS hν' hii hiv S (fun v hv => hg v fun h => hv (hSS h)) fi fv hfi hfv hsi hsv
    y (s y) (hs y hy)
end GlobalTheory.GaugeEx.TsProd
