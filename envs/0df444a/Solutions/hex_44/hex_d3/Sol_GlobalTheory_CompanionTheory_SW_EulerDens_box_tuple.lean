-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerDens.box_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:23:38.080168+00:00
-- url     : https://prove2.me/submissions/5bd0c11d-756f-4467-8ba5-e3fab6745c6d

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
import Theorems.hex_f3.hex_af.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_map_qF
import Theorems.hex_fc.hex_65.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_sA_cpt_open
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_qF_cont
import Theorems.hex_78.hex_2f.Thm_GlobalTheory_T_finite_adele_haar_eq_product_local_measures
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCf
namespace GlobalTheory.CompanionTheory.SW.EulerDens
theorem _root_.solution (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {d : ℕ} (b : Module.Basis (Fin d) F E)
    (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)) (hlam : ∀ v, IsStdV v (lam v))
    (lf : Measure (Af F)) (hlf : lf.IsAddHaarMeasure)
    (hlf1 : lf {x | ∀ v, x v ∈ v.adicCompletionIntegers F} = 1) {a : ℕ} (ha : 0 < a)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (V : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) (hV : ∀ v, IsOpen (V v))
    (hun : ∀ v, v ∉ S → ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X ∈ sA b v a ↔ X ∈ latV b v)
    (hint : ∀ v, v ∉ S → ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X ∈ latV b v →
      qF (Fv F v) σ J X ∈ v.adicCompletionIntegers F) :
    coordW (Af F) b lf 1 M {X | (∀ v, projV v X ∈ sA b v a) ∧ qF (Af F) σ J X ∈ box S V} =
      ∏ v ∈ S, coordW (Fv F v) b (lam v) 1 M (sA b v a ∩ {X | qF (Fv F v) σ J X ∈ V v}) := by
  haveI : FiniteDimensional F E := Module.Finite.of_basis b
  have hq : ∀ (X : Fin 1 → Fin M → Af F ⊗[F] E) v, (qF (Af F) σ J X) v = qF (Fv F v) σ J (projV v X) :=
    fun X v => map_qF σ J (evalV F v) X
  have hmeas : ∀ v, MeasurableSet (sA (M := M) b v a ∩ {X | qF (Fv F v) σ J X ∈ V v}) := fun v => by
    obtain ⟨-, -, -, -, -, -, -, hB, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hcm (Fv F v)
    haveI := hB 1 M
    exact ((sA_cpt_open σ hcm b v ha).2.inter ((hV v).preimage (qF_cont σ hcm J v))).measurableSet
  rw [← GlobalTheory.T.finite_adele_haar_eq_product_local_measures F E σ hcm d b lam hlam lf hlf hlf1 1 M S _ hmeas]
  congr 1
  ext X
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => ⟨h1 v, ?_⟩, fun v hv => (hun v hv _).1 (h1 v)⟩
    show qF (Fv F v) σ J (projV v X) ∈ V v
    rw [← hq]
    exact h2 v hv
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hv : v ∈ S
      · exact (h1 v hv).1
      · exact (hun v hv _).2 (h2 v hv)
    · rw [hq]
      exact (h1 v hv).2
    · rw [hq]
      exact hint v hv _ (h2 v hv)
end GlobalTheory.CompanionTheory.SW.EulerDens
