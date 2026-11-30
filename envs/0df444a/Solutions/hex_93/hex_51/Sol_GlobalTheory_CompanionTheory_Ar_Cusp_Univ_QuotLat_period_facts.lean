-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat.period_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:16.784125+00:00
-- url     : https://prove2.me/submissions/6eff9794-4791-49b4-be9c-54860df9d510

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_14.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientLatticeByIsotropicSubmoduleStatement
import Definitions.hex_4e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmoduleStatement
import Definitions.hex_60.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentRealPeriodsBasisStatement
import Definitions.hex_f7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemSpanOfRealCombinationPeriodsStatement
import Definitions.hex_d5.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentComplexOfRealHermitianStatement
import Definitions.hex_bd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermitianOrthogonalProjectionStatement
import Definitions.hex_c9.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRealOrthogonalProjectionOfRealGramStatement
import Definitions.hex_7d.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPosDefFormOnQuotientStatement
import Definitions.hex_26.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsDescendedRingHomOnQuotientStatement
import Definitions.hex_cf.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeQuotientCompatStatement
import Definitions.hex_39.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructure
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_11.hex_cf.Thm_GlobalTheory_T_linearIndependent_complex_of_real_hermitian
import Theorems.hex_2e.hex_d7.Thm_GlobalTheory_T_linearIndependent_real_periods_basis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
theorem _root_.solution (R : RiemLat E g Λ) {I : Submodule (𝓞 E) Λ} {k n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (f : Fin k → Fin n) (hf : Function.Injective f)
    (hI : ∀ v, v ∈ I ↔ v ∈ Submodule.span ℤ (Set.range fun i => b (f i))) (hiso : IsIsoSub R.form I) :
    LinearIndependent ℂ fun i => R.P (b (f i)) := by
  have heI : ∀ i, b (f i) ∈ I := fun i => (hI _).2 (Submodule.subset_span ⟨i, rfl⟩)
  refine GlobalTheory.T.linearIndependent_complex_of_real_hermitian g k R.Hm R.pos _ ((GlobalTheory.T.linearIndependent_real_periods_basis E g Λ R n b).comp f hf) fun i j => ?_
  rw [R.im, hiso _ (heI i) _ (heI j)]; simp
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.QuotLat
