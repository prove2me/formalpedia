-- Prove2me | solution 1 for GlobalTheory.SplitKernel.kills_of_matV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:14.404124+00:00
-- url     : https://prove2.me/submissions/3ca06beb-73b5-4b8a-bc8d-02b8a4c408d5

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalModuleMatrixApplyPointsActionLaws
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SplitKernelFormalGroupOfRationalTorsion
import Theorems.hex_24.hex_ae.Thm_GlobalTheory_PlaceInt_MatAct_matV_laws
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_PlaceInt_evC_spec
import Theorems.hex_1a.hex_57.Thm_GlobalTheory_SplitKernel_kills_of_unit_mul
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_algHom_sub_constantCoeff_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.SplitKernel
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
theorem solution [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    (B : FB V d O) {n : ℕ} (mu mu' : Matrix (Fin n) (Fin n) O) (N M : ℕ) (hN : IsUnit (N : V))
    (hmu : mu' * mu = ((N * M : ℕ) : O) • (1 : Matrix (Fin n) (Fin n) O)) {S : Type} [CommRing S] [Algebra V S]
    (χ : PS V n d →ₐ[V] S) (h : ∀ b i, χ (matV B mu (fun j => pt V d j) b i) = 0) (b : Fin n) :
    ∃ ψ : PS V 1 d →ₐ[V] PS V n d, (∀ i, ψ (X (0, i)) = X (b, i)) ∧ (∀ f, evV ![pt V d b] f = ψ f) ∧
      ∀ i, χ (ψ (B.A.act (M : O) i)) = 0 := by
  have hp : ∀ (b : Fin n) i, constantCoeff (pt V (n := n) d b i) ∈ maximalIdeal V := fun b i => by simp [pt]
  obtain ⟨ψ, h1, h2⟩ := (evC_spec V (Fin 1 × Fin d) (Fin n × Fin d) Unit
    (fun p => (![pt V d b] : Fin 1 → Pt V n d) p.1 p.2) (fun p => by simpa using hp b p.2)).1
  refine ⟨ψ, fun i => h1 (0, i), h2, kills_of_unit_mul B N M hN (χ.comp ψ) fun i => ?_⟩
  obtain ⟨l1, l2, -, l4, -, -⟩ := MatAct.matV_laws V d O B n n mu' mu _ _ hp hp
  have l0 := (MatAct.matV_laws V d O B n n mu mu _ _ hp hp).1
  obtain ⟨-, -, -, -, l5, l6, -⟩ := MatAct.matV_laws V d O B n n mu' mu _ _ l0 l0
  obtain ⟨ρ, r1, r2⟩ := (evC_spec V (Fin n × Fin d) (Fin n × Fin d) Unit
    (fun p => matV B mu (fun j => pt V d j) p.1 p.2) (fun p => l0 p.1 p.2)).1
  have e := GlobalTheory.algHom_sub_constantCoeff_mem (χ.comp ρ) (K := ⊥)
    (fun p => by rw [AlgHom.comp_apply, r1, h]; exact zero_mem _) (matV B mu' (fun j => pt V d j) b i)
  rw [l6, map_zero, sub_zero, Ideal.mem_bot, AlgHom.comp_apply, ← r2] at e
  have e2 := l5 b i
  rw [← l2, hmu, l4] at e2
  rw [AlgHom.comp_apply, ← h2]
  exact (congrArg χ e2).symm.trans e
