-- Prove2me | solution 1 for P2M_GlobalTheory_RedFun___rE_557070dc85aa
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:01:13.284432+00:00
-- url     : https://prove2.me/submissions/58bf5f98-352e-45e3-9941-a8df058b7322

import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Definitions.hex_dc.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiagonalRingHomOfLetterwiseReductionsStatement
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFramesStatement
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrameOfTorsionInvariantsStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLetterBijectionStatement
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPresTensor
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModuleGeneratorReductionStatement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankAndKernelOfLetterImageTensorStatement
import Definitions.hex_39.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLiftsStatement
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstantStatement
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_7e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentWittTiltEqZeroOfResidueZeroStatement
import Definitions.hex_c7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelInverseFibreProductLatticesStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeQuotientsClosedSubQuotSumStatement
import Definitions.hex_05.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionCyclotomicEndoEqFrobeniusLaurentStatement
import Definitions.hex_ef.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionMapPi0Statement
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_21.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootsActFaithfullyLaurentStatement
import Mathlib
import Mathlib.Tactic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA) {k : Type} [Field k] [Algebra O k]
    {Rk : Type} [CommRing Rk] [Algebra k Rk] [Algebra O Rk] [IsScalarTower O k Rk] (ρ : RW →ₐ[O] Rk)
variable {E ρ}
theorem _root_.solution (hO : Function.Injective (algebraMap O LL)) {φ : Rk →ₐ[k] Rk} (hφ : ∀ w, φ (ρ w) = ρ (φR w))
    (c : LetA O n) : φ (rE E ρ (algebraMap (LetA O n) W.EE c)) =
      rE E ρ (algebraMap (LetA O n) W.EE (letφ W.φ₀ c))  := by
  obtain ⟨e, e₀, hspan, hje, hN⟩ := E.one_e
  have he0 : e₀ ≠ 0 := by
    intro h0
    obtain ⟨e', he', hT⟩ := W.one_line
    have h1 : (⊤ : Submodule O ↥W.one.L.T) = ⊥ := by
      rw [← hspan, h0]; simp
    have hmem : (⟨e', by rw [hT]; exact Submodule.mem_span_singleton_self e'⟩ : ↥W.one.L.T) ∈ (⊥ : Submodule O ↥W.one.L.T) := by
      rw [← h1]; trivial
    exact he' (congrArg Subtype.val (Submodule.mem_bot O |>.mp hmem))
  have hinj : Function.Injective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) := by
    intro c d hcd
    have h1 : (c - d) • e₀ = 0 := by
      have : c • e₀ = d • e₀ := hcd
      rw [sub_smul, this, sub_self]
    have h2 : (algebraMap O LL (c - d)) • (e₀ : W.one.V) = 0 := by
      have := congrArg Subtype.val h1
      rw [algebraMap_smul LL (c - d) (e₀ : W.one.V)]
      simpa using this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have := hO (h3.trans (map_zero _).symm)
      exact sub_eq_zero.mp this
    · exact absurd (Subtype.ext h3) he0
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) := by
    intro y
    have : y ∈ Submodule.span O {e₀} := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c, hc⟩
  have hC : ∀ x y : RW, x ⊗ₜ[O] e₀ = y ⊗ₜ[O] e₀ → x = y := by
    intro x y h
    let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton O ↥W.one.L.T e₀) ⟨hinj, hsurj⟩
    have h1 : ε.symm e₀ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact (one_smul O e₀).symm
    have h' := congrArg (LinearEquiv.lTensor RW ε.symm) h
    simp only [LinearEquiv.lTensor_tmul, h1] at h'
    have h'' := congrArg (TensorProduct.rid O RW) h'
    simpa using h''
  have hA : ∀ a : W.EE, E.jD W.one (a • e) = E.ioE a ⊗ₜ[O] e₀ := by
    intro a
    rw [E.jD_smul, hje, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hB : W.φD W.one e = e := by
    apply E.jD_inj W.one
    rw [E.jD_φ, hje]
    simp [TWmap]
  have hphi : ∀ a : W.EE, E.ioE (W.φE a) = φR (E.ioE a) := by
    intro a
    have h1 : E.jD W.one (W.φD W.one (a • e)) = TWmap φR W.one (E.jD W.one (a • e)) := E.jD_φ _ _
    rw [W.φD_smul, hB, hA, hA] at h1
    apply hC
    simpa [TWmap] using h1
  show φ (ρ (E.ioE (algebraMap (LetA O n) W.EE c))) = ρ (E.ioE (algebraMap (LetA O n) W.EE (letφ W.φ₀ c)))
  rw [hφ, ← W.φE_ext, hphi]



