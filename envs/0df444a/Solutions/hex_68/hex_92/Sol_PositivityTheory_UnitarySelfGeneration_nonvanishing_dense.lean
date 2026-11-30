-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.nonvanishing_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:20.251978+00:00
-- url     : https://prove2.me/submissions/00328013-d273-464b-937d-c73e5edd9771

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_d0.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNonvanishingDense
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_d2.hex_b8.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_NonvanishingDense
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_43.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiniteSeparatingModel_proof_59fe66e6e306
import Theorems.hex_b9.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NoetherProjection_proof_65b4dea3ff0d
import Theorems.hex_b1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_aeval_map_rat_f04c84b1428f
import Theorems.hex_88.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_proof_a3447d54936b
import Theorems.hex_37.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PolyNonvanishDense_proof_de87f7ac635d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6d.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_proof_9d77bb516c00
import Theorems.hex_67.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_proof_671503a58d50
import Theorems.hex_b7.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsLiftToZeros_proof_20ae74ee621a
import Theorems.hex_84.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsNear_proof_821536a8ed45
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace PositivityTheory.UnitarySelfGeneration
private theorem rootsLiftToZeros_statement : GroundTheory.Heights₂.Heights.HilbertSamuel.RootsLiftToZeros.Statement := by
  intro σ P e ℓ u G hint hdiv y t hG
  classical
  let ψ : Polynomial (MvPolynomial (Fin e) ℚ) →+* MvPolynomial σ ℚ ⧸ P :=
    (Ideal.Quotient.mk P).comp (Polynomial.eval₂RingHom (aeval ℓ).toRingHom u)
  let φ : Polynomial (MvPolynomial (Fin e) ℚ) →+* ℂ := Polynomial.eval₂RingHom (aeval y).toRingHom t
  letI : Algebra (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P) := ψ.toAlgebra
  have hψ : ∀ a, algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P) a =
      Ideal.Quotient.mk P (Polynomial.eval₂ (aeval ℓ).toRingHom u a) := fun a => rfl
  haveI : Algebra.IsIntegral (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P) := by
    constructor
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨p, hpm, hp⟩ := hint g
    refine ⟨p.map Polynomial.C, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P)).comp Polynomial.C =
        (Ideal.Quotient.mk P).comp (aeval ℓ).toRingHom := by
      refine RingHom.ext fun a => ?_
      rw [RingHom.comp_apply, hψ, Polynomial.eval₂_C]
      rfl
    rw [hc, ← Polynomial.hom_eval₂]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal (MvPolynomial σ ℚ ⧸ P)) (by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot, hψ] at ha
    obtain ⟨H, rfl⟩ := hdiv a (Ideal.Quotient.eq_zero_iff_mem.1 ha)
    simp only [RingHom.mem_ker, φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, mul_eq_zero]
    left
    exact hG)
  letI : Algebra (Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) ℂ :=
    (Ideal.Quotient.lift _ φ (fun a ha => by rw [hQc] at ha; exact ha)).toAlgebra
  haveI : IsDomain ((MvPolynomial σ ℚ ⧸ P) ⧸ Q) := Ideal.Quotient.isDomain Q
  haveI : Module.IsTorsionFree (Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) ((MvPolynomial σ ℚ ⧸ P) ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  haveI : Module.IsTorsionFree (Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) ℂ := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker] at hx
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hQc]
    exact hx
  haveI : Algebra.IsIntegral (Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) ((MvPolynomial σ ℚ ⧸ P) ⧸ Q) :=
    ⟨RingHom.IsIntegral.quotient _ Algebra.IsIntegral.isIntegral⟩
  haveI : Algebra.IsAlgebraic (Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) ((MvPolynomial σ ℚ ⧸ P) ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  let χ0 := IsAlgClosed.lift (M := ℂ) (R := Polynomial (MvPolynomial (Fin e) ℚ) ⧸
      Q.comap (algebraMap (Polynomial (MvPolynomial (Fin e) ℚ)) (MvPolynomial σ ℚ ⧸ P))) (S := (MvPolynomial σ ℚ ⧸ P) ⧸ Q)
  let χ : MvPolynomial σ ℚ →+* ℂ := (χ0 : (MvPolynomial σ ℚ ⧸ P) ⧸ Q →+* ℂ).comp
    ((Ideal.Quotient.mk Q).comp (Ideal.Quotient.mk P))
  have key : ∀ a, χ (Polynomial.eval₂ (aeval ℓ).toRingHom u a) = φ a := by
    intro a
    have h1 := χ0.commutes (Ideal.Quotient.mk _ a)
    exact h1
  have hχ : ∀ g, aeval (fun i => χ (X i)) g = χ g := by
    intro g
    have : (aeval (fun i => χ (X i))).toRingHom = χ :=
      MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun
        (Subsingleton.elim ((aeval (fun i => χ (X i))).toRingHom.comp C) (χ.comp C)) r) (fun i => by simp)
    exact RingHom.congr_fun this g
  refine ⟨fun i => χ (X i), ?_, ?_, ?_⟩
  · intro g hg
    rw [hχ]
    show χ0 (Ideal.Quotient.mk Q (Ideal.Quotient.mk P g)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero, map_zero]
  · funext j
    rw [hχ]
    have := key (Polynomial.C (X j))
    simpa [φ] using this
  · rw [hχ]
    have := key Polynomial.X
    simpa [φ] using this
end PositivityTheory.UnitarySelfGeneration
end

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : NonvanishingDense.Statement := by
  have hR : RatPrimeDense.Statement := RatPrimeDense.proof (FiniteSeparatingModel.proof NoetherProjection.proof rootsLiftToZeros_statement) RootsNear.proof RootsBounded.proof PolyNonvanishDense.proof
  revert hR
  intro hR
  intro K _ ι _ P d f hP hfP
  classical
  have hprime : P.IsPrime := hP.2.1.1
  have hhor : IsHorizontal P := hP.2.2.1
  letI : Algebra (MvPolynomial (Σ k, ι k) ℤ) (MvPolynomial (Σ k, ι k) ℚ) :=
    MvPolynomial.algebraMvPolynomial
  have halg : algebraMap (MvPolynomial (Σ k, ι k) ℤ) (MvPolynomial (Σ k, ι k) ℚ) =
      MvPolynomial.map (Int.castRingHom ℚ) := by
    rw [MvPolynomial.algebraMap_def]
    congr 1
  have hdisj : Disjoint ((Submonoid.map (C (σ := Σ k, ι k)) (nonZeroDivisors ℤ) : Submonoid _) : Set (MvPolynomial (Σ k, ι k) ℤ)) (P : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ hnP
    have : n ∈ Ideal.comap (C : ℤ →+* MvPolynomial (Σ k, ι k) ℤ) P := hnP
    rw [hhor, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hn this
  have hP'prime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.map (C (σ := Σ k, ι k)) (nonZeroDivisors ℤ)) (MvPolynomial (Σ k, ι k) ℚ) P hprime hdisj
  have hcomap := IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.map (C (σ := Σ k, ι k)) (nonZeroDivisors ℤ)) (MvPolynomial (Σ k, ι k) ℚ) hprime hdisj
  rw [halg] at hP'prime hcomap
  set P' := Ideal.map (MvPolynomial.map (Int.castRingHom ℚ)) P with hP'
  have hf' : MvPolynomial.map (Int.castRingHom ℚ) f ∉ P' := by
    intro h
    apply hfP
    rw [← hcomap]
    exact h
  have hzero : ∀ z : (Σ k, ι k) → ℂ, (∀ g ∈ P', aeval z g = 0) ↔ (∀ g ∈ P, eval z (MvPolynomial.map (Int.castRingHom ℂ) g) = 0) := by
    intro z
    constructor
    · intro h g hg
      rw [← NonvanishingDense.aeval_map_rat]
      exact h _ (Ideal.mem_map_of_mem _ hg)
    · intro h g hg
      have hle : P' ≤ RingHom.ker (aeval z : MvPolynomial (Σ k, ι k) ℚ →ₐ[ℚ] ℂ).toRingHom := by
        rw [hP', Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show aeval z (MvPolynomial.map (Int.castRingHom ℚ) a) = 0
        rw [NonvanishingDense.aeval_map_rat]
        exact h a ha
      exact hle hg
  have hO : IsOpen {w : (Σ k, ι k) → ℂ | ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0} := by
    simp only [Set.setOf_forall, Set.setOf_exists]
    exact isOpen_iInter_of_finite fun k => isOpen_iUnion fun i =>
      isOpen_ne_fun (continuous_apply _) continuous_const
  intro z hz
  have hzP' : ∀ g ∈ P', aeval z g = 0 := (hzero z).2 hz.2
  have hcl := hR (Σ k, ι k) P' (MvPolynomial.map (Int.castRingHom ℚ) f) hP'prime hf' hzP'
  refine closure_mono ?_ (hO.inter_closure ⟨hz.1, hcl⟩)
  rintro w ⟨hw1, hw2, hw3⟩
  refine ⟨⟨hw1, (hzero w).1 hw2⟩, ?_⟩
  rw [← NonvanishingDense.aeval_map_rat]
  exact hw3
end PositivityTheory.UnitarySelfGeneration
