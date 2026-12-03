-- Prove2me | solution 1 for GlobalTheory.SectionLocal.exists_continuousOn_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:52:34.488793+00:00
-- url     : https://prove2.me/submissions/1425850a-6f68-474c-bf83-c52d8e60b5ca

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_c4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsLinearIndependentDIffTrdegAdjoinEq
import Definitions.hex_63.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AeEvalCircleMapNeZero
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AemeasurableFinsumSection
import Definitions.hex_1b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_AlgebraicIndependentFreeVar
import Definitions.hex_1e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IntegralAndRationalOfPolynomialGrowth
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ContDiffEvalFun
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsContinuousOnEmbeddings
import Theorems.hex_0e.hex_59.Thm_GlobalTheory_SectionLocal_exists_continuousOn_roots
import Theorems.hex_b4.hex_34.Thm_GlobalTheory_SectionLocal_exists_embeddings_of_roots
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_coe_sphereRotation
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.coe_sphereRotation
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open GlobalTheory
open GlobalTheory.SectionLocal
open Filter Topology
namespace GlobalTheory.SectionLocal
theorem _root_.solution (K : Type) [Field K] [CharZero K] (σ : Type) (L : Type)
    [Field L] [Algebra (FractionRing (MvPolynomial σ K)) L]
    [FiniteDimensional (FractionRing (MvPolynomial σ K)) L] (sg : K →+* ℂ)
    (G : Set (σ → ℂ))
    (hG : ∀ t ∈ G, ∀ p : MvPolynomial σ K, p ≠ 0 → MvPolynomial.eval₂ sg t p ≠ 0)
    (t₀ : σ → ℂ) (ht₀ : t₀ ∈ G) :
    ∃ U ∈ 𝓝 t₀, ∃ (n : ℕ) (Q : Fin n → (σ → ℂ) → (L →+* ℂ)),
      (∀ k a, ContinuousOn (fun t => Q k t a) (U ∩ G)) ∧
      ∀ t ∈ U ∩ G, Function.Injective (fun k => Q k t) ∧
        Set.range (fun k => Q k t) = {P : L →+* ℂ | ∀ p : MvPolynomial σ K,
          P (algebraMap (FractionRing (MvPolynomial σ K)) L
            (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p)) =
            MvPolynomial.eval₂ sg t p} := by
  classical
  set R := MvPolynomial σ K with hR
  set F := FractionRing R with hF
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective R F)
  let pb : PowerBasis F L := Field.powerBasisOfFiniteOfSeparable F L
  choose nu de hde hfr using fun z : F => IsFractionRing.div_surjective (A := R) z
  let ev : F → (σ → ℂ) → ℂ := fun f t =>
    MvPolynomial.eval₂ sg t (nu f) / MvPolynomial.eval₂ sg t (de f)
  have hpc : ∀ p : R, Continuous fun t : σ → ℂ => MvPolynomial.eval₂ sg t p := by
    intro p
    simp_rw [MvPolynomial.eval₂_eq_eval_map]
    exact MvPolynomial.continuous_eval _
  have hev : ∀ f, ∀ t ∈ G, ContinuousAt (ev f) t := fun f t ht =>
    (hpc _).continuousAt.div (hpc _).continuousAt (hG t ht _ (nonZeroDivisors.ne_zero (hde f)))
  let cf : (σ → ℂ) → Fin pb.dim → ℂ := fun t i => ev ((minpoly F pb.gen).coeff i) t
  have hcf : ∀ t ∈ G, ContinuousAt cf t := fun t ht => continuousAt_pi.2 fun i => hev _ t ht
  let p : Polynomial (MvPolynomial (Fin pb.dim) ℂ) :=
    Polynomial.X ^ pb.dim + ∑ i : Fin pb.dim, Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (i : ℕ)
  have hp : p.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hτ : ∀ t ∈ G, ∃ τ : F →+* ℂ, (∀ q : R, τ (algebraMap R F q) = MvPolynomial.eval₂ sg t q) ∧
      (∀ f, τ f = ev f t) ∧ p.map (MvPolynomial.eval (cf t)) = (minpoly F pb.gen).map τ := by
    intro t ht
    have hinj : Function.Injective (MvPolynomial.eval₂Hom sg t : R →+* ℂ) := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      by_contra h
      exact hG t ht q h hq
    have hτa : ∀ q : R, (IsFractionRing.lift hinj : F →+* ℂ) (algebraMap R F q) =
        MvPolynomial.eval₂ sg t q := fun q => IsFractionRing.lift_algebraMap hinj q
    have hτ : ∀ f, (IsFractionRing.lift hinj : F →+* ℂ) f = ev f t := by
      intro f
      conv_lhs => rw [← hfr f]
      rw [map_div₀, hτa, hτa]
    refine ⟨IsFractionRing.lift hinj, hτa, hτ, ?_⟩
    have hmon : (minpoly F pb.gen).Monic := minpoly.monic pb.isIntegral_gen
    conv_rhs => rw [hmon.as_sum, pb.natDegree_minpoly]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Finset.sum_range]
    simp [cf, hτ]
  obtain ⟨y, V, hV, hyc, hy⟩ := exists_continuousOn_roots p hp (cf t₀) (by
    obtain ⟨τ, -, -, h⟩ := hτ t₀ ht₀
    rw [h]
    exact Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F pb.gen))
  have key : ∀ t ∈ cf ⁻¹' V ∩ G, ∃ P : Fin p.natDegree → (L →+* ℂ),
      (∀ k, P k pb.gen = y k (cf t)) ∧ (∀ k f, P k (algebraMap F L f) = ev f t) ∧
      Set.range P = {P : L →+* ℂ | ∀ q : R, P (algebraMap F L (algebraMap R F q)) =
        MvPolynomial.eval₂ sg t q} := by
    intro t ht
    obtain ⟨τ, hτa, hτe, h⟩ := hτ t ht.2
    obtain ⟨P, hP, hPr⟩ := exists_embeddings_of_roots pb τ (fun k => y k (cf t))
      (by rw [← h]; exact (hy _ ht.1).2)
    refine ⟨P, hP, fun k f => ?_, ?_⟩
    · have hk : P k ∈ Set.range P := ⟨k, rfl⟩
      rw [hPr] at hk
      rw [← hτe]
      exact DFunLike.congr_fun hk f
    · rw [hPr]
      ext Q
      constructor
      · intro hQ q
        rw [← hτa]
        exact DFunLike.congr_fun hQ _
      · intro hQ
        apply IsFractionRing.ringHom_ext (A := R)
        intro q
        rw [hτa]
        exact hQ q
  have hU : cf ⁻¹' V ∈ 𝓝 t₀ := hcf t₀ ht₀ hV
  haveI : Nonempty (Fin p.natDegree → (L →+* ℂ)) :=
    ⟨(key t₀ ⟨mem_of_mem_nhds hU, ht₀⟩).choose⟩
  choose! P hP1 hP2 hP3 using key
  refine ⟨_, hU, p.natDegree, fun k t => P t k, fun k a => ?_, fun t ht => ⟨?_, hP3 t ht⟩⟩
  · have hc : ContinuousOn (fun t => ∑ l : Fin pb.dim,
        ev (pb.basis.repr a l) t * y k (cf t) ^ (l : ℕ)) (cf ⁻¹' V ∩ G) := by
      refine continuousOn_finsetSum _ fun l _ => ContinuousOn.mul
        (fun t ht => (hev _ t ht.2).continuousWithinAt) (ContinuousOn.pow ?_ _)
      exact (hyc k).comp (fun t ht => (hcf t ht.2).continuousWithinAt) fun t ht => ht.1
    refine hc.congr fun t ht => ?_
    show P t k a = _
    conv_lhs => rw [← pb.basis.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, pb.basis_eq_pow, map_pow, hP1 t ht, hP2 t ht]
  · intro k l hkl
    apply (hy _ ht.1).1
    show y k (cf t) = y l (cf t)
    rw [← hP1 t ht, ← hP1 t ht]
    exact DFunLike.congr_fun hkl _
end GlobalTheory.SectionLocal
