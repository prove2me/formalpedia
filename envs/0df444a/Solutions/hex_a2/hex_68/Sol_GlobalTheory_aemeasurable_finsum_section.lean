-- Prove2me | solution 1 for GlobalTheory.aemeasurable_finsum_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:06:47.449357+00:00
-- url     : https://prove2.me/submissions/d902582a-02ec-41c2-bb7b-b6f8025ea83d

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_ec.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_SacSuccAbove
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AemeasurableFinsumSection
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_SectionSum_sImg_indep_finite
import Theorems.hex_15.hex_d1.Thm_GlobalTheory_SectionSum_liftS_algebraMap
import Theorems.hex_32.hex_80.Thm_GlobalTheory_SectionSum_liftS_finite
import Theorems.hex_ca.hex_7f.Thm_GlobalTheory_SectionSum_exists_ae_cons
import Theorems.hex_a9.hex_e7.Thm_GlobalTheory_SectionSum_bijOn_restrict
import Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_T0_ratio_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open SectionSum MeasureTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (K : Type) [Field K] [Countable K] (sg : K →+* ℂ) (D N : ℕ), ∀ᵐ t ∂(MeasureTheory.Measure.pi fun _ : Fin D => (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℂ (Fin (N + 1)))).toSphere), ∀ p : MvPolynomial (Fin D × Fin (N + 1)) K, p ≠ 0 → MvPolynomial.eval₂ sg (fun q => (t q.1 : EuclideanSpace ℂ (Fin (N + 1))) q.2) p ≠ 0) → (∀ (K : Type) [Field K] [CharZero K] (σ : Type) [Fintype σ] (L : Type) [Field L] [Algebra (FractionRing (MvPolynomial σ K)) L] [FiniteDimensional (FractionRing (MvPolynomial σ K)) L] (sg : K →+* ℂ) (m : ℕ) (b : Fin m → L) (Nf : (Fin m → ℂ) → ℝ), Measurable Nf → ∃ Φ : (σ → ℂ) → ℝ, Measurable Φ ∧ ∀ t : σ → ℂ, (∀ p : MvPolynomial σ K, p ≠ 0 → MvPolynomial.eval₂ sg t p ≠ 0) → Φ t = ∑ᶠ P ∈ {P : L →+* ℂ | ∀ p : MvPolynomial σ K, P (algebraMap (FractionRing (MvPolynomial σ K)) L (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) p)) = MvPolynomial.eval₂ sg t p}, Nf (fun i => P (b i))) → (∀ (K Ω L : Type) [Field K] [Field Ω] [Algebra K Ω] [Field L] [Algebra K L] (D N : ℕ) (j₀ : Fin (N + 1)) (x : Fin N → Ω) (τ : TVar D N → L) (φ : Ω →ₐ[K] L), Algebra.trdeg K Ω = D → AlgebraicIndependent K τ → (∀ i : Fin D, τ (i.succ, j₀) + ∑ k, τ (i.succ, j₀.succAbove k) * φ (x k) = 0) → ∃! P : OmS Ω D N →+* L, (∀ a : Ω, P (algebraMap Ω (OmS Ω D N) a) = φ a) ∧ ∀ p, P (sImg j₀ x p) = τ p) → ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (Ω : ι → Type) [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)] (WT : Type) [AddCommGroup WT] (A : ι → Type) [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)] [∀ c, Algebra (𝓞 K) (A c)] (𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)) (d : Data K ι Ω WT A), ∀ c : ι, (⊤ : IntermediateField K (Ω c)).FG → Algebra.trdeg K (Ω c) = d.D → d.w (d.jc c) c ≠ 0 → (∃ J : Fin d.D → Fin d.N, LinearIndependent (Ω c) fun k => KaehlerDifferential.D K (Ω c) (d.x c (J k))) → ∀ (sg : K →+* ℂ) (m : ℕ) (a : Fin m → Ω c) (Nf : (Fin m → ℂ) → ℝ) (h : (Ω c →+* ℂ) → ℝ), Measurable Nf → (∀ P ∈ PT (Ω := Ω c) sg, h P = Nf (fun i => P (a i))) → AEMeasurable (fun t : Fin d.D → Metric.sphere (0 : EuclideanSpace ℂ (Fin (d.N + 1))) 1 => ∑ᶠ P ∈ d.ST c sg (fun i j => (t i : EuclideanSpace ℂ (Fin (d.N + 1))) j), h P) d.sphMeasure := by
  intro hgen hfib hext K _ _ ι _ Ω _ _ WT _ A _ _ _ _ 𝒜 d c hfg htr hw hJ sg m a Nf h hNf hh
  obtain ⟨hinj, hfin⟩ := sImg_indep_finite K (Ω c) d.D d.N (d.jc c) (d.x c) hfg htr hJ
  letI : Algebra (FractionRing (MvPolynomial (TVar d.D d.N) K)) (OmS (Ω c) d.D d.N) :=
    (liftS hinj).toAlgebra
  haveI := liftS_finite hinj hfin
  obtain ⟨Φ, hΦm, hΦ⟩ := hfib K (TVar d.D d.N) (OmS (Ω c) d.D d.N) sg m
    (fun i => algebraMap (Ω c) (OmS (Ω c) d.D d.N) (a i)) Nf hNf
  haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  obtain ⟨t₀, ht₀⟩ := exists_ae_cons _ (Measure.toSphere_ne_zero _) d.D _
    (hgen K sg (d.D + 1) d.N)
  let F : (Fin d.D → Metric.sphere (0 : EuclideanSpace ℂ (Fin (d.N + 1))) 1) →
      TVar d.D d.N → ℂ := fun t q =>
    ((Fin.cons t₀ t : Fin (d.D + 1) → Metric.sphere (0 : EuclideanSpace ℂ (Fin (d.N + 1))) 1) q.1 :
      EuclideanSpace ℂ (Fin (d.N + 1))) q.2
  have hF : Measurable F := by
    refine measurable_pi_lambda _ fun q => ?_
    obtain ⟨i, j⟩ := q
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [F, Fin.cons_zero]
      exact measurable_const
    · simp only [F, Fin.cons_succ]
      apply Continuous.measurable
      fun_prop
  refine ⟨fun t => Φ (F t), hΦm.comp hF, ?_⟩
  refine ht₀.mono fun t ht => ?_
  have hb := bijOn_restrict (K := K) (d.jc c) (d.x c) sg (F t) (fun Q hQ hrel => by
    letI : Algebra K ℂ := sg.toAlgebra
    let φ : Ω c →ₐ[K] ℂ := { Q with commutes' := fun r => DFunLike.congr_fun hQ r }
    refine hext K (Ω c) ℂ d.D d.N (d.jc c) (d.x c) (F t) φ htr ?_ hrel
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra h0
    exact ht p h0 hp)
  have hST : d.ST c sg (fun i j => (t i : EuclideanSpace ℂ (Fin (d.N + 1))) j) =
      {Q | Q ∈ PT (Ω := Ω c) sg ∧ ∀ i : Fin d.D, F t (i.succ, d.jc c) +
        ∑ k, F t (i.succ, (d.jc c).succAbove k) * Q (d.x c k) = 0} := by
    ext Q
    simp only [Data.ST, Set.mem_setOf_eq, F, Fin.cons_succ]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Fin.sum_univ_succAbove _ (d.jc c), ratio_self hw, map_one, mul_one]
    rfl
  show _ = Φ (F t)
  beta_reduce
  rw [hΦ (F t) ht, hST]
  symm
  have hset : {P : OmS (Ω c) d.D d.N →+* ℂ | ∀ p : MvPolynomial (TVar d.D d.N) K,
      P (algebraMap (FractionRing (MvPolynomial (TVar d.D d.N) K)) (OmS (Ω c) d.D d.N)
        (algebraMap (MvPolynomial (TVar d.D d.N) K) (FractionRing (MvPolynomial (TVar d.D d.N) K)) p))
        = MvPolynomial.eval₂ sg (F t) p} =
      {P | ∀ p : MvPolynomial (TVar d.D d.N) K,
        P (sHom (K := K) (d.jc c) (d.x c) p) = MvPolynomial.eval₂ sg (F t) p} := by
    ext P
    refine forall_congr' fun p => ?_
    rw [← liftS_algebraMap hinj p]
    rfl
  rw [hset]
  refine finsum_mem_eq_of_bijOn _ hb fun P hP => ?_
  rw [hh _ (hb.mapsTo hP).1]
  rfl
end GlobalTheory
