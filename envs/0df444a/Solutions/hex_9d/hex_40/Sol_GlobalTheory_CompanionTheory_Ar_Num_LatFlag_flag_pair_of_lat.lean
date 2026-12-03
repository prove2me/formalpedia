-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.flag_pair_of_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:36.670657+00:00
-- url     : https://prove2.me/submissions/5be3714b-01b3-423b-ad38-b45ccd040c5e

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_unitAt_mul
import Theorems.hex_f3.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_unitAt_pow
import Theorems.hex_ca.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_unitAt_algebraMap
import Theorems.hex_44.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_chart_point
import Theorems.hex_30.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_isUnit_natCast_of_ne
import Theorems.hex_34.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_exists_natCast_eq
import Theorems.hex_df.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_flag_sections
import Theorems.hex_16.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_vertical_of_local
import Theorems.hex_2a.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_exists_pow_mul_mem
import Theorems.hex_ea.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_isMultiHomog_map
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_mul_mem
import Theorems.hex_ab.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_pow_mul_mem
import Theorems.hex_95.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_unitAt_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_72.hex_f9.Thm_GlobalTheory_T_dedekind_constants_degree_one
import Theorems.hex_8e.hex_6d.Thm_GlobalTheory_T_localization_model_over_place
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ d : ℕ, IsArithVar (mCoordIdeal y) (d + 1) → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A], Function.Injective (algebraMap A Ω) → HasConstants ℤ A y → ∀ (p : ℕ), p.Prime → ∀ (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (ϖ : O), Irreducible ϖ → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (r : ℕ) (w : Module.Basis (Fin r) Ω E) (L L' : Lat ξ E) (Q : LocPair J ℤ (Fin r)), IsLatFlagPair y (overPrime ξ p) L L' w Q → (∀ q : Cpt ξ, q ∈ overPrime ξ p → ¬ InFibre ξ p q → L q = L' q) → ∃ (B B' : ChartBundle O (segreVec y) r E) (v v' : Module.Basis (Fin r) Ω E), (∀ c, segreVec y c ≠ 0 → ∀ z, (z ∈ B.lat c ↔ ∀ q : Cpt ξ, InChart ξ (segreVec y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → z ∈ L q) ∧ (z ∈ B'.lat c ↔ ∀ q : Cpt ξ, InChart ξ (segreVec y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → z ∈ L' q)) ∧ IsModelOver (pointIdeal O y) d ∧ SameGenericFibre ϖ B B' ∧ IsFlagPair ϖ y B B' v v' Q.x Q.x' (Q.map (Int.castRingHom O)).f (Q.map (Int.castRingHom O)).g := by
  intro X Ω _ ξ K _ _ J _ y hT d hd A _ _ _ _ hAinj hconst p hp m _ hpm O _ _ _ _ _ _ _ ϖ hϖ E _ _ r w L L' Q hQ hoff
  obtain ⟨hvb, hvb', hi⟩ := hQ
  choose e e' he he' hdeg hg0 hfg using hi
  have he0 : ∀ i, e i ≠ 0 := fun i => (he i).1
  have he0' : ∀ i, e' i ≠ 0 := fun i => (he' i).1
  obtain ⟨B, hBl, hBf⟩ := GlobalTheory.T.dedekind_constants_degree_one X Ω ξ K J y hT d hd A hAinj hconst p hp m hpm O E r w L hvb
  obtain ⟨B', hBl', hBf'⟩ := GlobalTheory.T.dedekind_constants_degree_one X Ω ξ K J y hT d hd A hAinj hconst p hp m hpm O E r w L' hvb'
  have hfr := hBf Q.x e he0 he
  have hfr' := hBf' Q.x' e' he0' he'
  obtain ⟨-, hmod, -⟩ := GlobalTheory.T.localization_model_over_place K J Ω y A hAinj hconst d hd m O
  have hT' : CoordTie ℤ ξ (segreVec y) := hT
  have hinj : Function.Injective (algebraMap A O) := by
    intro a b hab
    apply hAinj
    rw [IsScalarTower.algebraMap_apply A O Ω, IsScalarTower.algebraMap_apply A O Ω, hab]
  have hover : ∀ q : Cpt ξ, (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → q ∈ overPrime ξ p := by
    intro q hO p' hp' hne hF
    apply hF
    have := unitAt_algebraMap hO (isUnit_natCast_of_ne A m O p p' hp hp' hne hpm)
    rwa [map_natCast] at this
  have hnf : ∀ q : Cpt ξ, (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → unitAt ξ q (algebraMap O Ω ϖ) →
      ¬ InFibre ξ p q := by
    intro q hO hu hF
    apply hF
    obtain ⟨n, u, hu', hpu⟩ := exists_natCast_eq A m O hinj p hp ϖ hϖ
    have h1 := unitAt_mul (unitAt_algebraMap hO hu') (unitAt_pow hu n)
    rw [← map_pow, ← map_mul, ← hpu, map_natCast] at h1
    exact h1
  have hLL : ∀ q : Cpt ξ, (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → unitAt ξ q (algebraMap O Ω ϖ) → L q = L' q :=
    fun q hO hu => hoff q (hover q hO) (hnf q hO hu)
  let ue : Fin r → Ωˣ := fun i => Units.mk0 (e i) (he0 i)
  let ue' : Fin r → Ωˣ := fun i => Units.mk0 (e' i) (he0' i)
  let good : ((k : K) → J k) → Cpt ξ → Prop := fun c q => InChart ξ (segreVec y) c q ∧
    (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧ unitAt ξ q (algebraMap O Ω ϖ)
  have hpow : ∀ c, segreVec y c ≠ 0 → ∀ a : Ω, (∀ q, good c q → a ∈ regAt ξ q) →
      ∃ n : ℕ, algebraMap O Ω ϖ ^ n * a ∈ chartRing O (segreVec y) c := fun c hc a ha =>
    exists_pow_mul_mem X Ω ξ _ (segreVec y) A m O hT' c hc (hconst c hc) _ (Subalgebra.algebraMap_mem _ ϖ) a
      fun q hq hO hu => ha q ⟨hq, hO, hu⟩
  have hsame : SameGenericFibre ϖ B B' := by
    intro c hc
    have hϖc : algebraMap O Ω ϖ ∈ chartRing O (segreVec y) c := Subalgebra.algebraMap_mem _ ϖ
    constructor
    · intro z hz
      exact flag_sections X Ω ξ K J y O E r w ue' Q.x' B' L' c hc (good c) (algebraMap O Ω ϖ) hϖc hfr'
        (fun z hz q hq => (hBl' c hc z).1 hz q hq.1 hq.2.1)
        (fun q hq => hq.2.2.2.1) (fun q hq i => by simpa [ue'] using (he' i).2 q (hover q hq.2.1) c hq.1)
        (hpow c hc) z (fun q hq => by
          rw [← hLL q hq.2.1 hq.2.2]
          exact (hBl c hc z).1 hz q hq.1 hq.2.1)
    · intro z hz
      exact flag_sections X Ω ξ K J y O E r w ue Q.x B L c hc (good c) (algebraMap O Ω ϖ) hϖc hfr
        (fun z hz q hq => (hBl c hc z).1 hz q hq.1 hq.2.1)
        (fun q hq => hq.2.2.2.1) (fun q hq i => by simpa [ue] using (he i).2 q (hover q hq.2.1) c hq.1)
        (hpow c hc) z (fun q hq => by
          rw [hLL q hq.2.1 hq.2.2]
          exact (hBl' c hc z).1 hz q hq.1 hq.2.1)
  have hcoef : ∀ i j, (w.unitsSMul ue).repr ((w.unitsSMul ue') i) j =
      if i = j then e' i / e i else 0 := by
    intro i j
    rw [Module.Basis.repr_unitsSMul, Module.Basis.unitsSMul_apply]
    by_cases h : i = j
    · subst h
      simp [ue, ue', Units.smul_def, div_eq_mul_inv, mul_comm]
    · simp [ue, ue', Units.smul_def, h]
  have hev : ∀ (f : MvPolynomial (Σ k, J k) ℤ), aeval y (MvPolynomial.map (Int.castRingHom O) f) = aeval y f := by
    intro f
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  refine ⟨B, B', w.unitsSMul ue, w.unitsSMul ue', fun c hc z => ⟨hBl c hc z, hBl' c hc z⟩, hmod, hsame, ?_⟩
  refine ⟨hfr, hfr', fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hcoef, if_neg hij.ne]
  · obtain ⟨bf, bg, hbf, hbg, hb⟩ := hdeg i
    have hf0 : aeval y (Q.f i) ≠ 0 := by
      rw [hfg i]
      exact mul_ne_zero (div_ne_zero (he0' i) (he0 i)) (hg0 i)
    have hv := vertical_of_local K J Ω y O ϖ (MvPolynomial.map (Int.castRingHom O) (Q.f i))
      (MvPolynomial.map (Int.castRingHom O) (Q.g i)) bf bg (isMultiHomog_map _ hbf) (isMultiHomog_map _ hbg)
      (by rw [hev]; exact hf0) (by rw [hev]; exact hg0 i) ?_
    · rw [hb] at hv
      exact hv
    intro c hc P hP hϖP
    have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hc k (Finset.mem_univ k)
    obtain ⟨q, hq, hO, hu, hreg⟩ := chart_point X Ω ξ _ (segreVec y) A m O hT' c hc (hconst c hc) P hP
    have hϖu : unitAt ξ q (algebraMap O Ω ϖ) := hu ⟨_, Subalgebra.algebraMap_mem _ ϖ⟩ (hϖP _ rfl)
    have h1 := (he i).2 q (hover q hO) c hq
    have h2 := (he' i).2 q (hover q hO) c hq
    have hgr : (L.gr w i) q = (L'.gr w i) q := by
      unfold Lat.gr
      rw [hLL q hO hϖu]
    obtain ⟨Yx, hYx⟩ : ∃ Y : Ω, Y = ∏ k, y ⟨k, c k⟩ ^ Q.x i k := ⟨_, rfl⟩
    obtain ⟨Yx', hYx'⟩ : ∃ Y : Ω, Y = ∏ k, y ⟨k, c k⟩ ^ Q.x' i k := ⟨_, rfl⟩
    obtain ⟨Yf, hYf⟩ : ∃ Y : Ω, Y = ∏ k, y ⟨k, c k⟩ ^ bf k := ⟨_, rfl⟩
    obtain ⟨Yg, hYg⟩ : ∃ Y : Ω, Y = ∏ k, y ⟨k, c k⟩ ^ bg k := ⟨_, rfl⟩
    have hYx0 : Yx ≠ 0 := by
      rw [hYx]; exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyc k)
    have hYx0' : Yx' ≠ 0 := by
      rw [hYx']; exact Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hyc k)
    have hYf0 : Yf ≠ 0 := by
      rw [hYf]; exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hyc k)
    have hYY : Yx * Yg = Yx' * Yf := by
      rw [hYx, hYx', hYf, hYg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hk : (bf k : ℤ) - bg k = Q.x i k - Q.x' i k := congrFun hb k
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hyc k), ← zpow_add₀ (hyc k)]
      congr 1
      omega
    rw [← hYx, smul_eq_mul] at h1
    rw [← hYx', smul_eq_mul] at h2
    rw [h1, h2] at hgr
    have hα : Yx * e i ≠ 0 := mul_ne_zero hYx0 (he0 i)
    have hβ : Yx' * e' i ≠ 0 := mul_ne_zero hYx0' (he0' i)
    have hβm : Yx' * e' i ∈ Submodule.span (regAt ξ q) {Yx * e i} := by
      rw [hgr]; exact Submodule.mem_span_singleton_self _
    have hαm : Yx * e i ∈ Submodule.span (regAt ξ q) {Yx' * e' i} := by
      rw [← hgr]; exact Submodule.mem_span_singleton_self _
    obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 hβm
    obtain ⟨ρ', hρ'⟩ := Submodule.mem_span_singleton.1 hαm
    have hρ1 : (ρ : Ω) = (Yx' * e' i) / (Yx * e i) := by
      rw [eq_div_iff hα]; exact hρ
    have hρ2 : (ρ' : Ω) = ((Yx' * e' i) / (Yx * e i))⁻¹ := by
      rw [inv_div, eq_div_iff hβ]; exact hρ'
    obtain ⟨s1, hs1, hm1⟩ := hreg _ (hρ1 ▸ ρ.2)
    obtain ⟨s2, hs2, hm2⟩ := hreg _ (hρ2 ▸ ρ'.2)
    refine ⟨s1, ⟨_, hm1⟩, hs1, fun ht => ?_, ?_⟩
    · have hmul : s1 * s2 = (⟨_, hm1⟩ : chartRing O (segreVec y) c) * ⟨_, hm2⟩ := by
        apply Subtype.ext
        show (s1 : Ω) * s2 = _ * _
        rw [mul_mul_mul_comm, mul_inv_cancel₀ (div_ne_zero hβ hα), mul_one]
      have := P.mul_mem_right (⟨_, hm2⟩ : chartRing O (segreVec y) c) ht
      rw [← hmul] at this
      exact (hP.mem_or_mem this).elim hs1 hs2
    · show (s1 : Ω) * _ = (s1 : Ω) * _ * _
      rw [hev, hev, hfg i, ← hYg, ← hYf]
      have hYg' : Yg = Yx' * Yf / Yx := by
        rw [eq_div_iff hYx0]; linear_combination hYY
      have hei := he0 i
      rw [hYg']
      field_simp
  · simp only [hcoef, if_true]
    show aeval y (MvPolynomial.map (Int.castRingHom O) (Q.f i)) = _ * aeval y (MvPolynomial.map (Int.castRingHom O) (Q.g i))
    rw [hev, hev, hfg i]
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
