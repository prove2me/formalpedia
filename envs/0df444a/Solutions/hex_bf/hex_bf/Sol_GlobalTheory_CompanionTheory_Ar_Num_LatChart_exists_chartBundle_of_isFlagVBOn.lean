-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_chartBundle_of_isFlagVBOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:25:08.036653+00:00
-- url     : https://prove2.me/submissions/7e1886c2-9dbf-48bc-831d-06ad8d5cc1a2

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_mem_of_forall_regAt
import Theorems.hex_42.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_pow_smul_sec
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_mem_sec
import Theorems.hex_68.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_frames
import Theorems.hex_b2.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_repr_eq_zero_of_mem
import Theorems.hex_a1.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_sub_repr_mem
import Theorems.hex_2d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_frameOpen_of_flag
import Theorems.hex_d1.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_lift
import Theorems.hex_a3.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chartRing_le_regAt
import Theorems.hex_29.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chart_prime
import Theorems.hex_88.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chart_frac
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chart_basic
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chartPts_subset_overPrime
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_f6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_smul_sec
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_a3.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_sec
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ d : ℕ, IsArithVar (mCoordIdeal y) (d + 1) → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsDedekindDomain A] [Module.Finite ℤ A], Function.Injective (algebraMap A Ω) → HasConstants ℤ A y → ∀ (p : ℕ), p.Prime → ∀ (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (E : Type) [AddCommGroup E] [Module Ω E] (r : ℕ) (w : Module.Basis (Fin r) Ω E) (L : Lat ξ E), L.IsFlagVBOn (overPrime ξ p) w → ∃ B : ChartBundle O (segreVec y) r E, (∀ c, segreVec y c ≠ 0 → ∀ v, v ∈ B.lat c ↔ ∀ q : Cpt ξ, InChart ξ (segreVec y) c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → v ∈ L q) ∧ ∀ (x : Fin r → K → ℤ) (e : Fin r → Ω) (he : ∀ i, e i ≠ 0), (∀ i, (L.gr w i).IsDegOn (overPrime ξ p) y (x i) (e i)) → IsFlagFrame y B (w.unitsSMul fun i => Units.mk0 (e i) (he i)) x := by
  intro X Ω _ ξ K _ _ J _ y hT' d _ A _ _ _ _ hinj hC p hp m _ hpm O _ _ _ _ _ _ _ E _ _ r w L hfl
  have hT : CoordTie ℤ ξ (segreVec y) := hT'
  have hsub : ∀ c, chartPts ξ O (segreVec y) c ⊆ overPrime ξ p := fun c =>
    chartPts_subset_overPrime m hp hpm
  have hflc : ∀ c, ∀ q ∈ chartPts ξ O (segreVec y) c, ∃ V : X.Opens, q.1 ∈ V ∧ ∃ b : Fin r → E,
      (∀ j, flagStep Ω b j = flagStep Ω w j) ∧
        ∀ q' ∈ chartPts ξ O (segreVec y) c, q'.1 ∈ V → L.IsFrameAt b q' := by
    intro c q hq
    obtain ⟨U, hU, b, hst, hfr⟩ := hfl q (hsub c hq)
    exact ⟨U, hU, b, hst, fun q' hq' => hfr q' (hsub c hq')⟩
  have hle : ∀ c, ∀ q ∈ chartPts ξ O (segreVec y) c, (chartRing O (segreVec y) c).toSubring ≤ regAt ξ q :=
    fun c q hq => chartRing_le_regAt hq
  have hprime : ∀ c, segreVec y c ≠ 0 → ∀ P : Ideal (chartRing O (segreVec y) c).toSubring, P.IsPrime →
      ∃ q ∈ chartPts ξ O (segreVec y) c, ∀ s : (chartRing O (segreVec y) c).toSubring,
        s ∉ P ↔ unitAt ξ q (s : Ω) := fun c hc => chart_prime m hT hC hc
  have hfrac : ∀ c, segreVec y c ≠ 0 → ∀ q ∈ chartPts ξ O (segreVec y) c, ∀ a ∈ regAt ξ q,
      ∃ s ∈ (chartRing O (segreVec y) c).toSubring, unitAt ξ q s ∧
        s * a ∈ (chartRing O (segreVec y) c).toSubring :=
    fun c hc q hq a ha => chart_frac m hT hC hc hq ha
  have hbasic : ∀ c, segreVec y c ≠ 0 → ∀ q ∈ chartPts ξ O (segreVec y) c, ∀ V : X.Opens, q.1 ∈ V →
      ∃ f ∈ (chartRing O (segreVec y) c).toSubring, unitAt ξ q f ∧
        ∀ q' ∈ chartPts ξ O (segreVec y) c, unitAt ξ q' f → q'.1 ∈ V :=
    fun c hc q hq V hV => chart_basic m hT hC hc hq V hV
  obtain ⟨B, hB⟩ : ∃ B : ChartBundle O (segreVec y) r E,
      ∀ c, B.lat c = sec L (chartPts ξ O (segreVec y) c) := by
    refine ⟨{ lat := fun c => sec L (chartPts ξ O (segreVec y) c), stable := ?_, frame := ?_,
              overlap := ?_ }, fun _ => rfl⟩
    · intro c a ha e hec
      exact mem_sec.2 fun p hp => smul_mem_lat L (hle c p hp ha) (mem_sec.1 hec p hp)
    · intro c hc
      exact exists_frames hT.gen (hle c) (hprime c hc) (hfrac c hc) (hbasic c hc)
        (frameOpen_of_flag w (hflc c))
    · intro i j hi hj e hei
      have hf : segreVec y i / segreVec y j ∈ (chartRing O (segreVec y) j).toSubring :=
        Algebra.subset_adjoin ⟨i, rfl⟩
      obtain ⟨N, hN⟩ := exists_pow_smul_sec hT.gen (hle j) (hprime j hj) (hfrac j hj) (hbasic j hj)
        (frameOpen_of_flag w (hflc j)) hf (e := e) fun p hp hu => by
          refine mem_sec.1 hei p ⟨⟨hi, fun c' => ?_⟩, hp.2⟩
          have h1 : segreVec y c' / segreVec y i =
              (segreVec y c' / segreVec y j) * (segreVec y i / segreVec y j)⁻¹ := by
            field_simp
          rw [h1]
          exact mul_mem (hp.1.2 c') hu.2.2
      exact ⟨N, mem_sec.2 hN⟩
  refine ⟨B, fun c _ v => ?_, fun x e he hgr => ⟨fun c hc i => ?_⟩⟩
  · rw [hB, mem_sec]
    exact ⟨fun h q h1 h2 => h q ⟨h1, h2⟩, fun h q hq => h q hq.1 hq.2⟩
  · have hg0 : ∏ k, y ⟨k, c k⟩ ^ x i k ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ fun h0 => hc ?_
      exact Finset.prod_eq_zero (Finset.mem_univ k) h0
    have hgenr : ∀ q ∈ chartPts ξ O (segreVec y) c, L.gr w i q =
        Submodule.span (regAt ξ q) {(∏ k, y ⟨k, c k⟩ ^ x i k) • e i} := fun q hq =>
      (hgr i).2 q (hsub c hq) c hq.1
    have hrep : ∀ (v : E) (j : Fin r), (w.unitsSMul fun i => Units.mk0 (e i) (he i)).repr v j =
        (e j)⁻¹ * w.repr v j := by
      intro v j
      rw [Module.Basis.repr_unitsSMul]
      simp [Units.smul_def]
    have hei := he i
    ext s
    constructor
    · rintro ⟨v, hv, hz, rfl⟩
      rw [hB] at hv
      have hz' : ∀ j, i < j → w.repr v j = 0 := fun j hj => by
        have h := hz j hj
        rw [hrep] at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (he j))
      show ∃ a ∈ chartRing O (segreVec y) c, _ = a * ∏ k, y ⟨k, c k⟩ ^ x i k
      refine ⟨(e i)⁻¹ * w.repr v i / ∏ k, y ⟨k, c k⟩ ^ x i k, ?_, ?_⟩
      · refine mem_of_forall_regAt (hprime c hc) (hfrac c hc) fun q hq => ?_
        have hmem : w.repr v i ∈ L.gr w i q :=
          Submodule.subset_span ⟨v, hv q hq, sub_repr_mem w i hz'⟩
        rw [hgenr q hq] at hmem
        obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1 hmem
        have hρ' : (ρ : Ω) * ((∏ k, y ⟨k, c k⟩ ^ x i k) * e i) = w.repr v i := hρ
        rw [← hρ']
        have h1 : (e i)⁻¹ * ((ρ : Ω) * ((∏ k, y ⟨k, c k⟩ ^ x i k) * e i)) /
            ∏ k, y ⟨k, c k⟩ ^ x i k = ρ := by
          field_simp
        rw [h1]
        exact ρ.2
      · rw [hrep]
        field_simp
    · rintro ⟨a, ha, rfl⟩
      have ht : ∀ q ∈ chartPts ξ O (segreVec y) c,
          a * (∏ k, y ⟨k, c k⟩ ^ x i k) * e i ∈ L.gr w i q := fun q hq => by
        rw [hgenr q hq]
        refine Submodule.mem_span_singleton.2 ⟨⟨a, hle c q hq ha⟩, ?_⟩
        show a * ((∏ k, y ⟨k, c k⟩ ^ x i k) * e i) = _
        rw [_root_.mul_assoc]
      obtain ⟨v, hv, hv2, hv3⟩ := exists_lift hT.gen (hle c) (hprime c hc) (hfrac c hc) (hbasic c hc) w
        (hflc c) i ht
      refine ⟨v, by rw [hB]; exact hv, fun j hj => ?_, ?_⟩
      · rw [hrep, repr_eq_zero_of_mem w hv2 j hj, MulZeroClass.mul_zero]
      · rw [hrep, hv3]
        field_simp
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
