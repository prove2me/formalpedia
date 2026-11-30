-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_affine_of_modelPts_267c31c43c82
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:46:00.248128+00:00
-- url     : https://prove2.me/submissions/bff2e31c-7976-4113-9bf0-89f2cc53e790

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_14.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
import Theorems.hex_c9.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_of_mem_secs_5e497b61650a
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_a5.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_pow_sub_25f1e2a30df9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} (x' : Fin (r + 1) → Ω)
    (hsecs : ∀ l, x' l ∈ Q.secs)
    (hpts : IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x))
    (j : Fin (r + 1)) (hj : x' j ≠ 0) :
    ∃ (K : ℕ) (a b : Fin K → Ω) (J : Fin K → Kleiman.Chart x),
      (∀ k, a k ∈ Kleiman.ampleRing Q.toSubSystem 1 (x' j)) ∧
      (∀ k, b k ∈ Kleiman.ampleRing Q.toSubSystem 1 (x' j)) ∧
      ∑ k, a k * b k = 1 ∧ ∀ (k : Fin K) (I : Kleiman.Chart x), ∃ e : ℕ,
        b k ^ e * (Kleiman.xProd I ^ (J k).1.card / Kleiman.xProd (J k) ^ I.1.card) ∈
          Kleiman.ampleChart Q.toSubSystem 1 (x' j) I := by
  have hBeq : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j) =
      Algebra.adjoin S (Set.range fun b => x' b / x' j) := chartRingOver_oneBlock_eq_adjoin x' _
  have hBamp : ∀ z ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j),
      z ∈ Kleiman.ampleRing Q.toSubSystem 1 (x' j) := by
    intro z hz
    refine Set.mem_iInter.mpr fun I => ?_
    have hxI : x' j ∈ (Q.toSubSystem.pow 1).sub I := by
      rw [Kleiman.SubSystem.pow_sub, pow_one]
      exact mem_sub_of_mem_secs (hsecs j) I
    rw [hBeq] at hz
    refine (Algebra.adjoin_le (S := AmpleAffineGen.ampleSubalg Q.toSubSystem 1 (x' j) I hxI) ?_) hz
    rintro _ ⟨l, rfl⟩
    refine ⟨1, ?_⟩
    show x' l / x' j * x' j ^ 1 ∈ (Q.toSubSystem.pow 1).sub I
    rw [pow_one, div_mul_cancel₀ _ hj, Kleiman.SubSystem.pow_sub, pow_one]
    exact mem_sub_of_mem_secs (hsecs l) I
  let G : Set (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) :=
    {g | ∃ i, x i ≠ 0 ∧ ∀ a : Fin (N + 1), ∃ e : ℕ,
      (g : Ω) ^ e * (x a / x i) ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)}
  have hG : Ideal.span G = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
    have hqp := hq.isPrime
    have hmem : IndefiniteRowSideFullHecke.Kleiman2.locIn _ q ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) := by
      rw [← hpts]
      exact ⟨fun _ => j, fun _ => hj, q, hqp, rfl⟩
    obtain ⟨c, hc, p, hp, hpeq⟩ := hmem
    obtain ⟨i, rfl⟩ : ∃ i, c = fun _ => i := ⟨c (), funext fun _ => rfl⟩
    have hi : x i ≠ 0 := hc ()
    have hfr : ∀ a : Fin (N + 1), ∃ β γ : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j),
        γ ∉ q ∧ x a / x i = β / γ := by
      intro a
      refine (mem_locIn_iff _ q _).mp ?_
      rw [hpeq]
      refine le_locInV _ p ?_
      rw [chartRingOver_oneBlock x _ hi]
      exact (Kleiman.ratio hi a).2
    choose β γ hγ hβγ using hfr
    have hγ0 : ∀ a, (γ a : Ω) ≠ 0 := fun a => coe_ne_zero_of_not_mem_ideal (hγ a)
    have hg : ∏ a, γ a ∉ q := fun h' => by
      obtain ⟨a, -, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp h'
      exact hγ a ha
    have hgG : ∏ a, γ a ∈ G := by
      refine ⟨i, hi, fun a => ⟨1, ?_⟩⟩
      have e1 : ((∏ a, γ a : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) : Ω) ^ 1 * (x a / x i) =
          β a * ∏ a' ∈ Finset.univ.erase a, (γ a' : Ω) := by
        rw [pow_one, hβγ a, SubmonoidClass.coe_finsetProd,
          ← Finset.mul_prod_erase Finset.univ (fun a => (γ a : Ω)) (Finset.mem_univ a)]
        field_simp [hγ0 a]
      rw [e1]
      exact Subalgebra.mul_mem _ (β a).2 (Subalgebra.prod_mem _ fun a' _ => (γ a').2)
    exact hg (hle (Ideal.subset_span hgG))
  have h1 : (1 : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) ∈ Ideal.span G := by
    rw [hG]
    exact Submodule.mem_top
  obtain ⟨K, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
  have hgood : ∀ k, ∃ i, x i ≠ 0 ∧ ∀ a : Fin (N + 1), ∃ e : ℕ,
      ((g k : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) : Ω) ^ e * (x a / x i) ∈
        chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j) := fun k => (g k).2
  choose i hi hgi using hgood
  refine ⟨K, fun k => f k, fun k => (g k : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)),
    fun k => Kleiman.singleChart (hi k), fun k => hBamp _ (f k).2, fun k => hBamp _ (g k).1.2, ?_, ?_⟩
  · have h2 := congrArg Subtype.val hfg
    simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_one] at h2
    exact h2
  · intro k I
    choose e he using hgi k
    refine ⟨∑ a ∈ I.1, e a, ?_⟩
    have hc1 : (Kleiman.singleChart (hi k)).1.card = 1 := Finset.card_singleton _
    have hx1 : Kleiman.xProd (Kleiman.singleChart (hi k)) = x (i k) := Finset.prod_singleton _ _
    have e3 : ((g k : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) : Ω) ^ (∑ a ∈ I.1, e a) *
        (Kleiman.xProd I ^ 1 / x (i k) ^ I.1.card) =
        ∏ a ∈ I.1, (((g k : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j)) : Ω) ^ e a *
          (x a / x (i k))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_div_distrib, Finset.prod_const, pow_one]
      rfl
    rw [hc1, hx1, e3]
    exact Set.mem_iInter.mp (hBamp _ (Subalgebra.prod_mem _ fun a _ => he a)) I
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
