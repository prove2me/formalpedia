-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_375df8f8edbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:14:21.227822+00:00
-- url     : https://prove2.me/submissions/9a3d6472-129e-4840-a99b-07f224fa6cc3

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_98.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_pow_mul_mem__09caf455dbd1
import Theorems.hex_7b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d
import Theorems.hex_a2.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_e4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
import Theorems.hex_e4.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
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
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {n' : ℕ} (x' : Fin n' → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    {i : Fin (N + 1)} (hi : x i ≠ 0) {t : Ω} (ht : t ∈ Q.sub (Kleiman.singleChart hi)) :
    t ∈ Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range x') := by
  have hA : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) =
      Kleiman.chartRing S x (Kleiman.singleChart hi) := chartRingOver_oneBlock x (fun _ => i) hi
  obtain ⟨w, hw, hsum⟩ := exists_graph_inverse Q n s hgen hi
  have hw' : ∀ a b, x i ^ (-n) * s a * w b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi) :=
    fun a b => by rw [← hA]; exact hw a b
  have htw : ∀ c, t * w c ∈ Kleiman.chartRing S x (Kleiman.singleChart hi) := by
    intro c
    rw [← span_graphGens_eq Q n s hgen hi] at ht
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ht
    rw [Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (a b).2 (hw' b c)
  refine mem_of_pow_mul_mem' _ _ (fun c => ⟨_, hw' c c⟩)
    (Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_one]; exact hsum)) t
    fun c => ?_
  by_cases hc : s c = 0
  · exact ⟨1, by simp [hc]⟩
  obtain ⟨u, hu, husum⟩ := hgo (graphChart i c) (by rintro (⟨⟩ | ⟨⟩); exacts [hi, hc])
  rw [prod_graph, graphDeg_inl, graphDeg_inr, neg_neg] at husum
  have hσ := sum_mul_eq_of_sum hi hc husum
  obtain ⟨-, hle⟩ := graphRing_between hi n s w hw hc c
  have hM : ∀ l, ∃ M : ℕ, (x i ^ (-n) * s c * w c) ^ M * u l ∈ Kleiman.chartRing S x (Kleiman.singleChart hi) :=
    fun l => by
      obtain ⟨M, hM⟩ := hle (hu l)
      exact ⟨M, by rw [← hA]; exact hM⟩
  choose M hM using hM
  refine ⟨∑ l, M l + 1, ?_⟩
  set e := x i ^ (-n) * s c * w c with he
  have hkey : e ^ (∑ l, M l + 1) * t = ∑ l, (e ^ (∑ l, M l) * u l * (t * w c)) * x' l := by
    rw [pow_succ]
    calc e ^ (∑ l, M l) * e * t = e ^ (∑ l, M l) * (x i ^ (-n) * s c) * (t * w c) := by rw [he]; ring
      _ = ∑ l, (e ^ (∑ l, M l) * u l * (t * w c)) * x' l := by
          rw [← hσ, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
  show e ^ (∑ l, M l + 1) * t ∈ _
  rw [hkey]
  refine Submodule.sum_mem _ fun l _ => ?_
  have hcoef : e ^ (∑ l, M l) * u l * (t * w c) ∈ Kleiman.chartRing S x (Kleiman.singleChart hi) := by
    obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l) : M l ≤ ∑ l, M l)
    rw [hK, pow_add, mul_comm (e ^ M l) (e ^ K), mul_assoc (e ^ K)]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hw' c c) _) (hM l)) (htw c)
  have e2 : (e ^ (∑ l, M l) * u l * (t * w c)) * x' l =
      (⟨_, hcoef⟩ : Kleiman.chartRing S x (Kleiman.singleChart hi)) • x' l := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
