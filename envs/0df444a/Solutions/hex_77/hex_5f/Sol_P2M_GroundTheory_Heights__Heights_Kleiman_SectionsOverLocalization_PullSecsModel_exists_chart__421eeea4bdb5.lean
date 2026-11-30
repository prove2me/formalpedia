-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:39.643331+00:00
-- url     : https://prove2.me/submissions/121299c3-fe61-4122-9de5-2e1def954c1c

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
import Theorems.hex_d8.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFDegree_equiv_3b6592683a09
import Theorems.hex_bf.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_MultigradedFiltration_equiv_a29fe5898a86
import Theorems.hex_e0.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_pairRing_9466de900539
import Theorems.hex_d7.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_Generated_equiv_67711faab90f
import Theorems.hex_6e.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_GradedMod_equiv_bab59235570c
import Theorems.hex_e4.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_IsGradedHom_equiv_a15063e9bd3b
import Theorems.hex_f3.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_PrimeFiltration_equiv_055a468f012b
import Theorems.hex_13.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_bundleA_equiv_9a6f65d8882f
import Theorems.hex_41.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRingI_equiv_6c221ab935ac
import Theorems.hex_91.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_chartRing_equiv_3295007ad279
import Theorems.hex_16.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_dimCl_equiv_c39cbd206b03
import Theorems.hex_07.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lineX_equiv_6acfbe997019
import Theorems.hex_c3.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lmul_equiv_a9ac80d74948
import Theorems.hex_aa.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_lpow_equiv_da141a3f94b8
import Theorems.hex_70.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_polyGraded_equiv_07714b7c3c16
import Theorems.hex_a7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_secs_equiv_51d02eb19002
import Theorems.hex_6f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_twist_equiv_61178bbb85a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
theorem _root_.solution (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y₀ k₀) (i' : Fin (N' + 1)) {i : Fin (N + 1)}
    (hi : baseVec y₀ k₀ e i ≠ 0) (P : Ideal (pairRing S x' (baseVec y₀ k₀ e) i' i)) [P.IsPrime] :
    ∃ f : ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y₀ k₀ e) i, (f : Ω) ≠ 0 ∧ ∃ d : ∀ k, ι₀ k, (∀ k, y₀ ⟨k, d k⟩ ≠ 0) ∧
      chartRingOver S y₀ d ≤ powMulMem _ (f : Ω) f.2 ∧
      chartRingOver S y₀ d ≤ fracSub (pairRing S x' (baseVec y₀ k₀ e) i' i) P ∧
      ∀ n : ℕ, ((f : Ω) ^ n)⁻¹ ∈ fracSub (pairRing S x' (baseVec y₀ k₀ e) i' i) P := by
  have hGD : ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y₀ k₀ e) i ≤ pairRing S x' (baseVec y₀ k₀ e) i' i :=
    (TranslateEq.chartRing.equiv S _ hi).le.trans (chartRing_le_pairRing i' hi)
  obtain ⟨f, hf, d, hd, hdle⟩ := exists_basic hy hi (P.comap (Subalgebra.inclusion hGD))
  have hf0 : (f : Ω) ≠ 0 := coe_ne_zero_of_not_mem hf
  have hfP : ∀ M : ℕ, Subalgebra.inclusion hGD (f ^ M) ∉ P := by
    intro M hM
    rw [map_pow] at hM
    exact hf (Ideal.mem_comap.mpr (Ideal.IsPrime.mem_of_pow_mem inferInstance M hM))
  refine ⟨f, hf0, d, hd, hdle, fun r hr => ?_, fun n => ?_⟩
  · obtain ⟨M, hM⟩ := hdle hr
    refine ⟨Subalgebra.inclusion hGD ⟨_, hM⟩, Subalgebra.inclusion hGD (f ^ M), hfP M, ?_⟩
    rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion, SubmonoidClass.coe_pow]
    exact (mul_div_cancel_left₀ r (pow_ne_zero M hf0)).symm
  · refine ⟨1, Subalgebra.inclusion hGD (f ^ n), hfP n, ?_⟩
    rw [OneMemClass.coe_one, Subalgebra.coe_inclusion, SubmonoidClass.coe_pow, one_div]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
