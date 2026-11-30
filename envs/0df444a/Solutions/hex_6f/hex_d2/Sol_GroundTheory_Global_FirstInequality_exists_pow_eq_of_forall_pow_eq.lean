-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.exists_pow_eq_of_forall_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:33.726944+00:00
-- url     : https://prove2.me/submissions/02ae0c2a-13b1-41aa-b7f5-2ebc638c8033

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Theorems.hex_8d.hex_73.Thm_GroundTheory_Global_range_infiniteLocalNorm_eq_top_of_splitsCompletely
import Theorems.hex_9f.hex_ad.Thm_GroundTheory_Global_forall_mem_zpowers_exists_pow_eq
import Theorems.hex_40.hex_d9.Thm_GroundTheory_Global_adjoin_eq_top_of_pow_eq
import Theorems.hex_ef.hex_c2.Thm_GroundTheory_Global_isCyclic_gal_kummerExtension_zpowers
import Theorems.hex_ff.hex_18.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_sup_eq_top
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_25.hex_66.Thm_GroundTheory_Global_IdeleGroup_mem_sIdeles_iff
import Theorems.hex_4a.hex_d0.Thm_GroundTheory_Global_IdeleNorm_map_integerUnitsOver_eq_of_ramificationIdx_eq_one
import Theorems.hex_6a.hex_62.Thm_GroundTheory_Global_IdeleNorm_mem_range_ideleNorm_of_forall
import Theorems.hex_e1.hex_23.Thm_GroundTheory_Global_IdeleNorm_range_finiteLocalNorm_eq_top_of_isFiniteSplit
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_ab.hex_31.Thm_GroundTheory_Global_InfinitePlace_splitsCompletely_iff_isFiniteSplit
import Theorems.hex_3c.hex_22.Thm_GroundTheory_Global_InfinitePlace_splitsCompletely_kummerExtension_iff
import Theorems.hex_7f.hex_f3.Thm_GroundTheory_Global_Kummer_ramificationIdx_eq_one_of_pow_eq
import Theorems.hex_47.hex_0a.Thm_GroundTheory_Global_finrank_kummerExtension
import Theorems.hex_9e.hex_5e.Thm_GroundTheory_Global_kummerExtension_pow_eq
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_77.hex_26.Thm_GroundTheory_Global_splitsCompletely_iff_isFiniteSplit
import Theorems.hex_ea.hex_98.Thm_GroundTheory_Global_splitsCompletely_kummerExtension_iff
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
namespace GroundTheory.Global
namespace FirstInequality
theorem _root_.solution (hFI : FirstInequality.{u}) {n : ℕ}
    [NeZero n] [HasEnoughRootsOfUnity K n] (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hJ : (IdeleGroup.diagonal K).range ⊔ IdeleGroup.sIdeles S = ⊤) {y : Kˣ} (hy : y ∈ S.unit K)
    (hfin : ∀ v ∈ S, ∃ x : v.adicCompletion K, x ^ n = algebraMap K _ (y : K))
    (hinf : ∀ w : InfinitePlace K, ∃ x : w.Completion, x ^ n = algebraMap K _ (y : K)) :
    ∃ z : K, z ^ n = y := by
  set Δ := Subgroup.zpowers y
  set M := kummerExtension K n (AlgebraicClosure K) Δ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (y : K))
    (NeZero.pos n)
  let α' : M := ⟨α, subset_adjoin _ _ ⟨y, Subgroup.mem_zpowers y, hα⟩⟩
  have hα' : α' ^ n = algebraMap K M (y : K) := kummerExtension_pow_eq hα
  have hgen : adjoin K {α'} = ⊤ := adjoin_eq_top_of_pow_eq α' hα'

  have hnorm : IdeleGroup.sIdeles S ≤ (ideleNorm K M).range := by
    intro x hx
    refine mem_range_ideleNorm_of_forall x (fun v ↦ ?_) (fun w ↦ ?_)
    · by_cases hv : v ∈ S
      · rw [range_finiteLocalNorm_eq_top_of_isFiniteSplit v ((splitsCompletely_iff_isFiniteSplit v).1
          ((splitsCompletely_kummerExtension_iff v).2
            (forall_mem_zpowers_exists_pow_eq (hfin v hv))))]
        exact Subgroup.mem_top _
      · obtain ⟨w⟩ := nonempty_placesOver M v
        have he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1 :=
          Kummer.ramificationIdx_eq_one_of_pow_eq y hα' hgen v (fun h ↦ hv (hS v h))
            (by rw [hy v hv, WithZero.log_one]; exact dvd_zero _) w.1.asIdeal
        have hu : IdeleGroup.finiteProj v x ∈
            (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
          have h := (IdeleGroup.mem_sIdeles_iff S).1 hx v hv
          rw [Submonoid.mem_units_iff, ← map_inv, IdeleGroup.coe_finiteProj,
            IdeleGroup.coe_finiteProj]
          exact ⟨h.1, h.2⟩
        rw [← map_integerUnitsOver_eq_of_ramificationIdx_eq_one v w he] at hu
        obtain ⟨z, -, hz⟩ := hu
        exact ⟨z, hz⟩
    · rw [range_infiniteLocalNorm_eq_top_of_splitsCompletely w
        ((InfinitePlace.splitsCompletely_kummerExtension_iff w).2
          (forall_mem_zpowers_exists_pow_eq (hinf w)))]
      exact Subgroup.mem_top _
  have htop : (ideleNorm K M).range ⊔ (IdeleGroup.diagonal K).range = ⊤ := by
    rw [eq_top_iff, ← hJ]
    exact sup_le le_sup_right (hnorm.trans le_sup_left)
  have := isCyclic_gal_kummerExtension_zpowers (n := n) (Ω := AlgebraicClosure K) y
  have h1 := hFI.finrank_eq_one_of_sup_eq_top htop
  rw [finrank_kummerExtension] at h1
  have hsub : Subsingleton (Δ ⧸ (unitsPow K n).subgroupOf Δ) :=
    (Nat.card_eq_one_iff_unique.1 h1).1
  have hyΔ : (⟨y, Subgroup.mem_zpowers y⟩ : Δ) ∈ (unitsPow K n).subgroupOf Δ := by
    rw [← QuotientGroup.eq_one_iff]
    exact Subsingleton.elim _ _
  obtain ⟨z, hz⟩ := mem_unitsPow.1 (Subgroup.mem_subgroupOf.1 hyΔ)
  exact ⟨z, by rw [← Units.val_pow_eq_pow_val, hz]⟩
end FirstInequality
end GroundTheory.Global
