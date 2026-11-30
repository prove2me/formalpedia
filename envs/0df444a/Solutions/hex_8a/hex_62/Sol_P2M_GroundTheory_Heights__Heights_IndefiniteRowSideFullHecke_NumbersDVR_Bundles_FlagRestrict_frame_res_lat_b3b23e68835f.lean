-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_lat_b3b23e68835f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:16:04.833546+00:00
-- url     : https://prove2.me/submissions/55e82259-322f-481b-a7b5-667ed04482bf

import Mathlib
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_smul_c101152b41e5
import Theorems.hex_d4.hex_20.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_mem_resLat_9f657da7982b
import Theorems.hex_07.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resLat_smul_mem_5bcb31ee3807
import Theorems.hex_d0.hex_97.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mem_locAlg_of_pow_mul_f4d41e92e85f
import Theorems.hex_5a.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_sum_e537bf2b181c
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d2.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
import Theorems.hex_74.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_pow_5319fab34727
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo TensorProduct
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
variable (hPQ : redIdeal O (mcIdeal O x) ≤ Q) {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) {f : Ω}
  (hf : f ∈ chartRing O (mseg x) s) (hf0 : rs x Q f ≠ 0) {b : Fin N → V}
  (hlat : ∀ e, (∃ n : ℕ, f ^ n • e ∈ B.lat s) ↔ ∃ a : Fin N → Ω,
    (∀ q, ∃ n : ℕ, f ^ n * a q ∈ chartRing O (mseg x) s) ∧ e = ∑ q, a q • b q)
include hPQ hs hf hf0 hlat
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (e : resFibre O x Q B) :
    (∃ n : ℕ, rs x Q f ^ n • e ∈ resLat O x Q B s) ↔
      ∃ a : Fin N → FractionRing (MRingOver (kap O) ι ⧸ Q),
        (∀ q, ∃ n : ℕ, rs x Q f ^ n * a q ∈ chartRing (kap O) (mseg (genPt (kap O) Q)) s) ∧
          e = ∑ q, a q • resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩ := by
  have hfl : f ∈ locAlg x Q := (chartRing_sub hPQ hs hf).1
  have hfc : rs x Q f ∈ chartRing (kap O) (mseg (genPt (kap O) Q)) s := (chartRing_sub hPQ hs hf).2
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy, hye⟩ := AddSubgroup.mem_map.1 hn
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨a, ha, hya⟩ := (hlat y).1 ⟨0, by simpa using hy⟩
    have ha' : ∀ q, a q ∈ locAlg x Q := fun q => by
      obtain ⟨n, hn⟩ := ha q
      exact mem_locAlg_of_pow_mul hPQ hs hf hf0 hn
    have hpow : rs x Q f ^ n ≠ 0 := pow_ne_zero _ hf0
    refine ⟨fun q => (rs x Q f ^ n)⁻¹ * rs x Q (a q), fun q => ?_, ?_⟩
    · obtain ⟨n', hn'⟩ := ha q
      refine ⟨n + n', ?_⟩
      rw [pow_add, mul_assoc, mul_comm (rs x Q f ^ n'), mul_assoc, ← mul_assoc (rs x Q f ^ n),
        mul_inv_cancel₀ hpow, one_mul, ← rs_pow hPQ hfl, ← rs_mul hPQ (ha' q) (pow_mem hfl n'), mul_comm]
      exact (chartRing_sub hPQ hs hn').2
    · have h1 : rs x Q f ^ n • e = ∑ q, rs x Q (a q) • resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩ := by
        rw [← hye]
        exact resMap_sum hPQ hs hf hf0 hlat ha' y hya
      calc e = (rs x Q f ^ n)⁻¹ • (rs x Q f ^ n • e) := by rw [smul_smul, inv_mul_cancel₀ hpow, one_smul]
        _ = _ := by rw [h1, Finset.smul_sum]; simp only [smul_smul]
  · rintro ⟨a, ha, rfl⟩
    let Sat : AddSubgroup (resFibre O x Q B) :=
      { carrier := {e | ∃ n : ℕ, rs x Q f ^ n • e ∈ resLat O x Q B s}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro e e' ⟨n, hn⟩ ⟨n', hn'⟩
          refine ⟨n + n', ?_⟩
          rw [smul_add, pow_add]
          refine add_mem ?_ ?_
          · rw [mul_comm, mul_smul]
            exact resLat_smul_mem hPQ s (pow_mem hfc n') hn
          · rw [mul_smul]
            exact resLat_smul_mem hPQ s (pow_mem hfc n) hn'
        neg_mem' := by
          rintro e ⟨n, hn⟩
          exact ⟨n, by rw [smul_neg]; exact neg_mem hn⟩ }
    change _ ∈ Sat
    refine sum_mem fun q _ => ?_
    obtain ⟨n, hn⟩ := ha q
    obtain ⟨k, hk⟩ := frame_pow_mem hlat q
    refine ⟨n + k, ?_⟩
    have h2 : rs x Q f ^ k • resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩ ∈ resLat O x Q B s := by
      rw [← rs_pow hPQ hfl, ← resMap_smul hPQ (pow_mem hfl k)]
      exact resMap_mem_resLat hk
    have e : rs x Q f ^ (n + k) • (a q • resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) =
        (rs x Q f ^ n * a q) • (rs x Q f ^ k • resMap O x Q B ⟨b q, frame_mem_stalk hPQ hs hf hf0 hlat q⟩) := by
      rw [smul_smul, smul_smul, pow_add]
      ring_nf
    rw [e]
    exact resLat_smul_mem hPQ s hn h2
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
