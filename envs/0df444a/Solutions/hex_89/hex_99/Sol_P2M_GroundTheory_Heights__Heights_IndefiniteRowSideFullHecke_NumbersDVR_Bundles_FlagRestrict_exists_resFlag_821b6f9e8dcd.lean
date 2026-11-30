-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_exists_resFlag_821b6f9e8dcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:57:41.941004+00:00
-- url     : https://prove2.me/submissions/fb63d6d9-a815-423b-9595-543f4967d83e

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictFibre
import Definitions.hex_b8.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictBundle
import Theorems.hex_04.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_unit_res_66c9ddc68c1b
import Theorems.hex_04.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartMon_ne_zero_5db10ad70717
import Theorems.hex_3a.hex_63.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_finrank_span_low_dac214677d27
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_26.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartMon_ratio_2deaba96b98d
import Theorems.hex_d2.hex_12.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_chartRing_sub_f0fc288cd78b
import Theorems.hex_88.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_basis_5149b2cdfb22
import Theorems.hex_8a.hex_62.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_frame_res_lat_b3b23e68835f
import Theorems.hex_a1.hex_22.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_inv_mem_of_rs_ne_zero_5a3a4857fc33
import Theorems.hex_7d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_mseg_ne_zero_a629a2409ed5
import Theorems.hex_38.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_smul_c101152b41e5
import Theorems.hex_5a.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_resMap_sum_e537bf2b181c
import Theorems.hex_c0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_zero_ee2625e99caf
import Theorems.hex_c8.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_stalk_coords_d51a0958292b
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V] {B : ChartBundle O (mseg x) N V}
set_option maxHeartbeats 1000000
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) (hrel : IsRelevant Q) (fl : FullFlag O x B) :
    ∃ fl' : FullFlag (kap O) (genPt (kap O) Q) (resBundle B hPQ),
      fl'.deg = fl.deg ∧ ∀ i, fl'.Vs i = resSub O x Q B (fl.Vs i) := by
  classical

  choose s₀ hs₀' using hrel
  have hs₀ : mseg (genPt (kap O) Q) s₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => by
    intro h
    apply hs₀' k
    rw [← aeval_genPt_eq_zero_iff, aeval_X]
    exact h

  obtain ⟨k₀, f₀, c₀, hf₀, hc₀, hsum₀, hl₀⟩ := fl.frame s₀ (mseg_ne_zero hPQ hs₀)
  obtain ⟨-, l₀, hl₀0⟩ := cover_rs hPQ hs₀ hf₀ hc₀ hsum₀
  obtain ⟨b₀, hb₀, hsp₀, hlat₀, hw₀⟩ := hl₀ l₀
  choose w₀ hw₀u hw₀v using hw₀
  have hbM := frame_mem_stalk hPQ hs₀ (hf₀ l₀) hl₀0 hlat₀
  obtain ⟨li₀, sp₀⟩ := frame_res_basis hPQ hs₀ (hf₀ l₀) hl₀0 hlat₀ hb₀ hsp₀
  obtain ⟨b₀', hb₀'⟩ : ∃ g : Fin N → resFibre O x Q B, g = fun q => resMap O x Q B ⟨b₀ q, hbM q⟩ := ⟨_, rfl⟩
  rw [← hb₀'] at li₀ sp₀
  have hw₀r : ∀ i, rs x Q (w₀ i) ≠ 0 := fun i => (unit_res hPQ hs₀ (hf₀ l₀) hl₀0 (hw₀u i)).2.2.1
  have hcm₀ : ∀ i, chartMon (genPt (kap O) Q) s₀ (fl.deg i) ≠ 0 := fun i => chartMon_ne_zero _ hs₀ _
  obtain ⟨gen', hgen'⟩ : ∃ g : Fin N → resFibre O x Q B,
      ∀ i, g i = (rs x Q (w₀ i) * chartMon (genPt (kap O) Q) s₀ (fl.deg i))⁻¹ • b₀' i := ⟨_, fun i => rfl⟩

  have hb₀V : ∀ (q : Fin N) (j : Fin (N + 1)), (q : ℕ) < j → b₀ q ∈ fl.Vs j := by
    intro q j hqj
    have hle : q.succ ≤ j := by
      rw [Fin.le_def, Fin.val_succ]
      exact hqj
    have h1 : b₀ q = (b₀ q - (w₀ q * chartMon x s₀ (fl.deg q)) • fl.gen q) +
        (w₀ q * chartMon x s₀ (fl.deg q)) • fl.gen q := by abel
    rw [h1]
    exact add_mem (fl.mono (le_trans (show q.castSucc < q.succ from Fin.castSucc_lt_succ).le hle) (hw₀v q))
      (Submodule.smul_mem _ _ (fl.mono hle (fl.gen_mem q)))
  let bas : Module.Basis (Fin N) Ω V := Module.Basis.mk hb₀ (by rw [hsp₀])
  have hbas : ⇑bas = b₀ := funext fun q => Module.Basis.mk_apply _ _ q
  haveI : FiniteDimensional Ω V := Module.Finite.of_basis bas
  have hVs : ∀ j, fl.Vs j = Submodule.span Ω (b₀ '' lowSet j) := by
    intro j
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact hb₀V q j hq
    · rw [finrank_span_low hb₀ j, fl.dim j]

  have hres : ∀ j, resSub O x Q B (fl.Vs j) = Submodule.span _ (b₀' '' lowSet j) := by
    intro j
    apply le_antisymm
    · rw [resSub, Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨a, ha, hma⟩ := stalk_coords hPQ hs₀ (hf₀ l₀) hl₀0 hlat₀ m.2
      rw [resMap_sum hPQ hs₀ (hf₀ l₀) hl₀0 hlat₀ ha m hma]
      have hrep : bas.equivFun m = a := by
        rw [hma, show ∑ q, a q • b₀ q = bas.equivFun.symm a by
          rw [Module.Basis.equivFun_symm_apply, hbas], LinearEquiv.apply_symm_apply]
      have hsupp : ∀ q : Fin N, ¬ ((q : ℕ) < j) → a q = 0 := by
        intro q hq
        have hm' : (m : V) ∈ Submodule.span Ω (bas '' lowSet j) := by
          rw [hbas, ← hVs j]
          exact hm
        rw [Module.Basis.mem_span_image] at hm'
        rw [← hrep, Module.Basis.equivFun_apply]
        by_contra hne
        exact hq (hm' (Finsupp.mem_support_iff.2 hne))
      refine Submodule.sum_mem _ fun q _ => ?_
      by_cases hq : (q : ℕ) < j
      · rw [hb₀'] at *
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩)
      · rw [hsupp q hq, rs_zero hPQ, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [hb₀']
      exact Submodule.subset_span ⟨⟨b₀ q, hbM q⟩, hb₀V q j hq, rfl⟩
  refine ⟨{ Vs := fun j => resSub O x Q B (fl.Vs j)
            mono := fun i j h => Submodule.span_mono (Set.image_mono fun m hm => fl.mono h hm)
            dim := fun j => by rw [hres j, finrank_span_low li₀ j]
            top := ?_
            deg := fl.deg
            gen := gen'
            gen_mem := fun i => ?_
            frame := ?_ }, rfl, fun _ => rfl⟩
  ·
    rw [hres, show lowSet (Fin.last N) = Set.univ from Set.eq_univ_of_forall fun q => q.2, Set.image_univ]
    exact sp₀
  ·
    rw [hres, hgen']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, show (i : ℕ) < i.succ by simp, rfl⟩)
  ·
    intro s hs
    obtain ⟨k, f, c, hf, hc, hsum, hl⟩ := fl.frame s (mseg_ne_zero hPQ hs)
    obtain ⟨hsum', -, -⟩ := cover_rs hPQ hs hf hc hsum
    refine ⟨k, fun l => rs x Q (f l), fun l => rs x Q (c l), fun l => (chartRing_sub hPQ hs (hf l)).2,
      fun l => (chartRing_sub hPQ hs (hc l)).2, hsum', fun l => ?_⟩
    beta_reduce
    by_cases h0 : rs x Q (f l) = 0
    ·
      have hu : ∀ i, chartMon (genPt (kap O) Q) s (fl.deg i) *
          (rs x Q (w₀ i) * chartMon (genPt (kap O) Q) s₀ (fl.deg i))⁻¹ ≠ 0 := fun i =>
        mul_ne_zero (chartMon_ne_zero _ hs _) (inv_ne_zero (mul_ne_zero (hw₀r i) (hcm₀ i)))
      have hbu : (fun i => chartMon (genPt (kap O) Q) s (fl.deg i) • gen' i) = fun i =>
          (Units.mk0 _ (hu i) : (FractionRing (MRingOver (kap O) ι ⧸ Q))ˣ) • b₀' i := by
        funext i
        rw [hgen', smul_smul, Units.smul_def, Units.val_mk0]
      have hli : LinearIndependent (FractionRing (MRingOver (kap O) ι ⧸ Q))
          (fun i => chartMon (genPt (kap O) Q) s (fl.deg i) • gen' i) := by
        rw [hbu]
        exact li₀.units_smul fun i => Units.mk0 _ (hu i)
      have hsp : Submodule.span (FractionRing (MRingOver (kap O) ι ⧸ Q))
          (Set.range fun i => chartMon (genPt (kap O) Q) s (fl.deg i) • gen' i) = ⊤ := by
        rw [eq_top_iff, ← sp₀, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have e : b₀' i = (Units.mk0 _ (hu i))⁻¹ • (chartMon (genPt (kap O) Q) s (fl.deg i) • gen' i) := by
          rw [congrFun hbu i, smul_smul, inv_mul_cancel, one_smul]
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨_, hli, hsp, fun e => ?_, fun i => ⟨1, ?_, ?_⟩⟩
      · rw [h0]
        exact frame_zero hsp e
      · rw [h0]
        exact ⟨one_ne_zero, ⟨1, by simp⟩, ⟨1, by simp⟩⟩
      · rw [one_mul, sub_self]
        exact zero_mem _
    ·
      obtain ⟨b, hb, hsp, hlat, hw⟩ := hl l
      have hbM' := frame_mem_stalk hPQ hs (hf l) h0 hlat
      obtain ⟨li, sp⟩ := frame_res_basis hPQ hs (hf l) h0 hlat hb hsp
      refine ⟨_, li, sp, frame_res_lat hPQ hs (hf l) h0 hlat, fun i => ?_⟩
      obtain ⟨w, hwu, hwv⟩ := hw i
      obtain ⟨hw1, -, -, hw4⟩ := unit_res hPQ hs (hf l) h0 hwu
      obtain ⟨hw01, hw02, hw03, -⟩ := unit_res hPQ hs₀ (hf₀ l₀) hl₀0 (hw₀u i)
      obtain ⟨hcm1, hcm2⟩ := chartMon_ratio (x := x) hPQ hs hs₀ (fl.deg i)
      refine ⟨rs x Q w, hw4, ?_⟩
      have hx0 : chartMon x s₀ (fl.deg i) ≠ 0 := chartMon_ne_zero x (mseg_ne_zero hPQ hs₀) _
      have hw00 : w₀ i ≠ 0 := (hw₀u i).1
      obtain ⟨u, hu_def⟩ : ∃ u : Ω, u = w * (w₀ i)⁻¹ * (chartMon x s (fl.deg i) / chartMon x s₀ (fl.deg i)) :=
        ⟨_, rfl⟩
      have hu : u ∈ locAlg x Q := by
        rw [hu_def]
        exact mul_mem (mul_mem hw1 hw02) hcm1
      have hu' : u * (w₀ i * chartMon x s₀ (fl.deg i)) = w * chartMon x s (fl.deg i) := by
        rw [hu_def]
        field_simp
      have hmem : b i - u • b₀ i ∈ fl.Vs i.castSucc := by
        have e : b i - u • b₀ i = (b i - (w * chartMon x s (fl.deg i)) • fl.gen i) -
            u • (b₀ i - (w₀ i * chartMon x s₀ (fl.deg i)) • fl.gen i) := by
          rw [smul_sub u, smul_smul, hu']
          abel
        rw [e]
        exact sub_mem hwv (Submodule.smul_mem _ _ (hw₀v i))
      have hS : b i - u • b₀ i ∈ stalk O x Q B := sub_mem (hbM' i) (smul_mem_stalk hPQ hu (hbM i))
      have hres' : resMap O x Q B ⟨b i - u • b₀ i, hS⟩ =
          resMap O x Q B ⟨b i, hbM' i⟩ - rs x Q u • b₀' i := by
        rw [hb₀', ← resMap_smul hPQ hu ⟨b₀ i, hbM i⟩, ← map_sub]
        rfl
      have hru : rs x Q u • b₀' i = (rs x Q w * chartMon (genPt (kap O) Q) s (fl.deg i)) • gen' i := by
        rw [hgen', smul_smul]
        congr 1
        rw [hu_def, rs_mul hPQ (mul_mem hw1 hw02) hcm1, rs_mul hPQ hw1 hw02,
          (inv_mem_of_rs_ne_zero hPQ hw01 hw03).2, hcm2]
        have := hw₀r i
        have := hcm₀ i
        field_simp
      change resMap O x Q B ⟨b i, hbM' i⟩ - (rs x Q w * chartMon (genPt (kap O) Q) s (fl.deg i)) • gen' i ∈
        resSub O x Q B (fl.Vs i.castSucc)
      rw [← hru, ← hres']
      exact Submodule.subset_span ⟨_, hmem, rfl⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
