-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:56.743287+00:00
-- url     : https://prove2.me/submissions/5808dd93-e207-4ba6-b3a8-01587e1b2da9

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Theorems.hex_7b.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_lowerPart_add_upperPart
import Theorems.hex_e5.hex_82.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_lowerPart_le
import Theorems.hex_c0.hex_43.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_upperPart_le
import Theorems.hex_c0.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_add_add_le_max
import Theorems.hex_36.hex_72.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_ofAll_sub
import Theorems.hex_15.hex_96.Thm_GroundTheory_PAdicHodge_TeichLift_exists_mem_annulus
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_e5.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_sum
import Theorems.hex_e6.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_exists_approx_convAll
import Theorems.hex_b5.hex_2f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_tendsto_of_gaussNorm
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_9f.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_finsetSum_le
import Theorems.hex_c3.hex_7f.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_add
import Theorems.hex_40.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_sub
import Theorems.hex_8e.hex_ce.Thm_GroundTheory_PAdicHodge_TeichLift_res_ofAll
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (r : ℕ → Set.Ioo (0 : ℝ) 1) (hr : ∀ t, (r (t + 1) : ℝ) ≤ r t)
    (hr0 : Tendsto (fun t => (r t : ℝ)) atTop (𝓝 0)) (x : (t : ℕ) → ℕ → T.RobbaExt (r t))
    (hC : ∀ t, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀,
      T.extNorm (r t) (topRad (r t)) (x t J - x t K) ≤ ε ∧
      T.extNorm (r t) ⟨r (t + 1), (r (t + 1)).2.1, hr t⟩ (x t J - x t K) ≤ ε)
    (hD : ∀ t, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
      T.extNorm (r (t + 1)) (topRad (r (t + 1))) (T.res (hr t) (x t J) - x (t + 1) J) ≤ ε) :
    ∃ g : T.RobbaExt (r 0), ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀,
      T.extNorm (r 0) (topRad (r 0)) (g - x 0 J) ≤ ε ∧
      T.extNorm (r 0) ⟨r 1, (r 1).2.1, hr 0⟩ (g - x 0 J) ≤ ε := by
  have hanti : Antitone fun t => (r t : ℝ) := antitone_nat_of_succ_le hr
  have hhalf : ∀ J : ℕ, (0 : ℝ) < (1 / 2) ^ J := fun J => by positivity
  have hhalf_le : ∀ ε > (0 : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ((1 : ℝ) / 2) ^ J ≤ ε := by
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨J₀, fun J hJ => (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ).trans hJ₀.le⟩

  choose d hdc hdx using fun (t J : ℕ) =>
    exists_approx_convAll (x t J) (⟨r (t + 1), (r (t + 1)).2.1, hr t⟩ : Set.Ioc (0 : ℝ) (r t))
      (hhalf J)

  have hdC : ∀ t, ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, ∀ ρ : Set.Ioc (0 : ℝ) (r t),
      (r (t + 1) : ℝ) ≤ ρ → gaussNorm (T.coeffB (d t J - d t K)) ρ ≤ ε := by
    intro t ε hε
    obtain ⟨J₁, hJ₁⟩ := hC t ε hε
    obtain ⟨J₂, hJ₂⟩ := hhalf_le ε hε
    refine ⟨max J₁ J₂, fun J hJ K hK ρ hρ => ?_⟩
    rw [gaussNorm_ofAll_sub (hdc t J) (hdc t K)]
    have e : T.ofAll (d t J) (hdc t J) (r t) - T.ofAll (d t K) (hdc t K) (r t) =
        -(x t J - T.ofAll (d t J) (hdc t J) (r t)) + (x t J - x t K) +
          (x t K - T.ofAll (d t K) (hdc t K) (r t)) := by ring
    rw [e]
    refine (extNorm_add_add_le_max ρ _ _ _).trans (max_le ?_ (max_le ?_ ?_))
    · rw [extNorm_neg]; exact (hdx t J ρ hρ).trans (hJ₂ J (le_of_max_le_right hJ))
    · obtain ⟨h1, h2⟩ := hJ₁ J (le_of_max_le_left hJ) K (le_of_max_le_left hK)
      exact (T.extNorm_le_max _ (topRad (r t)) ρ hρ ρ.2.2 _).trans (max_le h2 h1)
    · exact (hdx t K ρ hρ).trans (hJ₂ K (le_of_max_le_right hK))

  set δ : ℕ → ℕ → T.B := fun t J => d t J - d (t + 1) J with hδdef
  have hδc : ∀ t J, T.ConvAll (δ t J) := fun t J => (hdc t J).sub (hdc (t + 1) J)
  have hδ : ∀ t, ∀ ε > 0, ∀ᶠ J in atTop, gaussNorm (T.coeffB (δ t J)) (r (t + 1)) ≤ ε := by
    intro t ε hε
    obtain ⟨J₁, hJ₁⟩ := hD t ε hε
    obtain ⟨J₂, hJ₂⟩ := hhalf_le ε hε
    refine eventually_atTop.2 ⟨max J₁ J₂, fun J hJ => ?_⟩
    rw [show (r (t + 1) : ℝ) = ((topRad (r (t + 1)) : Set.Ioc (0 : ℝ) (r (t + 1))) : ℝ) from rfl,
      gaussNorm_ofAll_sub (hdc t J) (hdc (t + 1) J)]
    have e : T.ofAll (d t J) (hdc t J) (r (t + 1)) - T.ofAll (d (t + 1) J) (hdc (t + 1) J) (r (t + 1)) =
        -T.res (hr t) (x t J - T.ofAll (d t J) (hdc t J) (r t)) +
          (T.res (hr t) (x t J) - x (t + 1) J) +
          (x (t + 1) J - T.ofAll (d (t + 1) J) (hdc (t + 1) J) (r (t + 1))) := by
      rw [map_sub, res_ofAll]; ring
    rw [e]
    refine (extNorm_add_add_le_max _ _ _ _).trans (max_le ?_ (max_le (hJ₁ J (le_of_max_le_left hJ)) ?_))
    · rw [extNorm_neg, extNorm_res]
      exact (hdx t J _ le_rfl).trans (hJ₂ J (le_of_max_le_right hJ))
    · exact (hdx (t + 1) J _ (hr (t + 1))).trans (hJ₂ J (le_of_max_le_right hJ))

  have hsel : ∀ k : ℕ, ∃ J, k ≤ J ∧ ∀ t < k, gaussNorm (T.coeffB (δ t J)) (r (t + 1)) ≤ (1 / 2) ^ k := by
    intro k
    have h1 : ∀ᶠ J in atTop, ∀ t ∈ Finset.range k,
        gaussNorm (T.coeffB (δ t J)) (r (t + 1)) ≤ (1 / 2) ^ k :=
      (Finset.range k).eventually_all.2 fun t _ => hδ t _ (hhalf k)
    obtain ⟨J, hJ1, hJ2⟩ := ((eventually_ge_atTop k).and h1).exists
    exact ⟨J, hJ1, fun t ht => hJ2 t (Finset.mem_range.2 ht)⟩
  choose Jk hJk hJδ using hsel

  set G : ℕ → T.B := fun k => d 0 (Jk k) - ∑ t ∈ Finset.range k, T.lowerPart (δ t (Jk k)) with hGdef
  have hGc : ∀ k, T.ConvAll (G k) := fun k =>
    (hdc 0 (Jk k)).sub (convAll_sum _ _ fun t _ => (hδc t (Jk k)).lowerPart)
  have hkey : ∀ s k, s ≤ k → ∀ ρ : ℝ, (r (s + 1) : ℝ) ≤ ρ → ρ ≤ r s →
      gaussNorm (T.coeffB (G k - d s (Jk k))) ρ ≤ (1 / 2) ^ k := by
    intro s k hsk ρ hρ1 hρ2
    set J := Jk k
    have hρ0 : 0 < ρ := (r (s + 1)).2.1.trans_le hρ1
    have hρ1' : ρ < 1 := hρ2.trans_lt (r s).2.2
    have h1 : ∑ t ∈ Finset.range s, δ t J = d 0 J - d s J :=
      Finset.sum_range_sub' (fun t => d t J) s
    have h2 := Finset.sum_range_add_sum_Ico (fun t => T.lowerPart (δ t J)) hsk
    have h3 : ∀ t, T.upperPart (δ t J) = δ t J - T.lowerPart (δ t J) := fun t =>
      eq_sub_of_add_eq' (T.lowerPart_add_upperPart _)
    have e : G k - d s J = ∑ t ∈ Finset.range s, T.upperPart (δ t J) -
        ∑ t ∈ Finset.Ico s k, T.lowerPart (δ t J) := by
      rw [Finset.sum_congr rfl (fun t _ => h3 t), Finset.sum_sub_distrib, h1, hGdef]
      simp only
      rw [← h2]; ring
    rw [e, sub_eq_add_neg]
    have hU := T.gaussNorm_finsetSum_le (Finset.range s) (fun t => T.upperPart (δ t J)) hρ0 hρ1'
      (hhalf k).le fun t ht => by
        have ht' := Finset.mem_range.1 ht
        refine ⟨(hδc t J).upperPart ρ hρ0 hρ1', ?_⟩
        have hle : ρ ≤ r (t + 1) := hρ2.trans (hanti (show t + 1 ≤ s by omega))
        exact (gaussNorm_upperPart_le (hδc t J) hρ0 hle (r (t + 1)).2.2).trans
          (hJδ k t (by omega))
    have hL := T.gaussNorm_finsetSum_le (Finset.Ico s k) (fun t => T.lowerPart (δ t J)) hρ0 hρ1'
      (hhalf k).le fun t ht => by
        have ht' := Finset.mem_Ico.1 ht
        refine ⟨(hδc t J).lowerPart ρ hρ0 hρ1', ?_⟩
        have hle : (r (t + 1) : ℝ) ≤ ρ := (hanti (show s + 1 ≤ t + 1 by omega)).trans hρ1
        exact (gaussNorm_lowerPart_le (hδc t J) (r (t + 1)).2.1 hle (r (t + 1)).2.2).trans
          (hJδ k t ht'.2)
    obtain ⟨hLn1, hLn2⟩ := T.convergesAt_coeffB_neg hρ0 hρ1' hL.1
    refine (T.convergesAt_coeffB_add hρ0 hρ1' hU.1 hLn1).2.trans (max_le hU.2 ?_)
    rw [hLn2]; exact hL.2

  have hGC : ∀ ρ : Set.Ioc (0 : ℝ) (r 0), ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      gaussNorm (T.coeffB (G m - G n)) ρ < ε := by
    intro ρ ε hε
    obtain ⟨s, hs1, hs2⟩ := exists_mem_annulus r hr0 ρ.2.1 ρ.2.2
    obtain ⟨J₁, hJ₁⟩ := hdC s (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := hhalf_le (ε / 2) (half_pos hε)
    refine ⟨max s (max J₁ J₂), fun m hm n hn => ?_⟩
    have hρ0 : (0 : ℝ) < ρ := ρ.2.1
    have hρ1 : (ρ : ℝ) < 1 := rad_lt_one (r 0) ρ
    have e : G m - G n = (G m - d s (Jk m)) + (d s (Jk m) - d s (Jk n)) + -(G n - d s (Jk n)) := by
      ring
    have c1 := hkey s m (le_of_max_le_left hm) ρ hs1 hs2
    have c2 := hkey s n (le_of_max_le_left hn) ρ hs1 hs2
    have hmJ : J₁ ≤ Jk m := (le_of_max_le_left (le_of_max_le_right hm)).trans (hJk m)
    have hnJ : J₁ ≤ Jk n := (le_of_max_le_left (le_of_max_le_right hn)).trans (hJk n)
    have c4 := hJ₁ (Jk m) hmJ (Jk n) hnJ ⟨ρ, ρ.2.1, hs2⟩ hs1
    have hm2 := hJ₂ m (le_of_max_le_right (le_of_max_le_right hm))
    have hn2 := hJ₂ n (le_of_max_le_right (le_of_max_le_right hn))
    have cv : ∀ b : T.B, T.ConvAll b → ConvergesAt (T.coeffB b) ρ := fun b hb => hb ρ hρ0 hρ1
    have hA := T.convergesAt_coeffB_add hρ0 hρ1 (cv (G m - d s (Jk m)) ((hGc m).sub (hdc s _)))
      (cv (d s (Jk m) - d s (Jk n)) ((hdc s _).sub (hdc s _)))
    obtain ⟨hN1, hN2⟩ := T.convergesAt_coeffB_neg hρ0 hρ1 (cv (G n - d s (Jk n)) ((hGc n).sub (hdc s _)))
    have hB := T.convergesAt_coeffB_add hρ0 hρ1 hA.1 hN1
    rw [e]
    refine lt_of_le_of_lt (hB.2.trans (max_le (hA.2.trans (max_le (c1.trans hm2) c4)) ?_))
      (half_lt_self hε)
    rw [hN2]; exact c2.trans hn2
  obtain ⟨g, hg⟩ := exists_tendsto_of_gaussNorm (T := T) (σ := r 0)
    (fun k => ⟨G k, hGc k (r 0) (r 0).2.1 (r 0).2.2⟩) hGC
  refine ⟨g, fun ε hε => ?_⟩

  have hgk : ∀ ρ : Set.Ioc (0 : ℝ) (r 0), ∀ᶠ k in atTop,
      T.extNorm (r 0) ρ (g - T.ofAll (G k) (hGc k) (r 0)) ≤ ε := by
    intro ρ
    have h1 : Tendsto (fun k => T.extNorm (r 0) ρ (g - T.ofAll (G k) (hGc k) (r 0))) atTop
        (𝓝 (T.extNorm (r 0) ρ (g - g))) :=
      ((T.continuous_extNorm ρ).tendsto _).comp (tendsto_const_nhds.sub hg)
    rw [sub_self, extNorm_zero] at h1
    exact h1.eventually (ge_mem_nhds hε)
  obtain ⟨J₁, hJ₁⟩ := hdC 0 ε hε
  obtain ⟨J₂, hJ₂⟩ := hhalf_le ε hε
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((eventually_ge_atTop J₁).and ((eventually_ge_atTop J₂).and
    ((hgk (topRad (r 0))).and (hgk ⟨r 1, (r 1).2.1, hr 0⟩)))).exists
  have hbound : ∀ ρ : Set.Ioc (0 : ℝ) (r 0), (r 1 : ℝ) ≤ ρ →
      T.extNorm (r 0) ρ (g - T.ofAll (G k) (hGc k) (r 0)) ≤ ε →
      ∀ J ≥ max J₁ J₂, T.extNorm (r 0) ρ (g - x 0 J) ≤ ε := by
    intro ρ hρ hgρ J hJ
    have e : g - x 0 J = (g - T.ofAll (G k) (hGc k) (r 0)) +
        (T.ofAll (G k - d 0 (Jk k) + (d 0 (Jk k) - d 0 J)) (((hGc k).sub (hdc 0 _)).add
          ((hdc 0 _).sub (hdc 0 J))) (r 0)) + -(x 0 J - T.ofAll (d 0 J) (hdc 0 J) (r 0)) := by
      rw [ofAll_add ((hGc k).sub (hdc 0 _)) ((hdc 0 _).sub (hdc 0 J)), ofAll_sub (hGc k) (hdc 0 _),
        ofAll_sub (hdc 0 _) (hdc 0 J)]; ring
    rw [e]
    refine (extNorm_add_add_le_max ρ _ _ _).trans (max_le hgρ (max_le ?_ ?_))
    · rw [extNorm_ofAll]
      have hρ0 : (0 : ℝ) < ρ := ρ.2.1
      have hρ1 : (ρ : ℝ) < 1 := rad_lt_one (r 0) ρ
      refine (T.convergesAt_coeffB_add hρ0 hρ1 (((hGc k).sub (hdc 0 _)) ρ hρ0 hρ1)
        (((hdc 0 _).sub (hdc 0 J)) ρ hρ0 hρ1)).2.trans (max_le ?_ ?_)
      · exact (hkey 0 k (Nat.zero_le _) ρ hρ ρ.2.2).trans (hJ₂ k hk2)
      · exact hJ₁ (Jk k) (hk1.trans (hJk k)) J (le_of_max_le_left hJ) ρ hρ
    · rw [extNorm_neg]; exact (hdx 0 J ρ hρ).trans (hJ₂ J (le_of_max_le_right hJ))
  exact ⟨max J₁ J₂, fun J hJ => ⟨hbound _ (hr 0) hk3 J hJ, hbound _ le_rfl hk4 J hJ⟩⟩
end GroundTheory.PAdicHodge.TeichLift
