-- Prove2me | solution 1 for FoundationsRL.EluderUCB.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:31:24.742468+00:00
-- url     : https://prove2.me/submissions/5d597c25-baef-4b99-a1dc-7915c154dbd9

import Mathlib
import Definitions.hex_6a.hex_1c.Def_FoundationsRL_EluderUCB_edim
import Definitions.hex_ca.hex_f4.Def_FoundationsRL_EluderUCB_meanReward
import Definitions.hex_6d.hex_1f.Def_FoundationsRL_EluderUCB_IsStructuredBanditProcess
import Definitions.hex_be.hex_d2.Def_FoundationsRL_EluderUCB_regret
import Definitions.hex_25.hex_ea.Def_FoundationsRL_EluderUCB_IsGeneralizedUCBRun
import Theorems.hex_4d.hex_c3.Thm_FoundationsRL_EluderUCB_lemma_10_realized
import Theorems.hex_98.hex_1c.Thm_FoundationsRL_EluderUCB_regret_le_sum_width
import Theorems.hex_54.hex_32.Thm_FoundationsRL_EluderUCB_sum_width_le

open MeasureTheory ProbabilityTheory FoundationsRL.EluderUCB
open scoped ENNReal

universe u v

namespace MainGlue

lemma edim_ge_one {Act : Type*} (F : Set (Act → ℝ)) {g : Act → ℝ} (hg : g ∈ F) (ε : ℝ) :
    (1 : ℕ∞) ≤ edim F ε := by
  unfold edim edimFstar
  exact le_trans le_sup_right
    (le_iSup₂ (f := fun g (_ : g ∈ F) => (⨆ (ε' : ℝ) (_ : ε ≤ ε'), edimRaw F g ε') ⊔ 1) g hg)

lemma edim_singleton_le {Act : Type*} (g : Act → ℝ) {ε : ℝ} (hε : 0 < ε) :
    edim ({g} : Set (Act → ℝ)) ε ≤ 1 := by
  unfold edim edimFstar
  refine iSup₂_le fun f hf => ?_
  refine sup_le (iSup₂_le fun ε' hε' => ?_) le_rfl
  unfold edimRaw
  refine iSup_le fun d => iSup_le fun π => iSup_le fun hπ => ?_
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · exfalso
    obtain ⟨f', hf', hlt, -⟩ := hπ ⟨0, hd⟩
    rw [Set.mem_singleton_iff] at hf hf'
    subst hf hf'
    simp at hlt
    linarith

lemma width_singleton_toReal_nonpos {Act : Type*} (g : Act → ℝ) (β : ℝ) (π : ℕ → Act) (t : ℕ)
    (p : Act) : (width ({g} : Set (Act → ℝ)) g β π t p).toReal ≤ 0 := by
  apply EReal.toReal_nonpos
  unfold width
  refine iSup₂_le fun f hf => ?_
  rw [Set.mem_singleton_iff.1 hf.1]
  simp

lemma ennreal_sqrt_eight_le (X : ℝ≥0∞) :
    (ENNReal.ofReal 8 * X) ^ (1 / 2 : ℝ) ≤ 3 * X ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  gcongr
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  have : (8 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num
  calc ENNReal.ofReal ((8 : ℝ) ^ (1 / 2 : ℝ)) ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal this
    _ = 3 := by simp

end MainGlue

open MainGlue

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} {Act : Type v} {mΩ : MeasurableSpace Ω} [MeasurableSpace Act]
      (P : Measure Ω) [IsProbabilityMeasure P] (𝓗 : Filtration ℕ mΩ)
      (M : Kernel Act ℝ) [IsMarkovKernel M] (_ : ∀ p, M p (Set.Icc (0 : ℝ) 1)ᶜ = 0)
      (F : Set (Act → ℝ)) (_ : F.Finite)
      (_ : ∀ f ∈ F, Measurable f ∧ ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
      (_ : meanReward M ∈ F) (T : ℕ) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1)
      (π : ℕ → Ω → Act) (r : ℕ → Ω → ℝ) (fhat : ℕ → Ω → Act → ℝ)
      (_ : IsStructuredBanditProcess P 𝓗 M T π r)
      (_ : ∀ᵐ ω ∂P, IsGeneralizedUCBRun F (8 * Real.log (F.ncard / δ)) T
        (fun i => π i ω) (fun i => r i ω) (fun t => fhat t ω)),
      P {ω | ¬ ENNReal.ofReal (regret (meanReward M) T (fun i => π i ω)) ≤
          ENNReal.ofReal C * ⨅ (ε : ℝ) (_ : 0 < ε),
            (((edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal (Real.log (F.ncard / δ))) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal (ε * T))} ≤ ENNReal.ofReal δ ∧
      (⨅ (ε : ℝ) (_ : 0 < ε),
          (((edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal (Real.log (F.ncard / δ))) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (ε * T))) ≤
        ENNReal.ofReal C *
          ((edim F ((T : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ≥0∞) * (T : ℝ≥0∞) *
            ENNReal.ofReal (Real.log (F.ncard / δ))) ^ (1 / 2 : ℝ) := by
  obtain ⟨C1, hC1, hsw⟩ := sum_width_le.{v}
  refine ⟨3 * C1 + 3, by positivity, ?_⟩
  intro Ω Act mΩ _ P _ 𝓗 M _ hM F hfin hF hstar T δ hδ hδ1 π r fhat hproc hrun
  set L := Real.log (F.ncard / δ) with hL
  set fs := meanReward M with hfs
  have hncard : 1 ≤ F.ncard := by
    rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero hfin]
    exact Set.nonempty_iff_ne_empty.1 ⟨_, hstar⟩
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ F.ncard := by exact_mod_cast hncard
    linarith
  have hC0 : ENNReal.ofReal (3 * C1 + 3) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]; linarith
  -- dichotomy: singleton class, or at least two functions
  by_cases hone : F.ncard = 1
  · obtain ⟨g, hg⟩ := Set.ncard_eq_one.1 hone
    have hgfs : g = fs := by
      have := hstar; rw [hg, Set.mem_singleton_iff] at this; exact this.symm
    have hFeq : F = {fs} := by rw [hg, hgfs]
    subst hFeq
    constructor
    · -- regret is nonpositive on the good event
      have h10 := lemma_10_realized P 𝓗 M hM {fs} hfin hF hstar T δ hδ π r fhat hproc
        (hrun.mono fun ω h t ht => (h t ht).1)
      refine le_trans (measure_mono_ae ?_) h10
      filter_upwards [hrun] with ω hrunω hω
      intro hcon
      obtain ⟨hmem, hsub⟩ := hcon
      have hreg := regret_le_sum_width {fs} hfin (fun f hf => (hF f hf).2) _ fs T
        (fun i => π i ω) (fun i => r i ω) (fun t => fhat t ω) hrunω hmem hsub
      have : regret fs T (fun i => π i ω) ≤ 0 := hreg.trans
        (Finset.sum_nonpos fun t _ => width_singleton_toReal_nonpos _ _ _ _ _)
      exact hω (by rw [ENNReal.ofReal_of_nonpos this]; exact bot_le)
    · -- deterministic: the dimension is one at every positive scale
      have hE1 : ∀ ε : ℝ, 0 < ε → (edim ({fs} : Set (Act → ℝ)) ε : ℝ≥0∞) = 1 := by
        intro ε hε
        have h1 := edim_singleton_le fs hε
        have h2 := edim_ge_one ({fs} : Set (Act → ℝ)) (Set.mem_singleton fs) ε
        have : edim ({fs} : Set (Act → ℝ)) ε = 1 := le_antisymm h1 h2
        rw [this]; simp
      have hX : (⨅ (ε : ℝ) (_ : 0 < ε),
          (((edim ({fs} : Set (Act → ℝ)) ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal (ε * T))) ≤ ((T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
        refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
        have hpos : (0 : ℝ) < η / (T + 1) := by positivity
        refine (iInf₂_le _ hpos).trans ?_
        rw [hE1 _ hpos, one_mul]
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
        simp only [ENNReal.coe_toReal]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ η := η.2
        nlinarith
      rcases Nat.eq_zero_or_pos T with hT | hT
      · refine hX.trans ?_
        subst hT; simp
      · have hpos : (0 : ℝ) < (T : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
        rw [hE1 _ hpos, one_mul]
        refine hX.trans ?_
        calc ((T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ)
            = 1 * ((T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) := (one_mul _).symm
          _ ≤ ENNReal.ofReal (3 * C1 + 3) * ((T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hn2 : 2 ≤ F.ncard := by omega
    have hL2 : Real.log 2 ≤ L := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hδ]
      have : (2 : ℝ) ≤ F.ncard := by exact_mod_cast hn2
      nlinarith
    have hlog2 := Real.log_two_gt_d9
    have hβ1 : 1 ≤ 8 * L := by linarith
    constructor
    · have h10 := lemma_10_realized P 𝓗 M hM F hfin hF hstar T δ hδ π r fhat hproc
        (hrun.mono fun ω h t ht => (h t ht).1)
      refine le_trans (measure_mono_ae ?_) h10
      filter_upwards [hrun] with ω hrunω hω
      intro hcon
      obtain ⟨hmem, hsub⟩ := hcon
      have hreg := regret_le_sum_width F hfin (fun f hf => (hF f hf).2) _ fs T
        (fun i => π i ω) (fun i => r i ω) (fun t => fhat t ω) hrunω hmem hsub
      apply hω
      rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
      refine le_iInf fun ε => ?_
      rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
      refine le_iInf fun hε => ?_
      have h1 := hsw F (fun f hf => (hF f hf).2) fs hstar (8 * L) hβ1 T (fun i => π i ω) ε hε
      refine (ENNReal.ofReal_le_ofReal hreg).trans (h1.trans ?_)
      have hsplit : ENNReal.ofReal (8 * L) * (edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) =
          ENNReal.ofReal 8 * ((edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal L) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; ring
      rw [hsplit]
      set X := ((edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ)
      set Y := ENNReal.ofReal (ε * T)
      calc ENNReal.ofReal C1 * ((ENNReal.ofReal 8 *
              ((edim F ε : ℝ≥0∞) * (T : ℝ≥0∞) * ENNReal.ofReal L)) ^ (1 / 2 : ℝ) + Y)
          ≤ ENNReal.ofReal C1 * (3 * X + 3 * Y) := by
            gcongr
            · exact ennreal_sqrt_eight_le _
            · calc Y = 1 * Y := (one_mul _).symm
                _ ≤ 3 * Y := by gcongr; norm_num
        _ = ENNReal.ofReal (3 * C1) * (X + Y) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; simp; ring
        _ ≤ ENNReal.ofReal (3 * C1 + 3) * (X + Y) := by
            gcongr; linarith
    · rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        refine (iInf₂_le 1 one_pos).trans ?_
        simp
      · have hpos : (0 : ℝ) < (T : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
        refine (iInf₂_le _ hpos).trans ?_
        set E := (edim F ((T : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ≥0∞)
        set X := (E * (T : ℝ≥0∞) * ENNReal.ofReal L) ^ (1 / 2 : ℝ)
        have hE : 1 ≤ E := by
          have := ENat.toENNReal_le.2 (edim_ge_one F hstar ((T : ℝ) ^ (-(1 / 2) : ℝ)))
          rw [ENat.toENNReal_one] at this
          exact this
        -- ε T = √T ≤ 2 X
        have hTsq : (T : ℝ) ^ (-(1 / 2) : ℝ) * T = (T : ℝ) ^ (1 / 2 : ℝ) := by
          have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
          rw [← Real.rpow_add_one hT0.ne']; norm_num
        have hY : ENNReal.ofReal ((T : ℝ) ^ (-(1 / 2) : ℝ) * T) ≤ 2 * X := by
          rw [hTsq]
          have hX4 : ENNReal.ofReal ((T : ℝ) / 4) ≤ E * (T : ℝ≥0∞) * ENNReal.ofReal L := by
            calc ENNReal.ofReal ((T : ℝ) / 4) = 1 * (T : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
                  rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                  ring_nf
              _ ≤ E * (T : ℝ≥0∞) * ENNReal.ofReal L := by
                  gcongr; linarith
          have := ENNReal.rpow_le_rpow hX4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          refine le_trans ?_ (mul_le_mul' le_rfl this)
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.div_rpow (by positivity) (by norm_num)]
          have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow]
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h4]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          apply le_of_eq; congr 1; ring
        calc X + ENNReal.ofReal ((T : ℝ) ^ (-(1 / 2) : ℝ) * T) ≤ X + 2 * X := by gcongr
          _ = 3 * X := by ring
          _ = ENNReal.ofReal 3 * X := by simp
          _ ≤ ENNReal.ofReal (3 * C1 + 3) * X := by
              gcongr; linarith
