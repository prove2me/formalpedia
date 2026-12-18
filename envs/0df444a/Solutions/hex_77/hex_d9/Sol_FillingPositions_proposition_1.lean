-- Prove2me | solution 1 for FillingPositions.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:33:42.49117+00:00
-- url     : https://prove2.me/submissions/0ca44bc8-e1a9-47e9-8960-2b1d739ed176

import Theorems.hex_01.hex_bb.Thm_FillingPositions_theorem_1
import Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
open FillingPositions Finset
private lemma cdf_sum {N : ℕ} (f : Fin N → ℝ) (k : Fin N) :
    ∑ i ∈ Iic k, f i = cdf f k := by
  have e : Iic k = univ.filter (fun i : Fin N => i.val ≤ k.val) := by
    apply Finset.ext
    intro i
    simp only [mem_Iic,mem_filter,mem_univ,true_and]
    rfl
  rw [e,cdf]

private lemma common_mass {N : ℕ} (f c : Fin N → ℝ) (k : Fin N) :
    ∑ i ∈ Iic k, commonLotteryOf c i k * f i = c k * cdf f k := by
  rw [← cdf_sum, mul_sum]
  exact sum_congr rfl fun i hi => by simp [commonLotteryOf,mem_Iic.mp hi]

theorem solution {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (hconv : ConvexOnGrid (gridPt N) (fun i => 1 / cdf f i))
    (V : (Fin N → ℝ) → ℝ) (hV : UpperSemicontinuousOn V (nonnegOrthant N)) (D : ℝ) (hD : 0 < D) :
    (∃ s ∈ budgetSet f g D, ∀ s' ∈ budgetSet f g D, V s' ≤ V s) ∧
    ∀ s ∈ budgetSet f g D, (∀ s' ∈ budgetSet f g D, V s' ≤ V s) →
      IsCommonLottery (commonLotteryOf (fun k => s k / (D * cdf f k))) ∧
      acceptedMass f D (commonLotteryOf (fun k => s k / (D * cdf f k))) = s ∧
      IsOptimal V f g D (commonLotteryOf (fun k => s k / (D * cdf f k))) := by
  have hF (k : Fin N) : 0 < cdf f k := sum_pos' (fun i _ => (hf.1 i).le) ⟨k,by simp,hf.1 k⟩
  have hd : 0 < (N:ℝ)-1 := by apply sub_pos.mpr; exact_mod_cast (show 1 < N by omega)
  let C := fun s : Fin N → ℝ => fun k : Fin N => s k / (D * cdf f k)
  have col (p : Fin N → ℝ) (k : Fin N) : acceptedMass f D (commonLotteryOf p) k = D * (p k * cdf f k) :=
    congrArg (D * ·) (common_mass f p k)
  have ex (p : Fin N → ℝ) (k : Fin N) :
      ∑ i ∈ Iic k, commonLotteryOf p i k * f i = ∑ i, commonLotteryOf p i k * f i :=
    sum_subset (subset_univ _) fun i _ hi => by simp [commonLotteryOf,show ¬ i ≤ k from fun h => hi (mem_Iic.mpr h)]
  have realises (s) (hs : s ∈ budgetSet f g D) : IsCommonLottery (commonLotteryOf (C s)) ∧
      acceptedMass f D (commonLotteryOf (C s)) = s ∧ IsFeasible f g D (commonLotteryOf (C s)) := by
    have hn (k) : 0 ≤ C s k := div_nonneg (hs.1 k) (mul_pos hD (hF k)).le
    have hsum : ∑ k, C s k ≤ 1 := by
      have e (k) : C s k = (s k / cdf f k)/D := by dsimp [C]; ring
      simp_rw [e]; rw [← sum_div,div_le_one hD]; exact hs.2.2
    have eq (k) : acceptedMass f D (commonLotteryOf (C s)) k = s k := by
      rw [col]; dsimp [C]; field_simp [(hF k).ne']
    refine ⟨⟨C s,⟨hn,hsum⟩,rfl⟩,funext eq,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
    · intro i k
      simp only [commonLotteryOf]; split <;> simp [hn]
    · intro i j
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast mem_Ici.mp hk) hd.le))
      simp only [commonLotteryOf,if_pos (mem_Ici.mp hk)]; split <;> simp [hn]
    · intro i
      exact le_trans (sum_le_sum fun k _ => by simp only [commonLotteryOf]; split <;> simp [hn]) hsum
    · intro i k hk; simp [commonLotteryOf,not_le.mpr hk]
    · intro k
      rw [← ex]; exact (eq k).le.trans (hs.2.1 k)
  obtain ⟨pool,opt⟩ := theorem_1 hN f g hf hg hconv
  have inBudget (a : Mechanism N) (ha : IsFeasible f g D a) : acceptedMass f D a ∈ budgetSet f g D := by
    obtain ⟨_,hc,⟨p,hp,rfl⟩,hm⟩ := pool D hD a ha
    rw [← hm]
    refine ⟨fun k => ?_,fun k => ?_,?_⟩
    · rw [col]; exact mul_nonneg hD.le (mul_nonneg (hp.1 k) (hF k).le)
    · unfold acceptedMass; rw [ex]; exact hc.2 k
    · have e (k) : acceptedMass f D (commonLotteryOf p) k / cdf f k = D * p k := by rw [col]; field_simp [(hF k).ne']
      simp_rw [e]; rw [← mul_sum]; simpa using mul_le_mul_of_nonneg_left hp.2 hD.le
  obtain ⟨a,ha,_⟩ := opt V hV D hD
  refine ⟨⟨_,inBudget a ha.1,?_⟩,?_⟩
  · intro s hs
    obtain ⟨_,eq,feas⟩ := realises s hs
    rw [← eq]; exact ha.2 _ feas
  · intro s hs hm
    obtain ⟨cl,eq,feas⟩ := realises s hs
    refine ⟨cl,eq,feas,?_⟩
    intro b hb
    rw [show acceptedMass f D (commonLotteryOf (fun k => s k / (D*cdf f k))) = s from eq]
    exact hm _ (inBudget b hb)
