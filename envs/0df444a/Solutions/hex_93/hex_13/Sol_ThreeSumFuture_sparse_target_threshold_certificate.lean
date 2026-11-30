-- Prove2me | solution 1 for ThreeSumFuture.sparse_target_threshold_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:11:03.848978+00:00
-- url     : https://prove2.me/submissions/19bc5b0e-104e-4df4-8f50-3cdcc1e5ff24

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
import Theorems.hex_52.hex_64.Thm_WeightedCacheParameters_cut_drop_schedule
import Theorems.hex_76.hex_83.Thm_WeightedCacheParameters_Hn_bounds
import Theorems.hex_24.hex_16.Thm_WeightedCacheParameters_Hn_pos
import Theorems.hex_3a.hex_4b.Thm_WeightedCacheParameters_Bn_bounds
import Theorems.hex_b7.hex_4c.Thm_WeightedCacheParameters_Qn_bounds
import Theorems.hex_de.hex_e0.Thm_WeightedCacheParameters_An_bounds
import Theorems.hex_0f.hex_fc.Thm_WeightedCacheParameters_Gn_bounds
import Theorems.hex_88.hex_2b.Thm_WeightedCacheParameters_log_yRoot_bounds
import Theorems.hex_04.hex_de.Thm_WeightedCacheParameters_log_zRoot_bounds

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace ThreeSumFuture.SparseTargetLedger
open WeightedCacheParameters
noncomputable section

def base : ℝ := 1.92027941054
def saving : ℝ := 397/1000

def bank (δ : ℝ) := Real.log bankArg - (cutSlope - 33.66*δ)*Real.log yRoot

def query (δ : ℝ) := pi1*Real.log queryArg1 + pi2*Real.log queryArg2 -
  (dropSlope + 33.66*δ)*Real.log zRoot

theorem schedule {δ : ℝ} (lo : 0≤δ) (hi : δ≤1) :
    0 < dropSlope+33.66*δ ∧
    1025*(alpha1+2*alpha2)<2*(cutSlope-33.66*δ) ∧
    (cutSlope-33.66*δ)+(dropSlope+33.66*δ)=512*pi1+1025*pi2 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [dropSlope]; linarith
  · norm_num [cutSlope,alpha1,alpha2]; linarith
  · linarith only [cut_drop_schedule]

/-- The two threshold-dependent charges with q ≤ n^(1-δ). The four
remaining charges are bounded using the original full-size input. -/
theorem rates {δ : ℝ} (lo : 0≤δ) :
    2*bank δ/Hn < base-saving*δ ∧
    ((2-δ)*Hn-Gn+2*query δ)/Hn < base-saving*δ ∧
    2*An/Hn < 7/4 ∧ (Hn+Gn)/Hn < 7/4 ∧ (2*Hn-Gn)/Hn < 7/4 ∧ (1:ℝ)<7/4 := by
  have hB : 2*Bn < base*Hn := by
    unfold base
    linarith only [Hn_bounds.1,Bn_bounds.2]
  have hQ : 2*Hn-Gn+2*Qn < base*Hn := by
    unfold base
    linarith only [Hn_bounds.2,Hn_bounds.1,Gn_bounds.1,Qn_bounds.2]
  have sB : 67.32*Real.log yRoot ≤ -saving*Hn := by
    unfold saving
    linarith only [log_yRoot_bounds.2,Hn_bounds.2]
  have sQ : -67.32*Real.log zRoot ≤ (1-saving)*Hn := by
    unfold saving
    linarith only [log_zRoot_bounds.1,Hn_bounds.1]
  have b : bank δ=Bn+33.66*δ*Real.log yRoot := by unfold bank Bn; ring
  have q : query δ=Qn-33.66*δ*Real.log zRoot := by unfold query Qn; ring
  refine ⟨(div_lt_iff₀ Hn_pos).mpr ?_,(div_lt_iff₀ Hn_pos).mpr ?_,
    (div_lt_iff₀ Hn_pos).mpr ?_,(div_lt_iff₀ Hn_pos).mpr ?_,(div_lt_iff₀ Hn_pos).mpr ?_,by norm_num⟩
  · rw [b]
    nlinarith only [hB,mul_le_mul_of_nonneg_right sB lo]
  · rw [q]
    nlinarith only [hQ,mul_le_mul_of_nonneg_right sQ lo]
  · linarith only [An_bounds.2,Hn_bounds.1]
  · linarith only [Gn_bounds.2,Hn_bounds.1]
  · linarith only [Gn_bounds.1,Hn_bounds.2]

def ledger (δ : ℝ) : List ℝ :=
  [2*bank δ/Hn, ((2-δ)*Hn-Gn+2*query δ)/Hn, 2*An/Hn,
    (Hn+Gn)/Hn, (2*Hn-Gn)/Hn, 1]

theorem below {δ γ : ℝ} (lo : 0≤δ) (first : base-saving*δ≤γ) (rest : (7:ℝ)/4≤γ) :
    ∀ e∈ledger δ, e<γ := by
  obtain ⟨b,q,a,h,g,l⟩ := rates lo
  intro e he
  simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [b.trans_le first,q.trans_le first,a.trans_le rest,h.trans_le rest,
    g.trans_le rest,l.trans_le rest]

theorem examples :
    (∀ e∈ledger (1/10000), e<1.92024) ∧
    (∀ e∈ledger (1/100000000), e<1.920279408184) := by
  constructor <;> apply below <;> norm_num [base,saving]

end
end ThreeSumFuture.SparseTargetLedger

theorem solution (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) :
    (0 < WeightedCacheParameters.dropSlope+33.66*δ ∧
      1025*(WeightedCacheParameters.alpha1+2*WeightedCacheParameters.alpha2) <
        2*(WeightedCacheParameters.cutSlope-33.66*δ) ∧
      (WeightedCacheParameters.cutSlope-33.66*δ)+(WeightedCacheParameters.dropSlope+33.66*δ) =
        512*WeightedCacheParameters.pi1+1025*WeightedCacheParameters.pi2) ∧
    (let B := Real.log WeightedCacheParameters.bankArg -
       (WeightedCacheParameters.cutSlope-33.66*δ)*Real.log WeightedCacheParameters.yRoot
     let Qc := WeightedCacheParameters.pi1*Real.log WeightedCacheParameters.queryArg1 +
       WeightedCacheParameters.pi2*Real.log WeightedCacheParameters.queryArg2 -
       (WeightedCacheParameters.dropSlope+33.66*δ)*Real.log WeightedCacheParameters.zRoot
     let h := WeightedCacheParameters.Hn
     let g := WeightedCacheParameters.Gn
     ∀ e∈([2*B/h,((2-δ)*h-g+2*Qc)/h,2*WeightedCacheParameters.An/h,
       (h+g)/h,(2*h-g)/h,1] : List ℝ),
       e < max (1.92027941054-(397/1000)*δ) (7/4)) := by
  exact ⟨ThreeSumFuture.SparseTargetLedger.schedule hδ hδ1,
    ThreeSumFuture.SparseTargetLedger.below hδ (le_max_left _ _) (le_max_right _ _)⟩
