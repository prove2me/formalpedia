-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperEq_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:09:57.254451+00:00
-- url     : https://prove2.me/submissions/92a0af03-decc-4480-8c26-3b506f33e155

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqPoly_isCompact' (T : TFDP) : IsCompact T.seqPoly := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : T.seqPoly = {x | x T.root = 1} ∩ (⋂ j, {x | x (T.parent j) = ∑ σ ∈ T.acts j, x σ}) ∩
        ⋂ σ, {x | 0 ≤ x σ} := by
      ext x; simp [TFDP.seqPoly, and_assoc]
    rw [this]
    refine IsClosed.inter (IsClosed.inter ?_ (isClosed_iInter fun j => ?_)) (isClosed_iInter fun σ => ?_)
    · exact isClosed_eq (continuous_apply _) continuous_const
    · exact isClosed_eq (continuous_apply _) (continuous_finsetSum _ fun σ _ => continuous_apply σ)
    · exact isClosed_le continuous_const (continuous_apply _)
  · refine (Metric.isBounded_Icc (0 : Fin T.m → ℝ) 1).subset ?_
    intro x hx
    have hroot : ∀ σ, x σ ≤ 1 := by
      -- sequence-form bound: every coordinate is at most the root coordinate
      intro σ
      have key : ∀ n, ∀ σ, T.depth σ ≤ n → x σ ≤ 1 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro σ hσ
          rcases hd : T.dec σ with _ | j
          · rw [(T.dec_eq_none_iff σ).1 hd, hx.1]
          · have hp := hx.2.1 j
            have hmem : σ ∈ T.acts j := by simp [TFDP.acts, hd]
            have h1 : x σ ≤ ∑ τ ∈ T.acts j, x τ :=
              Finset.single_le_sum (fun τ _ => hx.2.2 τ) hmem
            have h2 : x (T.parent j) ≤ 1 :=
              ih _ (lt_of_lt_of_le (T.depth_lt σ j hd) hσ) _ le_rfl
            linarith
      exact key _ σ le_rfl
    exact ⟨fun σ => hx.2.2 σ, fun σ => hroot σ⟩

theorem seqProperEq_exists' (Γ : EFG) (h : ∀ ε : ℝ, 0 < ε → ∃ x, Γ.IsEpsSeqProperEq ε x) :
    ∃ x, Γ.IsSeqProperEq x := by
  have hpos : ∀ t : ℕ, (0 : ℝ) < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose x hx using fun t : ℕ => h _ (hpos t)
  have hK : IsCompact (Set.univ.pi fun i => (Γ.T i).seqPoly) :=
    isCompact_univ_pi fun i => seqPoly_isCompact' (Γ.T i)
  have hmem : ∀ t, x t ∈ Set.univ.pi fun i => (Γ.T i).seqPoly :=
    fun t i _ => (hx t i).1
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨a, x ∘ φ, fun t => 1 / ((φ t : ℝ) + 1), fun t => hpos _, ?_, hlim, fun t => hx (φ t)⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

end ProperEqExtensive.Sec4

open ProperEqExtensive Filter Topology in
theorem solution (Γ : EFG) (h : ∀ ε : ℝ, 0 < ε → ∃ x, Γ.IsEpsSeqProperEq ε x) :
    ∃ x, Γ.IsSeqProperEq x :=
  ProperEqExtensive.Sec4.seqProperEq_exists' Γ h
