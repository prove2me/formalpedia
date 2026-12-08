-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_bulk_fixed_point_trace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T12:26:51.46819+00:00
-- url     : https://prove2.me/submissions/35c73c3d-0a7a-45a0-81f6-5761f7887895
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
import Theorems.hex_1d.hex_64.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_threshold_accuracy
import Theorems.hex_0a.hex_8a.Thm_QuantumLTF_Membership_Supplement_qht_execute_fixed_point_threshold
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal Section5Verified.HermiteArithmetic
open HermiteIntegerEvaluator QuantumLTF.Membership.Supplement
set_option autoImplicit false

private theorem legal_degree (D q k : ℕ) (hD : 2 ≤ D) (hq : 16*D ≤ 2^q) (hk : k < D) :
    4 ≤ q ∧ k+1 ≤ 2^(q-4) := by
  have H : 4 ≤ q := by
    by_contra! h
    have Hpow : 2^q ≤ 2^3 := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega)
    norm_num at Hpow
    omega
  have E : 2^q = 16*2^(q-4) := by
    conv_lhs => rw [show q = 4+(q-4) by omega]
    rw [pow_add]
    norm_num
  have hD' : D ≤ 2^(q-4) := by omega
  exact ⟨H,by omega⟩

theorem solution :
    ∀ (K : ℕ) (B η γ : ℝ), 0 < B → 0 < η → 0 < γ → γ ≤ 1/(10*B) →
      (∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) →
      ∃ (A W M : ℕ), ∀ D q : ℕ, 2 ≤ D → 16*D ≤ 2^q →
        ∀ δ : ℝ, (2:ℝ)⁻¹^q ≤ δ → δ < 1/2 →
          ∃ (b r : ℕ) (is : List Section5Verified.HermiteArithmetic.Instruction) (out : ℕ)
            (T : Fin D → Qubits q → ℕ),
            3 ≤ r ∧ q ≤ r*2 ∧ b ≤ r*2 ∧ b ≤ A*(q+1) ∧ r*2+1 ≤ W*(q+1) ∧
            is.length ≤ M*(q+1) ∧
            ∀ (k : Fin D) (z : Qubits q),
              let w := (q+(k.val+1).log2)/2+2
              2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) →
                T k z ≤ 2^b ∧
                |2*(T k z:ℝ)/(2:ℝ)^b-1 -
                  Real.sqrt (((2:ℝ)^w)*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤ γ*η*δ ∧
                ∀ coins : Qubits b,
                  let u := Section5Verified.HermiteArithmetic.initial k.val z coins
                  Section5Verified.HermiteArithmetic.safe (r*2) u is ∧
                    Section5Verified.HermiteArithmetic.run u is out =
                      if T k z ≤ bitsValue coins then 1 else 0 := by
  intro K B η γ hB hη hγ hγB hProfile
  obtain ⟨L,a,b,c,e,F,hAccuracy⟩ := qht_fixed_point_threshold_accuracy K B η γ hB hη hγ hγB hProfile
  obtain ⟨W,M,hExec⟩ := qht_execute_fixed_point_threshold K c e F γ hγ
  refine ⟨c+e,W,M,?_⟩
  intro D q hD hq δ hδ hδ'
  have hg := (legal_degree D q 0 hD hq (by omega)).1
  let N := 4*(a*q+b)
  let n := L+N
  let p := c*q+e
  let C := constants q p n K γ
  obtain ⟨hp,hn,hN,hε,H⟩ := hAccuracy q hg
  obtain ⟨r,code,out,hr,hqr,hpr,hWr,hLen,hCode⟩ := hExec q p n hg hN hp hε le_rfl hn
  have hpBudget : p ≤ (c+e)*(q+1) := by unfold p; nlinarith
  refine ⟨p,r,code,out,(fun k z => threshold K q p C k (bitsValue z)),
    hr,hqr,hpr,hpBudget,hWr,hLen,?_⟩
  intro k z w hz
  have hk := (legal_degree D q k hD hq k.isLt).2
  obtain ⟨hT,hE⟩ := H k z hk
  have hd : ((2:ℝ)^q)⁻¹ ≤ δ := by simpa only [inv_pow] using hδ
  exact ⟨hT,hE.trans (mul_le_mul_of_nonneg_left hd (by positivity)),fun coins => hCode k z coins hk⟩
