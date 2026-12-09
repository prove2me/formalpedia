-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_allocated_pre_orientation_amplitudes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:33:02.79896+00:00
-- url     : https://prove2.me/submissions/97c59a7f-7576-46d5-a68b-bf61bbbe0dd1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2e.hex_5a.Thm_QuantumLTF_Membership_Supplement_pre_orientation_exact_finite_realization
import Theorems.hex_b9.hex_57.Thm_QuantumLTF_Membership_Supplement_pre_orientation_classical_gate_budget
import Theorems.hex_bd.hex_ed.Thm_QuantumLTF_Membership_Supplement_pre_orientation_quantum_gate_budget
import Theorems.hex_b5.hex_05.Thm_HKOT23_success_requires_positive_output_width
import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement
set_option autoImplicit false
open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout

set_option maxHeartbeats 1500000
set_option linter.all false
open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K q s : ℕ, n ≤ 2^s → (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q →
      ∀ (m : ℕ) (P : HKOT23.PureTomography (Nat.clog 2 n) m),
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        m ≤ K →
        P.HasSelectionSemantics →
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) →
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) →
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k →
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k →
        (∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 11/12 ≤ P.success u τ) →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a : ℕ) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b))
          (place : Fin (width n q a) ↪ Fin (K*s+e))
          (pp₀ : Circuit gatesRev (K*s+e)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp₀.size : ℝ) + ((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp₀.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (label : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → T)
                (amp : ({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) → ℂ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ t, (∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
                    if label g = t then Complex.normSq (amp g) else 0) = p t) ∧
                ∀ (eqv : Qubits (K*s+e) ≃
                      (({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) × Qubits (width n q a))),
                  (∀ z, (eqv z).2 = z ∘ place) →
                  (∀ z i, (eqv z).1 i = z i.1) →
                  let V := pp₀.unitary * cq.unitary (fun _ => U)
                  let ψ : EuclideanSpace ℂ (Qubits (K*s+e)) :=
                    WithLp.toLp 2 fun z =>
                      if ∀ j : Fin e, z (Fin.natAdd (K*s) j) = false then
                        ∏ k : Fin K, dirAmp s w (splitReg K s (fun i => z (i.castAdd e)) k)
                      else 0
                  ∀ g i, act V ψ (eqv.symm (g,i)) =
                    if ((split n q a) i).1 = estimateBits (x (label g)) then
                      amp g * section5_three_qex_state (q:=q) w (((split n q a) i).2)
                    else 0 := by 
  obtain ⟨Cg,hCg,quantum⟩ := pre_orientation_quantum_gate_budget C hC k
  obtain ⟨Cc,hCc,kc,postBudget⟩ := pre_orientation_classical_gate_budget C hC k
  let C' := 1+Cc+Cg/(Real.log 2)^kc
  let K' := k+kc
  have Hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc' : Cc ≤ C' := by
    have H := div_nonneg hCg.le (pow_nonneg Hlog2.le kc)
    dsimp [C']; linarith
  have hg' : Cg/(Real.log 2)^kc ≤ C' := by dsimp [C']; linarith
  refine ⟨C',hCc.trans_le hc',K',?_⟩
  intro n hn ε hε he K q s hns hq m P b τ hm hP hbnd hseed hBasis hQ hPost hW hSuccess
  have hb : 1 ≤ b := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hτ : τ < 1 := by
    change ε^2/1152 < 1
    nlinarith
  have hw : 0 < P.width := HKOT23.success_requires_positive_output_width hb P τ hτ
    (fun u hu => lt_of_lt_of_le (by norm_num : (0:ℝ)<11/12) (hSuccess u hu))
  obtain ⟨extra,cq,a,iota,u,place,pp,hU,hF,hQn,ha,hQg,hPc,hAmp⟩ :=
    pre_orientation_exact_finite_realization n K q s m hn hns P hm hP hw
  refine ⟨extra,cq,a,iota,u,place,pp,hU,hF,hQn,?_,?_,?_⟩
  · have Hcast : (cq.gateCount:ℝ) ≤ (P.seedBits:ℝ)+(P.selection.size:ℝ) := by exact_mod_cast hQg
    have HS : (cq.gateCount:ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) :=
      Hcast.trans (by simpa only [add_comm] using hQ)
    have H := quantum n hn ε hε he m cq.gateCount hbnd HS
    have hln : Real.log 2 ≤ Real.log (n:ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlnn : 0 ≤ Real.log (n:ℝ) := Hlog2.le.trans hln
    have hFactor : 0 ≤ (n:ℝ)/ε^2*(1+Real.log (1/ε))*Real.log n^k := by
      have h := Real.log_nonneg ((one_le_div hε).mpr he.le)
      positivity
    have hFactor' : (n:ℝ)/ε^2*(1+Real.log (1/ε))*Real.log n^k =
         ((n:ℝ)/ε^2*(1+Real.log (1/ε)))*Real.log n^k := rfl
    have hPow := pow_le_pow_left₀ Hlog2.le hln kc
    have hNorm : 0 < Real.log 2^kc := pow_pos Hlog2 _
    have H1 : Cg = (Cg/Real.log 2^kc)*Real.log 2^kc := by field_simp
    calc
      _ ≤ Cg*(n/ε^2)*(1+Real.log (1/ε))*Real.log n^k := H
      _ = (Cg/Real.log 2^kc)*((n:ℝ)/ε^2*(1+Real.log (1/ε))*Real.log n^k)*Real.log 2^kc := by
        conv_lhs => rw [H1]
        ring
      _ ≤ C'*((n:ℝ)/ε^2*(1+Real.log (1/ε))*Real.log n^k)*Real.log n^kc := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hg' hFactor) hPow hNorm.le (by positivity)
      _ = _ := by dsimp [K']; rw [pow_add]; ring
  · have hD : 1 ≤ 2^b := Nat.succ_le_of_lt (by positivity)
    have hb' : b.pred.succ = b := Nat.succ_pred_eq_of_pos hb
    have hnd : 2^b ≤ 2*n := by
      have H : 2^b.pred < n := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega)
      rw [← hb',pow_succ]
      omega
    have hA : (a:ℝ) ≤ C*(1+Real.log (((2^b:ℕ):ℝ)/(ε^2/1152)))^k := by
      have H : (a:ℝ) ≤ (P.width:ℝ)+(P.fractionalBits:ℝ) := by
        have hA : a ≤ P.width+P.fractionalBits := by omega
        exact_mod_cast hA
      exact H.trans (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hW)
    have H := postBudget n a (2^b) P.post.size ε hn hε he hD hnd
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hPost) hA
    have hx : 1 ≤ (n:ℝ)/ε := by
      apply (le_div_iff₀ hε).mpr
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hp : (pp.size:ℝ) ≤ ((1+P.post.size+
      (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2))+3*(n*(a+1))) : ℕ):ℝ) := by exact_mod_cast hPc
    refine le_trans (add_le_add hp (le_refl _)) (H.trans ?_)
    exact mul_le_mul hc' (pow_le_pow_right₀ hx (by dsimp [K']; omega)) (by positivity) (hCc.le.trans hc')
  · intro w hw U hU
    obtain ⟨hu,hu_i,hUnit,hTranscript⟩ := hAmp w hw U hU
    exact ⟨hu,hu_i,hSuccess (u w) hu,hUnit,hTranscript⟩
