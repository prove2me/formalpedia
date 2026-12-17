-- Prove2me | solution 1 for AdvFaultPCP.claim_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:41:28.236492+00:00
-- url     : https://prove2.me/submissions/f3411fcc-19df-4cf6-bef6-2e1ddcb76466

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Theorems.hex_e4.hex_76.Thm_AdvFaultPCP_lemma_2_22

set_option autoImplicit false

open AdvFaultPCP
/-- Claim 5.6 (proof of Theorem 5.1, Item 1; arXiv:2608.16860v1, p. 59), stated over the objects
of the proof. Let `C_T` be the constant of the time bounds of Theorem 4.1. Suppose (48)
`((R̃¹)', Ẽ¹_run, D̃_in, D̃_in, (Ẽ¹)'_det)` is a mending fault-detecting gadget in the sense of
Definition 5.4 for the identity on `F_r^{K_in}`, and (49) `(R̃², Ẽ²_run, D̃_in, D̃_out, Ẽ²_det)` is
a fault-detecting gadget in the sense of Definition 5.4 for `R̄(·) : F_r^{K_in} → F_r^{K_out}`,
both on `q`-ary dits `Ñ` with `|Ñ| ≤ 3(u+1)n^u` (`D̃_α = (C(q,u,n,k,K_α), Enc, 2^{[n]^u}|_{≥λ̃_α})`),
the output dits of `(R̃¹)'` being the input dits of `R̃²`, with time `T̃¹ + 2` and `T̃²`, where
`T̃¹ ≤ C_T · 16 log r · u⁴n²(log n)²` and `T̃² ≤ C_T · max(T̄, 1) · u⁴n²(log n)²` (Theorem 4.1,
Item 1, applied to `R̄¹` of time `≤ 16 log r` and to `R̄`). Then the sequential composition
(50) `(R̃ = R̃² ∘ (R̃¹)', Ẽ²_run ⊔ Ẽ¹_run, D̃_in, D̃_out, Ẽ²_det ⊔ (Ẽ¹)'_det)` is a mending
fault-detecting gadget for `R̄(·)` (Definition 5.4) using space `Ñ` (`≤ 3(u+1)n^u`) and time
`T̃¹ + 2 + T̃² ≤ O((T̄ + log r) u⁴ n² (log n)²)`, with a constant depending only on `C_T`. -/
theorem solution (CT : ℝ) (hCT : 0 < CT) : ∃ Cc : ℝ, 0 < Cc ∧
    ∀ (Fr Fq : Type) [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
      (ι Kin Kout Nt : Type) [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt]
      (u n Tbar : ℕ), 1 ≤ u → 2 ≤ n →
      ∀ (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
        (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (lamIn lamOut : ℝ) (Rbar : (Kin → Fr) → (Kout → Fr))
        (R1 R2 : Circuit Fq Nt) (e1 e2 e3 : ι → Nt)
        (E1run E1det E2run E2det : Set (Finset (Nt × ℕ))),
        Fintype.card Nt ≤ 3 * (u + 1) * n ^ u →
        WithinTimes E1run R1.T → WithinTimes E1det R1.T →
        WithinTimes E2run R2.T → WithinTimes E2det R2.T →
        IsFDGadget R1 e1 e2 E1run (DCode.ofSub (Fr := Fr) EncIn lamIn)
          (DCode.ofSub (Fr := Fr) EncIn lamIn) E1det {fun x => x} →
        IsMending R1 e1 e2 E1run (DCode.ofSub (Fr := Fr) EncIn lamIn) E1det {fun x => x} →
        IsFDGadget R2 e2 e3 E2run (DCode.ofSub (Fr := Fr) EncIn lamIn)
          (DCode.ofSub (Fr := Fr) EncOut lamOut) E2det {Rbar} →
        (R1.T : ℝ) ≤ CT * (16 * Real.logb 2 (Fintype.card Fr)) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 *
          (Real.logb 2 n) ^ 2 + 2 →
        (R2.T : ℝ) ≤ CT * max (Tbar : ℝ) 1 * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (Real.logb 2 n) ^ 2 →
        IsFDGadget (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run)
            (DCode.ofSub (Fr := Fr) EncIn lamIn) (DCode.ofSub (Fr := Fr) EncOut lamOut)
            (E1det ∪ shiftFam R1.T E2det) {Rbar} ∧
          IsMending (Circuit.seqComp R1 R2) e1 e3 (E1run ∪ shiftFam R1.T E2run)
            (DCode.ofSub (Fr := Fr) EncOut lamOut) (E1det ∪ shiftFam R1.T E2det) {Rbar} ∧
          ((Circuit.seqComp R1 R2).T : ℝ) ≤
            Cc * ((Tbar : ℝ) + Real.logb 2 (Fintype.card Fr)) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 *
              (Real.logb 2 n) ^ 2 := by
  refine ⟨17 * CT + 2, by positivity, ?_⟩
  intro Fr Fq _ _ _ _ _ ι Kin Kout Nt _ _ _ _ u n Tbar hu hn Cin Cout EncIn EncOut lamIn lamOut
    Rbar R1 R2 e1 e2 e3 E1run E1det E2run E2det _ hw1 hw1' hw2 hw2' h1 hm1 h2 hT1 hT2
  have hset : {o | ∃ o1 ∈ ({fun x => x} : Set ((Kin → Fr) → (Kin → Fr))),
      ∃ o2 ∈ ({Rbar} : Set ((Kin → Fr) → (Kout → Fr))), o = o2 ∘ o1} = {Rbar} := by
    ext o
    simp [Function.comp_def]
  have hc := AdvFaultPCP.lemma_2_22 R1 R2 e1 e2 e3 E1run E1det E2run E2det
    (DCode.ofSub (Fr := Fr) EncIn lamIn) (DCode.ofSub (Fr := Fr) EncIn lamIn)
    (DCode.ofSub (Fr := Fr) EncOut lamOut) {fun x => x} {Rbar} hw1 hw1' hw2 hw2' h1 h2
  rw [hset] at hc
  refine ⟨hc.1, hc.2 hm1, ?_⟩
  have hT : ((Circuit.seqComp R1 R2).T : ℝ) = R1.T + R2.T := by
    simp [Circuit.seqComp]
  rw [hT]
  have hcard : (2 : ℝ) ≤ (Fintype.card Fr : ℝ) := by
    have := Fintype.one_lt_card (α := Fr)
    exact_mod_cast this
  have hL1 : 1 ≤ Real.logb 2 (Fintype.card Fr) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hcard
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hn2
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu4 : (1 : ℝ) ≤ (u : ℝ) ^ 4 := one_le_pow₀ hu1
  have hn22 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hl2 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := one_le_pow₀ hlogn
  set L := Real.logb 2 (Fintype.card Fr) with hL
  set P := (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 with hP
  have hP1 : 1 ≤ P := by
    have h12 : (1 : ℝ) ≤ (u : ℝ) ^ 4 * (n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hu4 hn22
    exact one_le_mul_of_one_le_of_one_le h12 hl2
  have hTb : (0 : ℝ) ≤ (Tbar : ℝ) := Nat.cast_nonneg _
  have hmax : max (Tbar : ℝ) 1 ≤ Tbar + L := max_le (by linarith) (by linarith)
  have hT1' : (R1.T : ℝ) ≤ 16 * CT * L * P + 2 := by
    have : CT * (16 * L) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 =
        16 * CT * L * P := by rw [hP]; ring
    linarith
  have hT2' : (R2.T : ℝ) ≤ CT * max (Tbar : ℝ) 1 * P := by
    have : CT * max (Tbar : ℝ) 1 * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2 =
        CT * max (Tbar : ℝ) 1 * P := by rw [hP]; ring
    linarith
  have hgoal : (17 * CT + 2) * ((Tbar : ℝ) + L) * (u : ℝ) ^ 4 * (n : ℝ) ^ 2 *
      (Real.logb 2 (n : ℝ)) ^ 2 = (17 * CT + 2) * ((Tbar : ℝ) + L) * P := by rw [hP]; ring
  rw [hgoal]
  have hP0 : 0 ≤ P := by linarith
  have k1 : 16 * CT * L * P ≤ 16 * CT * ((Tbar : ℝ) + L) * P := by
    have : 0 ≤ 16 * CT * P := by positivity
    nlinarith
  have k2 : CT * max (Tbar : ℝ) 1 * P ≤ CT * ((Tbar : ℝ) + L) * P := by
    have : 0 ≤ CT * P := by positivity
    nlinarith
  have k3 : (2 : ℝ) ≤ 2 * ((Tbar : ℝ) + L) * P := by nlinarith
  nlinarith
