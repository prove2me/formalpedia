-- Prove2me | solution 1 for Mata2024.Bridges.chainCylinderRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:45:59.393249+00:00
-- url     : https://prove2.me/submissions/d4376dfb-e8d0-43a5-b655-3f915ab00198

import Theorems.hex_10.hex_36.Thm_Mata2024_Bridges_generalHistoryHoldingKernel
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (m : ℕ) (c : ℕ → E) (ψ : ℕ → ℝ → ℝ≥0∞) (hψ : ∀ k, Measurable (ψ k))
    (W : (Fin (m+1)→E)×(Fin m→ℝ≥0) → ℝ≥0∞) (hW : Measurable W) :
    ∀ n : ℕ,
    (∫⁻ ω in {ω | S.state m ω = c 0},
      W (chainHistory S m ω) *
      (∏ k ∈ Finset.range n,
        (if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0)) ∂S.Pmap i)
    = (∫⁻ ω in {ω | S.state m ω = c 0}, W (chainHistory S m ω) ∂S.Pmap i) *
      (∏ k ∈ Finset.range n,
        if c k = c (k+1) then 0 else
        ENNReal.ofReal (S.rate (c k) (c (k+1)) / exitRate S (c k)) *
          ∫⁻ t, ψ k t ∂expMeasure (exitRate S (c k))) := by
  let P := S.Pmap i
  let B (n : ℕ) : Set Ω := {ω | S.state (m+n) ω = c n}
  let A (n : ℕ) (ω : Ω) :=
    W (chainHistory S m ω) * (∏ k ∈ Finset.range n,
      if S.state (m+k+1) ω = c (k+1) then ψ k (S.hold (m+k) ω : ℝ) else 0)
  let L (n : ℕ) := if c n = c (n+1) then 0 else
    ENNReal.ofReal (S.rate (c n) (c (n+1))/exitRate S (c n)) *
      ∫⁻ t, ψ n t ∂expMeasure (exitRate S (c n))
  have hB (n : ℕ) : MeasurableSet (B n) := (hS.2.1 {c n}).preimage (hS.2.2.2.1 (m+n)).1
  have B0 : B 0 = {ω | S.state m ω = c 0} := by simp [B]
  have hZ (n : ℕ) (ω : Ω) (hω : ω ∉ B n) : n ≠ 0 → A n ω = 0 := by
    intro hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : S.state (m+k+1) ω ≠ c (k+1) := by
      simpa only [B,mem_setOf_eq,Nat.add_succ] using hω
    simp [A,Finset.prod_range_succ,hz]
  have hA (n : ℕ) :
      ∃ f : (Fin (m+n+1)→E)×(Fin (m+n)→ℝ≥0) → ℝ≥0∞,
        Measurable f ∧ ∀ ω, f (chainHistory S (m+n) ω) = A n ω := by
    let proj (z : (Fin (m+n+1)→E)×(Fin (m+n)→ℝ≥0)) : (Fin (m+1)→E)×(Fin m→ℝ≥0) :=
      (fun j => z.1 ⟨j.val,by omega⟩,fun j => z.2 ⟨j.val,by omega⟩)
    have hproj : Measurable proj :=
      (measurable_pi_lambda _ (fun j : Fin (m+1) =>
        (measurable_pi_apply (⟨j.val,by omega⟩ : Fin (m+n+1))).comp measurable_fst)).prodMk
      (measurable_pi_lambda _ (fun j : Fin m =>
        (measurable_pi_apply (⟨j.val,by omega⟩ : Fin (m+n))).comp measurable_snd))
    let hk (k : ℕ) (z : (Fin (m+n+1)→E)×(Fin (m+n)→ℝ≥0)) :=
      if h : k < n then
        if z.1 ⟨m+k+1,by omega⟩ = c (k+1) then ψ k (z.2 ⟨m+k,by omega⟩ : ℝ) else 0
      else 0
    have hmk (k : ℕ) : Measurable (hk k) := by
      by_cases h : k < n
      · simp only [hk,dif_pos h]
        apply Measurable.ite
        · exact (hS.2.1 {c (k+1)}).preimage ((measurable_pi_apply _).comp measurable_fst)
        · exact (hψ k).comp (measurable_coe_nnreal_real.comp ((measurable_pi_apply _).comp measurable_snd))
        · exact measurable_const
      · simpa only [hk,dif_neg h] using (measurable_const (a:=(0:ℝ≥0∞)))
    refine ⟨fun z => W (proj z) * (∏ k ∈ Finset.range n,hk k z),
      (hW.comp hproj).mul (Finset.measurable_prod _ (fun k _ => hmk k)),?_⟩
    intro ω
    have hp : proj (chainHistory S (m+n) ω) = chainHistory S m ω := rfl
    change W (proj (chainHistory S (m+n) ω)) * _ = A n ω
    rw [hp]
    unfold A
    congr 1
    apply Finset.prod_congr rfl
    intro k h
    simp [hk,Finset.mem_range.mp h,chainHistory]
  have hRest (n : ℕ) (f : Ω → ℝ≥0∞) (hf : ∀ ω ∉ B n, f ω = 0 ∨ n = 0) :
      (∫⁻ ω in B 0,f ω ∂P) = ∫⁻ ω in B 0 ∩ B n,f ω ∂P := by
    by_cases hn : n = 0
    · simp [hn]
    · have hEq : ∀ᵐ ω ∂P.restrict (B 0), (B n).indicator f ω = f ω :=
        Eventually.of_forall (fun ω => by
          by_cases hω : ω ∈ B n
          · simp [indicator_of_mem hω]
          · rw [indicator_of_notMem hω,(hf ω hω).resolve_right hn])
      calc
        _ = ∫⁻ ω,(B n).indicator f ω ∂P.restrict (B 0) := (lintegral_congr_ae hEq).symm
        _ = _ := by rw [lintegral_indicator (hB n),Measure.restrict_restrict (hB n),inter_comm]
  have hStep (n : ℕ) :
      (∫⁻ ω in B 0,A (n+1) ω ∂P) = (∫⁻ ω in B 0,A n ω ∂P) * L n := by
    let G (ω : Ω) := A n ω * (if ω ∈ B (n+1) then ψ n (S.hold (m+n) ω : ℝ) else 0)
    have hG (ω : Ω) : A (n+1) ω = G ω := by
      change W (chainHistory S m ω) * (∏ k ∈ Finset.range (n+1), _) =
        A n ω * (if S.state (m+n+1) ω = c (n+1) then ψ n (S.hold (m+n) ω : ℝ) else 0)
      rw [Finset.prod_range_succ]
      simp only [A,mul_assoc]
    have hn (ω : Ω) (hω : ω ∉ B n) : G ω = 0 ∨ n = 0 := by
      by_cases h : n = 0
      · exact Or.inr h
      · exact Or.inl (by simp [G,hZ n ω hω h])
    have hn' (ω : Ω) (hω : ω ∉ B n) : A n ω = 0 ∨ n = 0 := by
      by_cases h : n = 0
      · exact Or.inr h
      · exact Or.inl (hZ n ω hω h)
    simp_rw [hG]
    rw [hRest n G hn,hRest n (A n) hn']
    have Bnext (ω : Ω) : ω ∈ B (n+1) ↔ S.state (m+n+1) ω = c (n+1) := by rfl
    have hGate (ω : Ω) : G ω = (B (n+1)).indicator (fun z => A n z*ψ n (S.hold (m+n) z : ℝ)) ω := by
      by_cases hw : ω ∈ B (n+1) <;> simp [G,hw]
    simp_rw [hGate]
    rw [lintegral_indicator (hB (n+1)),Measure.restrict_restrict (hB (n+1))]
    by_cases h : c n = c (n+1)
    · have hnull : P (B (n+1) ∩ (B 0 ∩ B n)) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho
        intro hω
        exact (ho.2.1 (m+n)).2 ((Bnext ω).mp hω.1 |>.trans (h.symm.trans hω.2.2.symm))
      simp [L,h,hnull,Measure.restrict_eq_zero.mpr hnull]
    · obtain ⟨f,hf,he⟩ := hA n
      -- Keep the initial-state restriction in the measurable history weight.
      let e (z : (Fin (m+n+1)→E)×(Fin (m+n)→ℝ≥0)) :=
        if z.1 ⟨m,by omega⟩ = c 0 then f z else 0
      have hmE : Measurable e := Measurable.ite
        ((hS.2.1 {c 0}).preimage ((measurable_pi_apply _).comp measurable_fst)) hf measurable_const
      have E (ω : Ω) : e (chainHistory S (m+n) ω) = (B 0).indicator (A n) ω := by
        have hE : e (chainHistory S (m+n) ω) =
            if S.state m ω = c 0 then f (chainHistory S (m+n) ω) else 0 := rfl
        rw [hE,he]
        simp [B,indicator_apply]
      have E' (ω : Ω) :
          e (chainHistory S (m+n) ω)*ψ n (S.hold (m+n) ω : ℝ) =
          (B 0).indicator (fun z => A n z*ψ n (S.hold (m+n) z : ℝ)) ω := by
        rw [E]
        by_cases hω : ω ∈ B 0 <;> simp [hω]
      have H := Mata2024.Bridges.generalHistoryHoldingKernel S hS i (c n) (c (n+1)) h
        (m+n) e hmE (ψ n) (hψ n)
      change (∫⁻ ω in B n ∩ B (n+1), e (chainHistory S (m+n) ω)*ψ n (S.hold (m+n) ω : ℝ) ∂P) =
        ENNReal.ofReal (S.rate (c n) (c (n+1))/exitRate S (c n)) *
          (∫⁻ ω in B n,e (chainHistory S (m+n) ω) ∂P) *
          ∫⁻ t,ψ n t ∂expMeasure (exitRate S (c n)) at H
      simp_rw [E',E,lintegral_indicator (hB 0),Measure.restrict_restrict (hB 0)] at H
      rw [show B (n+1) ∩ (B 0 ∩ B n) = B 0 ∩ (B n ∩ B (n+1)) by ext; simp [and_assoc,and_left_comm,and_comm]]
      rw [H]
      simp only [L,if_neg h]
      ac_rfl
  intro n
  change (∫⁻ ω in {ω | S.state m ω = c 0},A n ω ∂P) = _ * (∏ k ∈ Finset.range n,L k)
  rw [← B0]
  induction n with
  | zero => simp [A,P]
  | succ n ih => rw [hStep n,ih,Finset.prod_range_succ,mul_assoc]
