-- Prove2me | solution 1 for OpCharQT.corollary_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:11:08.641973+00:00
-- url     : https://prove2.me/submissions/4f2a16a1-33ca-463d-9f61-b2de6d455356

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

open OpCharQT

/-- The diagonal entries of `K_μ`. -/
private noncomputable def kv (μ : Z22) (ν : Fin 4) : ℝ := k10 ν ^ μ.1.val * k01 ν ^ μ.2.val

private lemma K_eq (μ : Z22) : K μ = Matrix.diagonal (kv μ) := rfl

private lemma pow_add_val (k : ℝ) (hk : k ^ 2 = 1) (a b : ZMod 2) :
    k ^ (a + b).val = k ^ a.val * k ^ b.val := by
  rw [ZMod.val_add]
  have ha : a.val < 2 := ZMod.val_lt a
  have hb : b.val < 2 := ZMod.val_lt b
  interval_cases a.val <;> interval_cases b.val <;> norm_num <;> nlinarith [hk]

private lemma k10_sq (ν : Fin 4) : k10 ν ^ 2 = 1 := by fin_cases ν <;> simp [k10]
private lemma k01_sq (ν : Fin 4) : k01 ν ^ 2 = 1 := by fin_cases ν <;> simp [k01]

private lemma kv_add (x y : Z22) (ν : Fin 4) : kv (x + y) ν = kv x ν * kv y ν := by
  unfold kv
  rw [Prod.fst_add, Prod.snd_add, pow_add_val _ (k10_sq ν), pow_add_val _ (k01_sq ν)]
  ring

private lemma kv_zero (ν : Fin 4) : kv 0 ν = 1 := by simp [kv]

private lemma kv_ne_zero (μ : Z22) (ν : Fin 4) : kv μ ν ≠ 0 := by
  unfold kv
  have h1 : k10 ν ≠ 0 := by fin_cases ν <;> simp [k10]
  have h2 : k01 ν ≠ 0 := by fin_cases ν <;> simp [k01]
  exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)

private lemma corr_formula (θ : ℝ) (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22)
    (ν α : Fin 4) :
    corrTarget θ m₁ r μ m₂ ν α = kv (vartheta m₁) ν * (kv μ ν * M θ r ν α) * kv (vartheta m₂) α := by
  unfold corrTarget C
  rw [K_eq, K_eq, K_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_mul]

private lemma M_diag_ne (θ : ℝ) (hc : 0 < Real.cos θ) (r : Fin 3) (i : Fin 3) :
    M θ r i.castSucc i.castSucc ≠ 0 := by
  fin_cases r <;> fin_cases i <;>
    simp [M, M0, blockR, Rz, Rx, Matrix.mul_apply, Fin.sum_univ_four, hc.ne']

private lemma C00_row3 (θ : ℝ) (α : Fin 4) : C θ 0 0 3 α = if α = 3 then 1 else 0 := by
  fin_cases α <;> simp [C, K, M, M0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

private lemma sum_Z22 (f : Z22 → ℝ) : ∑ μ : Z22, f μ = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  ring

section

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma chain_append (I : Instance VA W) (L : List (Fin 3 × Z22)) (y : Fin 3 × Z22) :
    I.chain (L ++ [y]) = I.Λ y.1 y.2 * I.chain L := by
  induction L with
  | nil => simp [Instance.chain]
  | cons x L ih =>
    simp only [List.cons_append, Instance.chain, ih, mul_assoc]

private lemma sum_last (I : Instance VA W) (hmeas : I.MeasCond) (L : List (Fin 3 × Z22))
    (r' : Fin 3) (w : W →L[ℝ] ℝ) (σ : W) :
    ∑ μ' : Z22, w (I.chain (L ++ [(r', μ')]) σ) = I.oneB (I.chain L σ) * w (I.ρ I.oneA) := by
  simp only [chain_append, ContinuousLinearMap.mul_apply, Instance.Λ,
    ContinuousLinearMap.comp_apply]
  rw [← map_sum, ← map_sum]
  have h := hmeas r'
  have e : ∑ μ' : Z22, (I.φ r' μ') (I.chain L σ) = I.oneB (I.chain L σ) • I.oneA := by
    rw [← ContinuousLinearMap.sum_apply, h, ContinuousLinearMap.smulRight_apply]
  rw [e, map_smul, map_smul, smul_eq_mul]

private lemma A3 (I : Instance VA W) : I.A 3 = I.oneA := by
  simp [Instance.A]

private lemma B3 (I : Instance VA W) : I.B 3 = I.oneB := by
  simp [Instance.B]

/-- The generic step: if the last Erwin's correlations carry the factor `kv μ' i` with
nonzero coefficients, then its four outcomes are equiprobable. -/
private lemma step (I : Instance VA W) (hmeas : I.MeasCond) (hC1 : ∀ ν α : Fin 4,
      I.B α (I.ρ (I.A ν)) = C I.θ 0 0 ν α)
    (L : List (Fin 3 × Z22)) (r' : Fin 3) (c : Fin 3 → ℝ) (hc : ∀ i, c i ≠ 0)
    (hcond : ∀ (μ' : Z22) (i : Fin 3),
      I.B i.castSucc (I.chain (L ++ [(r', μ')]) (I.ρ (I.A i.castSucc))) =
        I.prob (L ++ [(r', μ')]) * (c i * kv μ' i.castSucc)) :
    ∀ μ', I.prob (L ++ [(r', μ')]) = I.prob L / 4 := by
  have hone : I.oneB (I.ρ I.oneA) = 1 := by
    have h := hC1 3 3
    rw [A3, B3, C00_row3] at h
    simpa using h
  have hzero : ∀ i : Fin 3, I.B i.castSucc (I.ρ I.oneA) = 0 := by
    intro i
    have h := hC1 3 i.castSucc
    rw [A3, C00_row3] at h
    rw [h]
    have : i.castSucc ≠ (3 : Fin 4) := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
      omega
    simp [this]
  -- the total probability
  have htot : ∑ μ' : Z22, I.prob (L ++ [(r', μ')]) = I.prob L := by
    have := sum_last I hmeas L r' I.oneB (I.ρ I.oneA)
    rw [hone, mul_one] at this
    exact this
  -- the three sign constraints
  have hsign : ∀ i : Fin 3, ∑ μ' : Z22, I.prob (L ++ [(r', μ')]) * kv μ' i.castSucc = 0 := by
    intro i
    have h := sum_last I hmeas L r' (I.B i.castSucc) (I.ρ (I.A i.castSucc))
    rw [hzero i, mul_zero] at h
    simp only [hcond] at h
    have h2 : c i * ∑ μ' : Z22, I.prob (L ++ [(r', μ')]) * kv μ' i.castSucc = 0 := by
      rw [Finset.mul_sum]
      rw [← h]
      refine Finset.sum_congr rfl (fun μ' _ => ?_)
      ring
    exact (mul_eq_zero.mp h2).resolve_left (hc i)
  have h0 := hsign 0
  have h1 := hsign 1
  have h2 := hsign 2
  rw [sum_Z22] at htot h0 h1 h2
  have hv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  simp [kv, k10, k01, hv1] at h0 h1 h2
  intro μ'
  have hcases : ∀ μ' : Z22, μ' = (0, 0) ∨ μ' = (0, 1) ∨ μ' = (1, 0) ∨ μ' = (1, 1) := by decide
  rcases hcases μ' with rfl | rfl | rfl | rfl <;> linarith

/-- All-zero settings. -/
private lemma prob_zeros (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4)
    (hmeas : I.MeasCond) (hC : I.Condition1) (m : List Z22) :
    I.prob (m.map (fun a => ((0 : Fin 3), a))) = (1 / 4 : ℝ) ^ m.length := by
  have hc : 0 < Real.cos I.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  induction m using List.reverseRecOn with
  | nil =>
    have h := hC.1 3 3
    rw [A3, B3, C00_row3] at h
    simpa [Instance.prob, Instance.chain] using h
  | append_singleton m a ih =>
    have hstep := step I hmeas hC.1 (m.map (fun a => ((0 : Fin 3), a))) 0
      (fun i => kv (vartheta m) i.castSucc * M I.θ 0 i.castSucc i.castSucc)
      (fun i => mul_ne_zero (kv_ne_zero _ _) (M_diag_ne I.θ hc 0 i))
      (by
        intro μ' i
        have h := hC.2 m 0 μ' [] i.castSucc i.castSucc
        have hz : Instance.zp m 0 μ' [] = m.map (fun a => ((0 : Fin 3), a)) ++ [(0, μ')] := by
          simp [Instance.zp]
        rw [hz] at h
        rw [h, corr_formula]
        have hv : vartheta [] = 0 := by simp [vartheta]
        rw [hv, kv_zero]
        ring) a
    rw [List.map_append, List.map_singleton, hstep, ih, List.length_append, List.length_singleton,
      pow_succ]
    ring


private lemma chain_append_gen (I : Instance VA W) (l₁ l₂ : List (Fin 3 × Z22)) :
    I.chain (l₁ ++ l₂) = I.chain l₂ * I.chain l₁ := by
  induction l₁ with
  | nil => simp [Instance.chain]
  | cons x l ih =>
    simp only [List.cons_append, Instance.chain, ih, mul_assoc]

private lemma normChain_zeros (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4)
    (hmeas : I.MeasCond) (hC : I.Condition1) (μs : List Z22) :
    I.normChain (Instance.zeros μs) = ((4 : ℝ) ^ μs.length) • I.chain (Instance.zeros μs) := by
  unfold Instance.normChain
  have h := prob_zeros I hθ hmeas hC μs
  have hz : Instance.zeros μs = μs.map (fun a => ((0 : Fin 3), a)) := rfl
  rw [hz, h, one_div, inv_pow, inv_inv]

end

theorem solution {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (I : Instance VA W) (hθ : 0 < I.θ ∧ I.θ ≤ Real.pi / 4) (hmeas : I.MeasCond)
    (hC : I.Condition1) :
    (∀ x ∈ I.S, ∀ y ∈ I.S, x * y ∈ I.S) ∧
      I.S = (Subsemigroup.closure
        (Set.range fun μ : Z22 => I.normChain [((0 : Fin 3), μ)]) : Set (W →L[ℝ] W)) := by
  have hz_app : ∀ a b : List Z22, Instance.zeros (b ++ a) = Instance.zeros b ++ Instance.zeros a := by
    intro a b
    simp [Instance.zeros]
  have hmul : ∀ x ∈ I.S, ∀ y ∈ I.S, x * y ∈ I.S := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    refine ⟨b ++ a, by simp [hb], ?_⟩
    rw [normChain_zeros I hθ hmeas hC, normChain_zeros I hθ hmeas hC,
      normChain_zeros I hθ hmeas hC, hz_app, chain_append_gen, smul_mul_smul_comm,
      List.length_append, pow_add, mul_comm ((4 : ℝ) ^ b.length)]
  refine ⟨hmul, ?_⟩
  set gens := Set.range fun μ : Z22 => I.normChain [((0 : Fin 3), μ)] with hgens
  let SS : Subsemigroup (W →L[ℝ] W) := ⟨I.S, fun {x y} hx hy => hmul x hx y hy⟩
  apply le_antisymm
  · -- every element of `S` is a product of generators
    rintro x ⟨μs, hne, rfl⟩
    induction μs with
    | nil => exact absurd rfl hne
    | cons a l ih =>
      by_cases hl : l = []
      · subst hl
        exact Subsemigroup.subset_closure ⟨a, rfl⟩
      · have hsplit : I.normChain (Instance.zeros (a :: l)) =
            I.normChain (Instance.zeros l) * I.normChain [((0 : Fin 3), a)] := by
          have e1 : Instance.zeros (a :: l) = Instance.zeros [a] ++ Instance.zeros l := by
            simp [Instance.zeros]
          have e2 : ([((0 : Fin 3), a)] : List (Fin 3 × Z22)) = Instance.zeros [a] := by
            simp [Instance.zeros]
          rw [e2, normChain_zeros I hθ hmeas hC, normChain_zeros I hθ hmeas hC,
            normChain_zeros I hθ hmeas hC, e1, chain_append_gen, smul_mul_smul_comm]
          congr 1
          simp [pow_succ]
        rw [hsplit]
        exact Subsemigroup.mul_mem _ (ih hl) (Subsemigroup.subset_closure ⟨a, rfl⟩)
  · -- `S` is a subsemigroup containing the generators
    have hle : Subsemigroup.closure gens ≤ SS := by
      rw [Subsemigroup.closure_le]
      rintro _ ⟨μ, rfl⟩
      exact ⟨[μ], by simp, by simp [Instance.zeros]⟩
    exact hle
