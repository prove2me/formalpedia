-- Prove2me | solution 1 for SmallSecretLWE.Classical.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:37:03.489154+00:00
-- url     : https://prove2.me/submissions/99763362-dd71-4c16-9909-8f444b4f746c

import Mathlib
import Definitions.hex_a4.hex_b6.Def_SmallSecretLWE_Classical_Digraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical

namespace SSL42
open SmallSecretLWE.Classical MultiDigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : MultiDigraph V E)

lemma wv_snoc_cast (w₀ : V) {T : ℕ} (p : Fin T → E) (e : E) (j : Fin (T + 1)) :
    G.walkVtx w₀ (Fin.snoc p e : Fin (T + 1) → E) j.castSucc = G.walkVtx w₀ p j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k =>
    rw [← Fin.succ_castSucc]
    simp only [walkVtx, Fin.cons_succ, Fin.snoc_castSucc]

lemma wv_last_zero (w₀ : V) (p : Fin 0 → E) : G.walkVtx w₀ p (Fin.last 0) = w₀ := rfl

lemma wv_last_succ (w₀ : V) {T : ℕ} (p : Fin (T + 1) → E) :
    G.walkVtx w₀ p (Fin.last (T + 1)) = G.tgt (p (Fin.last T)) := by
  rw [← Fin.succ_last]; rfl

lemma isWalk_snoc (w₀ : V) {T : ℕ} (p : Fin T → E) (e : E) :
    G.IsWalk w₀ (Fin.snoc p e : Fin (T + 1) → E) ↔
      G.IsWalk w₀ p ∧ G.src e = G.walkVtx w₀ p (Fin.last T) := by
  unfold IsWalk
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      rw [Fin.snoc_castSucc, wv_snoc_cast] at this
      exact this
    · have := h (Fin.last T)
      rw [Fin.snoc_last, wv_snoc_cast] at this
      exact this
  · rintro ⟨h1, h2⟩ i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last, wv_snoc_cast]; exact h2
    | cast k => rw [Fin.snoc_castSucc, wv_snoc_cast]; exact h1 k

lemma walkProb_snoc (w₀ : V) {T : ℕ} (p : Fin T → E) (e : E) :
    G.walkProb w₀ (Fin.snoc p e : Fin (T + 1) → E) =
      G.walkProb w₀ p * (if G.src e = G.walkVtx w₀ p (Fin.last T) then
        1 / (G.outDeg (G.src e) : ℝ) else 0) := by
  unfold walkProb
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  by_cases h1 : G.IsWalk w₀ p <;> by_cases h2 : G.src e = G.walkVtx w₀ p (Fin.last T) <;>
    simp [isWalk_snoc, h1, h2]

lemma walkProb_nonneg (w₀ : V) {T : ℕ} (p : Fin T → E) : 0 ≤ G.walkProb w₀ p := by
  unfold walkProb
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact le_rfl

lemma nu_nonneg (v : V) : 0 ≤ G.nu v := by unfold nu; positivity

/-- Expectation under `w₀ ∼ ν`, `W ∼ walk^T_{w₀}`. -/
noncomputable def S (T : ℕ) (g : V → (Fin T → E) → ℝ) : ℝ :=
  ∑ w₀, G.nu w₀ * ∑ p : Fin T → E, G.walkProb w₀ p * g w₀ p

lemma S_add (T : ℕ) (g h : V → (Fin T → E) → ℝ) :
    S G T (fun w p => g w p + h w p) = S G T g + S G T h := by
  unfold S
  rw [← Finset.sum_add_distrib]
  congr 1; funext w
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; congr 1; funext p; ring

lemma S_mono (T : ℕ) (g h : V → (Fin T → E) → ℝ) (hgh : ∀ w p, g w p ≤ h w p) :
    S G T g ≤ S G T h := by
  unfold S
  apply Finset.sum_le_sum; intro w _
  apply mul_le_mul_of_nonneg_left _ (nu_nonneg G w)
  apply Finset.sum_le_sum; intro p _
  exact mul_le_mul_of_nonneg_left (hgh w p) (walkProb_nonneg G w p)

lemma S_smul (T : ℕ) (c : ℝ) (g : V → (Fin T → E) → ℝ) :
    S G T (fun w p => c * g w p) = c * S G T g := by
  unfold S
  rw [Finset.mul_sum]
  congr 1; funext w
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1; funext p; ring

lemma S_zero (T : ℕ) : S G T (fun _ _ => 0) = 0 := by simp [S]

lemma S_sum (T : ℕ) {ι : Type*} (s : Finset ι) (g : ι → V → (Fin T → E) → ℝ) :
    S G T (fun w p => ∑ i ∈ s, g i w p) = ∑ i ∈ s, S G T (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact S_zero G T
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [S_add, ih]

/-- The out-degree factor `c(v) = Σ_e [src e = v] / outdeg v`. -/
lemma sum_out (v : V) :
    ∑ e : E, (if G.src e = v then 1 / (G.outDeg (G.src e) : ℝ) else 0) =
      if G.outDeg v = 0 then 0 else 1 := by
  have : ∀ e : E, (if G.src e = v then 1 / (G.outDeg (G.src e) : ℝ) else 0) =
      if G.src e = v then 1 / (G.outDeg v : ℝ) else 0 := by
    intro e; split_ifs with h
    · rw [h]
    · rfl
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter fun e => G.src e = v).card : ℝ) = G.outDeg v := by
    unfold outDeg; rfl
  rw [hc]
  split_ifs with h
  · rw [h]; simp
  · have : (G.outDeg v : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

section euler
variable (hG : ∀ v, G.inDeg v = G.outDeg v)
include hG

lemma last_ok (w₀ : V) {T : ℕ} (p : Fin T → E) (h0 : G.outDeg (G.walkVtx w₀ p (Fin.last T)) = 0) :
    G.nu w₀ * G.walkProb w₀ p = 0 := by
  cases T with
  | zero =>
    rw [wv_last_zero] at h0
    simp [nu, h0]
  | succ T =>
    rw [wv_last_succ] at h0
    have hin : 0 < G.inDeg (G.tgt (p (Fin.last T))) := by
      unfold inDeg
      exact Finset.card_pos.mpr ⟨p (Fin.last T), by simp⟩
    rw [hG] at hin
    omega

/-- Extending a walk by one step and averaging a function of the prefix. -/
lemma S_ext (T : ℕ) (h : V → (Fin T → E) → ℝ) :
    S G (T + 1) (fun w p' => h w (Fin.init p')) = S G T h := by
  unfold S
  congr 1; funext w₀
  rw [← (Fin.snocEquiv (fun _ => E)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1; funext p
  simp_rw [walkProb_snoc]
  have : ∀ e : E, G.walkProb w₀ p * (if G.src e = G.walkVtx w₀ p (Fin.last T) then
      1 / (G.outDeg (G.src e) : ℝ) else 0) * h w₀ p = G.walkProb w₀ p * h w₀ p *
      (if G.src e = G.walkVtx w₀ p (Fin.last T) then 1 / (G.outDeg (G.src e) : ℝ) else 0) := by
    intro e; ring
  simp_rw [this]
  rw [← Finset.mul_sum, sum_out]
  split_ifs with h0
  · have := last_ok G hG w₀ p h0
    rw [mul_zero, mul_zero]
    calc (0 : ℝ) = G.nu w₀ * G.walkProb w₀ p * h w₀ p := by rw [this, zero_mul]
      _ = _ := by ring
  · ring

end euler


lemma S_succ (T : ℕ) (g : V → (Fin (T + 1) → E) → ℝ) :
    S G (T + 1) g = S G T (fun w p => ∑ e : E,
      (if G.src e = G.walkVtx w p (Fin.last T) then 1 / (G.outDeg (G.src e) : ℝ) else 0) *
        g w (Fin.snoc p e : Fin (T + 1) → E)) := by
  unfold S
  congr 1; funext w₀
  rw [← (Fin.snocEquiv (fun _ => E)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  congr 1; congr 1; funext p
  rw [Finset.mul_sum]
  congr 1; funext e
  rw [walkProb_snoc]; ring

lemma sum_nu : ∑ v, (G.outDeg v : ℝ) = Fintype.card E := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset E)) (t := Finset.univ)
    (f := G.src) (fun e _ => Finset.mem_univ _)
  unfold outDeg
  rw [Finset.card_univ] at this
  exact_mod_cast this.symm

section euler2
variable (hG : ∀ v, G.inDeg v = G.outDeg v)
include hG

lemma S_one (hE : 0 < Fintype.card E) : ∀ T, S G T (fun _ _ => 1) = 1 := by
  intro T
  induction T with
  | zero =>
    unfold S
    have : ∀ w₀ : V, ∑ p : Fin 0 → E, G.walkProb w₀ p * 1 = 1 := by
      intro w₀
      rw [Fintype.sum_unique]
      simp [walkProb, IsWalk]
    simp_rw [this, mul_one]
    unfold nu
    rw [← Finset.sum_div, sum_nu]
    have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast hE.ne'
    field_simp
  | succ T ih =>
    exact (S_ext G hG T (fun _ _ => 1)).trans ih

lemma S_stat : ∀ (T : ℕ) (v : V),
    S G T (fun w p => if G.walkVtx w p (Fin.last T) = v then 1 else 0) = G.nu v := by
  intro T
  induction T with
  | zero =>
    intro v
    unfold S
    have : ∀ w₀ : V, ∑ p : Fin 0 → E, G.walkProb w₀ p *
        (if G.walkVtx w₀ p (Fin.last 0) = v then 1 else 0) = if w₀ = v then 1 else 0 := by
      intro w₀
      rw [Fintype.sum_unique]
      simp [walkProb, IsWalk, walkVtx]
    simp_rw [this]
    simp
  | succ T ih =>
    intro v
    rw [S_succ]
    -- inner sum depends only on the last vertex
    let F : V → ℝ := fun u => ∑ e : E,
      (if G.src e = u then 1 / (G.outDeg (G.src e) : ℝ) else 0) * (if G.tgt e = v then 1 else 0)
    have hin : ∀ w (p : Fin T → E), (∑ e : E,
        (if G.src e = G.walkVtx w p (Fin.last T) then 1 / (G.outDeg (G.src e) : ℝ) else 0) *
          (if G.walkVtx w (Fin.snoc p e : Fin (T + 1) → E) (Fin.last (T + 1)) = v then 1 else 0)) =
        ∑ u, F u * (if G.walkVtx w p (Fin.last T) = u then 1 else 0) := by
      intro w p
      have hr : ∑ u, F u * (if G.walkVtx w p (Fin.last T) = u then (1:ℝ) else 0) =
          F (G.walkVtx w p (Fin.last T)) := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp
      rw [hr]
      simp only [F]
      apply Finset.sum_congr rfl; intro e _
      rw [wv_last_succ, Fin.snoc_last]
    simp_rw [hin]
    rw [S_sum]
    simp_rw [S_smul, ih]
    -- Σ_u F u ν u = ν v
    have hF : ∀ u, F u * G.nu u =
        ((Finset.univ.filter fun e => G.src e = u ∧ G.tgt e = v).card : ℝ) / Fintype.card E := by
      intro u
      simp only [F, nu]
      have : ∀ e : E, (if G.src e = u then 1 / (G.outDeg (G.src e) : ℝ) else 0) *
          (if G.tgt e = v then 1 else 0) =
          if G.src e = u ∧ G.tgt e = v then 1 / (G.outDeg u : ℝ) else 0 := by
        intro e
        by_cases h1 : G.src e = u <;> by_cases h2 : G.tgt e = v <;> simp [h1, h2]
      simp_rw [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases h0 : G.outDeg u = 0
      · have : (Finset.univ.filter fun e => G.src e = u ∧ G.tgt e = v).card = 0 := by
          apply Nat.eq_zero_of_le_zero
          rw [← h0]
          unfold outDeg
          exact Finset.card_le_card (fun e he => by simp at he ⊢; exact he.1)
        rw [this, h0]; simp
      · have : (G.outDeg u : ℝ) ≠ 0 := by exact_mod_cast h0
        field_simp
    simp_rw [hF]
    rw [← Finset.sum_div]
    unfold nu
    congr 1
    rw [← hG v]
    unfold inDeg
    have := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun e => G.tgt e = v) (t := Finset.univ)
      (f := G.src) (fun e _ => Finset.mem_univ _)
    rw [this]
    push_cast
    congr 1; funext u
    congr 2
    ext e; simp [and_comm]

lemma S_at : ∀ (T : ℕ) (j : Fin (T + 1)) (f : V → ℝ),
    S G T (fun w p => f (G.walkVtx w p j)) = ∑ v, G.nu v * f v := by
  intro T
  induction T with
  | zero =>
    intro j f
    have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hj
    have : ∀ w (p : Fin 0 → E), f (G.walkVtx w p (Fin.last 0)) =
        ∑ v, f v * (if G.walkVtx w p (Fin.last 0) = v then 1 else 0) := by
      intro w p; simp
    simp_rw [this]
    rw [S_sum]; simp_rw [S_smul, S_stat G hG]
    congr 1; funext v; ring
  | succ T ih =>
    intro j f
    cases j using Fin.lastCases with
    | last =>
      have : ∀ w (p : Fin (T + 1) → E), f (G.walkVtx w p (Fin.last (T + 1))) =
          ∑ v, f v * (if G.walkVtx w p (Fin.last (T + 1)) = v then 1 else 0) := by
        intro w p; simp
      simp_rw [this]
      rw [S_sum]; simp_rw [S_smul, S_stat G hG]
      congr 1; funext v; ring
    | cast j =>
      have : ∀ w (p : Fin (T + 1) → E), G.walkVtx w p j.castSucc =
          G.walkVtx w (Fin.init p) j := by
        intro w p
        conv_lhs => rw [← Fin.snoc_init_self p]
        exact wv_snoc_cast G w (Fin.init p) _ j
      simp_rw [this]
      rw [S_ext G hG T (fun w p => f (G.walkVtx w p j))]
      exact ih j f

/-- Mass of bad vertices under `ν`. -/
noncomputable def nuB : ℝ := ∑ v, G.nu v * (if G.IsBad v then 1 else 0)

lemma S_bad (T : ℕ) : S G T (fun w p => (G.badCount w p : ℝ)) = T * nuB G := by
  have : ∀ w (p : Fin T → E), (G.badCount w p : ℝ) =
      ∑ i : Fin T, (if G.IsBad (G.walkVtx w p i.castSucc) then (1:ℝ) else 0) := by
    intro w p
    unfold badCount
    rw [Finset.card_filter]; push_cast; rfl
  simp_rw [this]
  rw [S_sum]
  have h2 : ∀ i : Fin T, S G T (fun w p =>
      if G.IsBad (G.walkVtx w p i.castSucc) then (1:ℝ) else 0) = nuB G := by
    intro i
    exact S_at G hG T i.castSucc (fun v => if G.IsBad v then 1 else 0)
  simp_rw [h2]
  simp

lemma nuB_lt (hE : 0 < Fintype.card E) : nuB G < 3 / 16 := by
  unfold nuB
  have hV : 0 < Fintype.card V := by
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp hE
    exact Fintype.card_pos_iff.mpr ⟨G.src e⟩
  have hEr : (0:ℝ) < Fintype.card E := by exact_mod_cast hE
  have hVr : (0:ℝ) < Fintype.card V := by exact_mod_cast hV
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  set B := Finset.univ.filter fun v => G.IsBad v
  by_cases hB : B.Nonempty
  · calc ∑ v ∈ B, G.nu v < ∑ v ∈ B, (3 / 16 / (Fintype.card V : ℝ)) := by
          apply Finset.sum_lt_sum_of_nonempty hB
          intro v hv
          have hb : G.IsBad v := (Finset.mem_filter.mp hv).2
          unfold IsBad avgDeg at hb
          unfold nu
          rw [div_lt_iff₀ hEr]
          calc (G.outDeg v : ℝ) < 3 * ((Fintype.card E : ℝ) / Fintype.card V) / 16 := hb
            _ = _ := by field_simp
      _ = B.card * (3 / 16 / (Fintype.card V : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Fintype.card V * (3 / 16 / (Fintype.card V : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_univ B
      _ = 3 / 16 := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; norm_num

lemma S_good (hE : 0 < Fintype.card E) (T : ℕ) (hT : 1 ≤ T) :
    1 / 4 < S G T (fun w p => if G.IsGood w p then 1 else 0) := by
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hsplit : S G T (fun w p => if G.IsGood w p then 1 else 0) +
      S G T (fun w p => if G.IsGood w p then 0 else 1) = 1 := by
    calc _ = S G T (fun _ _ => 1) := by
          rw [← S_add]; congr 1; funext w p; split_ifs <;> norm_num
      _ = 1 := S_one G hG hE T
  have hmk : S G T (fun w p => if G.IsGood w p then 0 else 1) ≤
      S G T (fun w p => (4 / (T:ℝ)) * (G.badCount w p : ℝ)) := by
    apply S_mono; intro w p
    split_ifs with hg
    · positivity
    · unfold IsGood at hg
      push_neg at hg
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
  rw [S_smul, S_bad G hG] at hmk
  have hlt := nuB_lt G hG hE
  have : 4 / (T:ℝ) * (T * nuB G) = 4 * nuB G := by field_simp
  rw [this] at hmk
  linarith

end euler2

theorem main {V E : Type*} [Fintype V] [Fintype E] (G : MultiDigraph V E)
    (hG : ∀ v, G.inDeg v = G.outDeg v) (hE : 0 < Fintype.card E) (T : ℕ) (hT : 1 ≤ T) :
    1 / 4 < ∑ w₀, G.nu w₀ * ∑ p : Fin T → E, (if G.IsGood w₀ p then G.walkProb w₀ p else 0) := by
  have := S_good G hG hE T hT
  unfold S at this
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

end SSL42

theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : SmallSecretLWE.Classical.MultiDigraph V E)
    (hG : ∀ v, G.inDeg v = G.outDeg v) (hE : 0 < Fintype.card E) (T : ℕ) (hT : 1 ≤ T) :
    1 / 4 < ∑ w₀, G.nu w₀ * ∑ p : Fin T → E, (if G.IsGood w₀ p then G.walkProb w₀ p else 0) :=
  SSL42.main G hG hE T hT

