-- Prove2me | solution 1 for CutwidthCircuitLB.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:02:18.838947+00:00
-- url     : https://prove2.me/submissions/351ac3a0-b5d1-4b40-8a19-a6f9db96e359

import Mathlib
import Definitions.hex_91.hex_b5.Def_CutwidthCircuitLB_B2Circuit
import Definitions.hex_79.hex_7b.Def_CutwidthCircuitLB_B2Circuit_prefixValues
import Definitions.hex_80.hex_64.Def_CutwidthCircuitLB_B2Circuit_eval
import Definitions.hex_1a.hex_46.Def_CutwidthCircuitLB_B2Circuit_Computes
import Definitions.hex_7d.hex_ce.Def_CutwidthCircuitLB_B2Circuit_IsRead
import Definitions.hex_ab.hex_2e.Def_CutwidthCircuitLB_B2Circuit_NonDegenerate
import Definitions.hex_40.hex_08.Def_CutwidthCircuitLB_DependsOn
import Definitions.hex_5f.hex_4d.Def_CutwidthCircuitLB_SumsetBalanced
import Definitions.hex_ad.hex_49.Def_CutwidthCircuitLB_IsSubcubic
import Definitions.hex_e8.hex_24.Def_CutwidthCircuitLB_IsConnected
import Definitions.hex_b0.hex_f5.Def_CutwidthCircuitLB_edgeMultiset
import Definitions.hex_b4.hex_d1.Def_CutwidthCircuitLB_cutSize
import Definitions.hex_b8.hex_2b.Def_CutwidthCircuitLB_CutwidthLE
import Definitions.hex_8a.hex_ee.Def_CutwidthCircuitLB_CubicCutwidthAtMost
import Theorems.hex_ac.hex_a3.Thm_CutwidthCircuitLB_lemma_3_1
import Theorems.hex_5f.hex_54.Thm_CutwidthCircuitLB_corollary_4_2

namespace CutwidthCircuitLB.Dev43

open CutwidthCircuitLB

def gv {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) (g : Fin C.size) : Bool :=
  C.prefixValues x C.size le_rfl g

theorem pv_mono {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) :
    ∀ (d k : ℕ) (hk : k + d ≤ C.size) (i : Fin k),
      C.prefixValues x (k + d) hk ⟨i.val, by omega⟩ = C.prefixValues x k (by omega) i := by
  intro d
  induction d with
  | zero => intro k hk i; rfl
  | succ d ih =>
    intro k hk i
    have h1 := ih k (by omega) i
    rw [← h1]
    show Fin.snoc (α := fun _ => Bool) _ _ (Fin.castSucc (⟨i.val, by omega⟩ : Fin (k + d))) = _
    rw [Fin.snoc_castSucc]
    rfl

theorem gv_eq {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) (g : Fin C.size) :
    gv C x g = C.op g
      (Sum.elim x (fun k : Fin g.val => gv C x ⟨k.val, k.isLt.trans g.isLt⟩) (C.pred₁ g))
      (Sum.elim x (fun k : Fin g.val => gv C x ⟨k.val, k.isLt.trans g.isLt⟩) (C.pred₂ g)) := by
  obtain ⟨g, hg⟩ := g
  have h1 := pv_mono C x (C.size - (g + 1)) (g + 1) (by omega) ⟨g, by omega⟩
  have e : g + 1 + (C.size - (g + 1)) = C.size := by omega
  have key : ∀ (m : ℕ) (hm : g + 1 + (C.size - (g+1)) = m) (hm2 : m ≤ C.size) (i : Fin (g+1)),
      C.prefixValues x m hm2 ⟨i.val, by omega⟩ = C.prefixValues x (g+1) (by omega) i := by
    intro m hm hm2 i
    subst hm
    exact pv_mono C x (C.size - (g + 1)) (g + 1) hm2 i
  have hk : ∀ i : Fin g, gv C x ⟨i.val, i.isLt.trans hg⟩ =
      C.prefixValues x g (by omega) i := by
    intro i
    unfold gv
    have := key C.size e le_rfl ⟨i.val, by omega⟩
    rw [this]
    have h2 := pv_mono C x 1 g (by omega) i
    exact h2
  unfold gv
  have this : C.prefixValues x C.size le_rfl ⟨g, hg⟩ = _ := key C.size e le_rfl (Fin.last g)
  rw [this]
  show Fin.snoc (α := fun _ => Bool) _ _ (Fin.last g) = _
  rw [Fin.snoc_last]
  have hf : ∀ p : Fin n ⊕ Fin g,
      Sum.elim x (C.prefixValues x g (by omega)) p =
      Sum.elim x (fun k : Fin g => C.prefixValues x C.size le_rfl ⟨k.val, k.isLt.trans hg⟩) p := by
    intro p
    rcases p with j | k
    · rfl
    · exact (hk k).symm
  rw [hf, hf]

def Used {n : ℕ} (C : B2Circuit n) (j : Fin n) : Prop :=
  ∃ g : Fin C.size, C.pred₁ g = Sum.inl j ∨ C.pred₂ g = Sum.inl j

theorem gv_update {n : ℕ} (C : B2Circuit n) (j : Fin n) (hj : ¬ Used C j) (x : Fin n → Bool)
    (b : Bool) : ∀ g : Fin C.size, gv C (Function.update x j b) g = gv C x g := by
  suffices H : ∀ m, ∀ g : Fin C.size, g.val = m → gv C (Function.update x j b) g = gv C x g from
    fun g => H _ g rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    rw [gv_eq, gv_eq C x g]
    have hs : ∀ p : Fin n ⊕ Fin g.val, (p = C.pred₁ g ∨ p = C.pred₂ g) →
        Sum.elim (Function.update x j b)
          (fun k : Fin g.val => gv C (Function.update x j b) ⟨k.val, k.isLt.trans g.isLt⟩) p =
        Sum.elim x (fun k : Fin g.val => gv C x ⟨k.val, k.isLt.trans g.isLt⟩) p := by
      intro p hp
      rcases p with j' | k
      · have : j' ≠ j := by
          rintro rfl
          exact hj ⟨g, by rcases hp with h | h <;> simp [h]⟩
        simp [Function.update_of_ne this]
      · exact ih k.val (by omega) ⟨k.val, k.isLt.trans g.isLt⟩ rfl
    rw [hs _ (Or.inl rfl), hs _ (Or.inr rfl)]

theorem eval_update {n : ℕ} (C : B2Circuit n) (j : Fin n) (hj : ¬ Used C j) (x : Fin n → Bool)
    (b : Bool) : C.eval (Function.update x j b) = C.eval x :=
  gv_update C j hj x b _

theorem not_dependsOn {n : ℕ} (C : B2Circuit n) (f : (Fin n → Bool) → Bool)
    (hC : C.Computes f) (j : Fin n) (hj : ¬ Used C j) : ¬ DependsOn f j := by
  rintro ⟨x, hx⟩
  apply hx
  rw [← hC, ← hC]
  exact eval_update C j hj x _


theorem all_read {n : ℕ} (C : B2Circuit n) : ∀ g : Fin C.size, C.IsRead (Sum.inr g) := by
  suffices H : ∀ d, ∀ g : Fin C.size, C.size - 1 - g.val = d → C.IsRead (Sum.inr g) from
    fun g => H _ g rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g hd
    by_cases hl : g.val + 1 < C.size
    · obtain ⟨h, hgh, hp⟩ := C.single_sink g hl
      have hr : C.IsRead (Sum.inr h) := ih (C.size - 1 - h.val) (by omega) h rfl
      rcases hp with hp | hp
      · have := B2Circuit.IsRead.pred₁ h hr
        rw [hp] at this
        exact this
      · have := B2Circuit.IsRead.pred₂ h hr
        rw [hp] at this
        exact this
    · have : g = ⟨C.size - 1, Nat.sub_lt C.size_pos Nat.one_pos⟩ := Fin.ext (by
        have := g.isLt; simp only; omega)
      subst this
      exact B2Circuit.IsRead.output

def ext {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n)) : B2Circuit n where
  size := C.size + U.card
  size_pos := by have := C.size_pos; omega
  op g := if h : g.val < C.size then C.op ⟨g.val, h⟩ else fun a _ => a
  pred₁ g := if h : g.val < C.size then (C.pred₁ ⟨g.val, h⟩ : Fin n ⊕ Fin g.val) else
    Sum.inr ⟨g.val - 1, by have := C.size_pos; have := g.isLt; omega⟩
  pred₂ g := if h : g.val < C.size then (C.pred₂ ⟨g.val, h⟩ : Fin n ⊕ Fin g.val) else
    Sum.inl (U.orderEmbOfFin rfl ⟨g.val - C.size, by have := g.isLt; omega⟩)
  single_sink g hg := by
    by_cases h : g.val + 1 < C.size
    · obtain ⟨h', hgh, hp⟩ := C.single_sink ⟨g.val, by omega⟩ h
      refine ⟨⟨h'.val, by have := h'.isLt; omega⟩, hgh, ?_⟩
      have hh : h'.val < C.size := h'.isLt
      rcases hp with hp | hp
      · left
        have : (C.pred₁ ⟨h'.val, hh⟩) = Sum.inr ⟨g.val, hgh⟩ := hp
        simp only [dif_pos hh]
        exact this
      · right
        have : (C.pred₂ ⟨h'.val, hh⟩) = Sum.inr ⟨g.val, hgh⟩ := hp
        simp only [dif_pos hh]
        exact this
    · refine ⟨⟨g.val + 1, hg⟩, by simp, Or.inl ?_⟩
      have h2 : ¬ (g.val + 1 < C.size) := h
      simp only [dif_neg h2]
      rfl

theorem ext_size {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n)) :
    (ext C U).size = C.size + U.card := rfl

theorem ext_lt {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∀ g : Fin C.size, gv (ext C U) x ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = gv C x g := by
  suffices H : ∀ m, ∀ g : Fin C.size, g.val = m →
      gv (ext C U) x ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = gv C x g from
    fun g => H _ g rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    rw [gv_eq, gv_eq C x g]
    have hg' : g.val < C.size := g.isLt
    have e1 : (ext C U).op ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = C.op g := by
      simp only [ext, dif_pos hg']
    have e2 : (ext C U).pred₁ ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = C.pred₁ g := by
      simp only [ext, dif_pos hg']
    have e3 : (ext C U).pred₂ ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = C.pred₂ g := by
      simp only [ext, dif_pos hg']
    have hs : ∀ p : Fin n ⊕ Fin g.val,
        Sum.elim x (fun k : Fin g.val => gv (ext C U) x
          ⟨k.val, by have := k.isLt; have := g.isLt; simp [ext_size]; omega⟩) p =
        Sum.elim x (fun k : Fin g.val => gv C x ⟨k.val, k.isLt.trans g.isLt⟩) p := by
      intro p
      rcases p with j | k
      · rfl
      · exact ih k.val (by omega) ⟨k.val, k.isLt.trans g.isLt⟩ rfl
    rw [e1, e2, e3]
    simp only [hs]


theorem ext_chain {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∀ g (h1 : C.size - 1 ≤ g) (h2 : g < C.size + U.card),
      gv (ext C U) x ⟨g, h2⟩ = C.eval x := by
  intro g h1
  induction g, h1 using Nat.le_induction with
  | base =>
    intro h2
    have := ext_lt C U x ⟨C.size - 1, Nat.sub_lt C.size_pos Nat.one_pos⟩
    exact this
  | succ g hg ih =>
    intro h2
    rw [gv_eq]
    have h3 : ¬ (g + 1 < C.size) := by have := C.size_pos; omega
    have e1 : (ext C U).op ⟨g + 1, h2⟩ = fun a _ => a := by
      simp only [ext, dif_neg h3]
    have e2 : (ext C U).pred₁ ⟨g + 1, h2⟩ = Sum.inr ⟨g, show g < g + 1 by omega⟩ := by
      simp only [ext, dif_neg h3]
      rfl
    rw [e1, e2]
    exact ih (by omega)

theorem ext_eval {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n)) (x : Fin n → Bool) :
    (ext C U).eval x = C.eval x := by
  have := ext_chain C U x ((ext C U).size - 1) (by show C.size - 1 ≤ C.size + U.card - 1; omega)
    (by have := C.size_pos; show C.size + U.card - 1 < C.size + U.card; omega)
  exact this

theorem ext_nondeg {n : ℕ} (C : B2Circuit n) (U : Finset (Fin n))
    (hU : ∀ j, ¬ Used C j → j ∈ U) : (ext C U).NonDegenerate := by
  intro j
  by_cases hj : Used C j
  · obtain ⟨g, hg⟩ := hj
    have hg' : g.val < C.size := g.isLt
    have hr := all_read (ext C U) ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩
    rcases hg with hg | hg
    · have := B2Circuit.IsRead.pred₁ _ hr
      have e : (ext C U).pred₁ ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = Sum.inl j := by
        simp only [ext, dif_pos hg']
        exact hg
      rw [e] at this
      exact this
    · have := B2Circuit.IsRead.pred₂ _ hr
      have e : (ext C U).pred₂ ⟨g.val, by have := g.isLt; simp [ext_size]; omega⟩ = Sum.inl j := by
        simp only [ext, dif_pos hg']
        exact hg
      rw [e] at this
      exact this
  · have hjU := hU j hj
    have : j ∈ Set.range (U.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hjU
    obtain ⟨i, hi⟩ := this
    have hlt : C.size + i.val < (ext C U).size := by
      have := i.isLt; show C.size + i.val < C.size + U.card; omega
    have hr := all_read (ext C U) ⟨C.size + i.val, hlt⟩
    have := B2Circuit.IsRead.pred₂ _ hr
    have h3 : ¬ (C.size + i.val < C.size) := by omega
    have e : (ext C U).pred₂ ⟨C.size + i.val, hlt⟩ = Sum.inl j := by
      simp only [ext, dif_neg h3]
      rw [← hi]
      congr 3
      omega
    rw [e] at this
    exact this


theorem ev_log (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ η * n := by
  have h := Real.isLittleO_log_id_atTop.def hη
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have := Real.log_nonneg hn1
  simpa [Real.norm_eq_abs, abs_of_nonneg this, abs_of_nonneg (by linarith : (0:ℝ) ≤ n)] using hn

theorem ev_ge (a : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, a ≤ (n : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop a)

theorem final_ineq (n c δ C₁ E : ℝ) (hn : 1 ≤ n) (hC : 0 < C₁)
    (hE1 : (2 : ℝ) ^ (n - 2) / n ^ (2 * c) ≤ E)
    (hE2 : E ≤ C₁ * n * (2 : ℝ) ^ ((1 - δ) * n))
    (h : Real.log (4 * C₁) + (2 * c + 1) * Real.log n < δ * n * Real.log 2) : False := by
  have hn0 : 0 < n := by linarith
  have hpos : 0 < (2 : ℝ) ^ (n - 2) / n ^ (2 * c) := by positivity
  have hl := Real.log_le_log hpos (hE1.trans hE2)
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow hn0, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC.ne' hn0.ne', Real.log_rpow (by norm_num)] at hl
  have h4 : Real.log (4 * C₁) = 2 * Real.log 2 + Real.log C₁ := by
    rw [Real.log_mul (by norm_num) hC.ne']
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [h4] at h
  nlinarith

end CutwidthCircuitLB.Dev43

namespace CutwidthCircuitLB

open Dev43 in
theorem chk_theorem_4_3 (α : ℝ) (hα : 0 < α) (hcw : CubicCutwidthAtMost α) (c : ℝ) (hc : 1 < c)
    (F : (n : ℕ) → (Fin n → Bool) → Bool) (hF : SumsetBalanced c F) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : B2Circuit n, C.Computes (F n) →
      (1 + 1 / α - ε) * (n : ℝ) < (C.size : ℝ) := by
  classical
  obtain ⟨δ, hδ, C₀, N', hL⟩ := lemma_3_1 α hα hcw (1 + 1 / α - ε / 2) (by linarith)
  obtain ⟨N₂, h42⟩ := corollary_4_2 c hc F hF
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by linarith
  set C₁ := max C₀ 1 with hC₁
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have e1 := ev_log (ε * Real.log 2 / (4 * c)) (by positivity)
  have e1' := ev_ge (4 / ε)
  have e2 := ev_log (δ * Real.log 2 / (2 * (2 * c + 1))) (by positivity)
  have e2' := ev_ge (2 * Real.log (4 * C₁) / (δ * Real.log 2) + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (e1.and (e1'.and (e2.and (e2'.and (Filter.eventually_ge_atTop (max (max N' N₂) 1))))))
  refine ⟨N, fun n hn C hC => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hN n hn
  simp only [max_le_iff] at a5
  obtain ⟨⟨hN'n, hN2n⟩, hn1⟩ := a5
  by_contra hlt
  push_neg at hlt
  obtain ⟨i1, i2, i3, i4⟩ := h42 n hN2n
  let U : Finset (Fin n) := Finset.univ.filter (fun j => ¬ Used C j)
  have hUcard : (U.card : ℝ) ≤ c * Real.logb 2 n + 1 := by
    refine le_trans ?_ i3
    have hsub : (↑U : Set (Fin n)) ⊆ {j | ¬ DependsOn (F n) j} := by
      intro j hj
      simp only [U, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
      exact not_dependsOn C _ hC j hj
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : c * Real.logb 2 n ≤ ε / 4 * n := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hL2]
    have := mul_le_mul_of_nonneg_left a1 hc0.le
    have e : c * (ε * Real.log 2 / (4 * c) * n) = ε / 4 * n * Real.log 2 := by
      field_simp
    linarith
  have h1ε : 1 ≤ ε / 4 * n := by
    rw [div_le_iff₀ hε] at a2
    nlinarith
  have hsize : (((ext C U).size : ℕ) : ℝ) ≤ (1 + 1 / α - ε / 2) * n := by
    rw [ext_size]
    push_cast
    linarith
  have hnd : (ext C U).NonDegenerate := ext_nondeg C U (fun j hj => by simp [U, hj])
  obtain ⟨R, hRc, -, -, -, hRe⟩ := hL n hN'n (ext C U) hnd hsize
  have heq : (ext C U).eval = F n := funext fun x => (ext_eval C U x).trans (hC x)
  rw [heq] at hRc
  have hE := i4 R hRc
  have hE2 : (R.numEdges : ℝ) ≤ C₁ * n * (2 : ℝ) ^ ((1 - δ) * n) := by
    refine hRe.trans ?_
    have : C₀ ≤ C₁ := le_max_left _ _
    have : 0 ≤ (n : ℝ) * (2 : ℝ) ^ ((1 - δ) * n) := by positivity
    nlinarith
  have hX : 2 * Real.log (4 * C₁) ≤ ((n : ℝ) - 1) * (δ * Real.log 2) := by
    have := (div_le_iff₀ (by positivity : 0 < δ * Real.log 2)).1
      (show 2 * Real.log (4 * C₁) / (δ * Real.log 2) ≤ (n : ℝ) - 1 by linarith)
    exact this
  have hY : (2 * c + 1) * Real.log n ≤ δ * Real.log 2 * n / 2 := by
    have := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ 2 * c + 1)
    have e : (2 * c + 1) * (δ * Real.log 2 / (2 * (2 * c + 1)) * n) = δ * Real.log 2 * n / 2 := by
      field_simp
    linarith
  exact final_ineq n c δ C₁ R.numEdges hnR hC₁pos hE hE2 (by
    have : 0 < δ * Real.log 2 := by positivity
    nlinarith)

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_theorem_4_3 := @CutwidthCircuitLB.chk_theorem_4_3
