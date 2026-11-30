-- Prove2me | solution 1 for ProportionalGroupDivision.Main.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:31:11.85891+00:00
-- url     : https://prove2.me/submissions/b15249d6-ed14-4ed2-a746-5c690f30742b

import Mathlib
import Definitions.hex_2a.hex_b2.Def_ProportionalGroupDivision_Main_Structured
import Definitions.hex_54.hex_ae.Def_ProportionalGroupDivision_Main_Discrepancy

open scoped BigOperators

namespace ProportionalGroupDivision.Main.TreeAux

theorem C_nonneg (C : ℝ) (hC : TopDownBound C) : 0 ≤ C := by
  have hs : IsStructured (fun (_ : Fin 1) (g : Fin 0) => (Fin.elim0 g : ℝ)) (fun _ => (1:ℝ)) :=
    ⟨fun _ => one_pos, fun a b _ => le_refl _, fun _ g => g.elim0, fun _ g => g.elim0⟩
  obtain ⟨x, -, hx⟩ := hC 1 0 (fun _ => 1) (fun _ g => Fin.elim0 g) (fun g => Fin.elim0 g) hs
    (fun g => g.elim0)
  have h := hx 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero] at h
  have h1 : 0 < Real.logb 2 (4 * max 1 (((1:ℕ):ℝ) / 1)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have h2 : 0 < Real.sqrt (1 * Real.logb 2 (4 * 1 / 1)) :=
    Real.sqrt_pos.mpr (by rw [one_mul]; exact Real.logb_pos (by norm_num) (by norm_num))
  by_contra hneg
  push Not at hneg
  have : C * Real.logb 2 (4 * max 1 (((1:ℕ):ℝ) / 1)) * Real.sqrt (1 * Real.logb 2 (4 * 1 / 1)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) h2
  linarith

theorem group_le {n : ℕ} {γ : Type*} (B : Fin n → γ → ℝ) (δ : Fin n → ℝ)
    (h : IsStructured B δ) (g : γ) (v : ℝ) (hv : 0 < v) :
    ∑ j, (if δ j ≤ v then B j g else 0) ≤ v := by
  classical
  by_cases hex : ∃ j, δ j ≤ v
  · let s := Finset.univ.filter (fun j => δ j ≤ v)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, by simp [s, hj]⟩
    have hj0 : δ (s.min' hs) ≤ v := (Finset.mem_filter.mp (s.min'_mem hs)).2
    calc ∑ j, (if δ j ≤ v then B j g else 0)
        ≤ ∑ j, (if s.min' hs ≤ j then B j g else 0) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h1 : δ j ≤ v
          · have : s.min' hs ≤ j := s.min'_le j (by simp [s, h1])
            simp [h1, this]
          · simp only [h1, if_false]
            split_ifs
            · exact (h.2.2.1 j g).1
            · exact le_refl _
      _ = ∑ j ∈ Finset.univ.filter (fun j => s.min' hs ≤ j), B j g := (Finset.sum_filter _ _).symm
      _ ≤ δ (s.min' hs) := h.2.2.2 _ g
      _ ≤ v := hj0
  · push Not at hex
    have : ∑ j, (if δ j ≤ v then B j g else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [not_le.mpr (hex j)])
    rw [this]; exact hv.le

theorem cor7_gen (C : ℝ) (hC : TopDownBound C) {ι : Type} [Fintype ι] [DecidableEq ι]
    (nn : ι → ℕ) {γ : Type} [Fintype γ] [DecidableEq γ]
    (A : (i : ι) → Fin (nn i) → γ → ℝ) (Δ : (i : ι) → Fin (nn i) → ℝ)
    (hA : ∀ i, IsStructured (A i) (Δ i)) (D R : ℝ) (hD : 0 < D) (hDΔ : ∀ i j, D ≤ Δ i j)
    (hR : ∀ i j i' j', Δ i j / Δ i' j' ≤ R) (x₀ : γ → ℝ) (hx₀ : ∀ g, x₀ g ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : γ → ℝ, (∀ g, x g = 0 ∨ x g = 1) ∧ ∀ i j,
      |∑ g, A i j g * (x₀ g - x g)| ≤
        C * Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) *
          Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
  classical
  have hC0 := C_nonneg C hC
  let P := (Σ i, Fin (nn i))
  let N := Fintype.card P
  let e0 : P ≃ Fin N := Fintype.equivFin P
  let f : Fin N → ℝ := fun l => Δ (e0.symm l).1 (e0.symm l).2
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  let e : Fin N ≃ P := (Fin.revPerm.trans (Tuple.sort f)).trans e0.symm
  have he : ∀ l, e l = e0.symm (Tuple.sort f (Fin.rev l)) := fun l => rfl
  let Δp : P → ℝ := fun p => Δ p.1 p.2
  have hanti : Antitone (fun l => Δp (e l)) := by
    intro l l' hll'
    have := hmono (Fin.rev_le_rev.mpr hll')
    simpa [Δp, he, f] using this
  let eg : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let M := Fintype.card γ
  let A' : Matrix (Fin N) (Fin M) ℝ := fun l c => A (e l).1 (e l).2 (eg.symm c)
  let Δ' : Fin N → ℝ := fun l => (Fintype.card ι : ℝ) * Δp (e l)
  have hcard : ∀ _ : Fin N, (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    intro l
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨(e l).1⟩
    exact_mod_cast this
  have hΔpos : ∀ p : P, 0 < Δp p := fun p => (hA p.1).1 p.2
  have hstruct : IsStructured A' Δ' := by
    refine ⟨fun l => mul_pos (by linarith [hcard l]) (hΔpos _), ?_, ?_, ?_⟩
    · intro l l' hll'
      exact mul_le_mul_of_nonneg_left (hanti hll') (by linarith [hcard l])
    · intro l c
      exact (hA (e l).1).2.2.1 (e l).2 (eg.symm c)
    · intro l c
      set v := Δp (e l)
      let F : P → ℝ := fun p => A p.1 p.2 (eg.symm c)
      have hF : ∀ p, 0 ≤ F p := fun p => ((hA p.1).2.2.1 p.2 _).1
      calc ∑ h ∈ Finset.univ.filter (fun h => l ≤ h), A' h c
          = ∑ h, (if l ≤ h then F (e h) else 0) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ h, (if Δp (e h) ≤ v then F (e h) else 0) := by
            apply Finset.sum_le_sum
            intro h _
            by_cases h1 : l ≤ h
            · simp [h1, hanti h1, v]
            · simp only [h1, if_false]
              split_ifs
              · exact hF _
              · exact le_refl _
        _ = ∑ p, (if Δp p ≤ v then F p else 0) :=
            Equiv.sum_comp e (fun p => if Δp p ≤ v then F p else 0)
        _ = ∑ i, ∑ j, (if Δ i j ≤ v then A i j (eg.symm c) else 0) := by
            rw [Fintype.sum_sigma]
        _ ≤ ∑ _i : ι, v := Finset.sum_le_sum (fun i _ =>
            group_le (A i) (Δ i) (hA i) (eg.symm c) v (hΔpos _))
        _ = Δ' l := by simp [Δ', v]
  obtain ⟨x', hx'01, hx'⟩ := hC N M Δ' A' (fun c => x₀ (eg.symm c)) hstruct (fun c => hx₀ _)
  refine ⟨fun g => x' (eg g), fun g => hx'01 _, ?_⟩
  intro i j
  set l := e.symm ⟨i, j⟩ with hldef
  have hl : e l = ⟨i, j⟩ := e.apply_symm_apply _
  have key := hx' l
  have hsum : ∑ c, A' l c * ((fun c => x₀ (eg.symm c)) c - x' c) =
      ∑ g, A i j g * (x₀ g - x' (eg g)) := by
    rw [← Equiv.sum_comp eg]
    have hgen : ∀ p : P, p = ⟨i, j⟩ → ∑ g, A p.1 p.2 g * (x₀ g - x' (eg g)) =
        ∑ g, A i j g * (x₀ g - x' (eg g)) := by
      rintro p rfl; rfl
    simpa [A'] using hgen (e l) hl
  rw [hsum] at key
  refine le_trans key ?_
  have hN : ((N : ℕ) : ℝ) = ∑ i, (nn i : ℝ) := by
    simp [N, P, Fintype.card_sigma]
  have hl0 : 0 < N := Fin.pos l
  set lN : Fin N := ⟨N - 1, by omega⟩
  set l0 : Fin N := ⟨0, by omega⟩
  have hlast : D ≤ Δ' lN := by
    have h1 := hcard l
    have h2 : D ≤ Δp (e lN) := hDΔ _ _
    calc D = 1 * D := by ring
      _ ≤ (Fintype.card ι : ℝ) * Δp (e lN) :=
          mul_le_mul h1 h2 hD.le (by linarith)
  have hΔ'l : Δ' l = (Fintype.card ι : ℝ) * Δ i j := by
    show (Fintype.card ι : ℝ) * Δp (e l) = _
    rw [hl]
  have hL1 : Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) ≤
      Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply max_le_max (le_refl _)
    rw [hN]
    apply div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => by positivity)) hD hlast
  have hL1pos : 0 ≤ Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) :=
    (Real.logb_pos (by norm_num) (by
      have := le_max_left 1 (((N:ℕ):ℝ) / Δ' lN); linarith)).le
  have hratio : 4 * Δ' l0 / Δ' lN ≤ 4 * R := by
    have hc : (0:ℝ) < Fintype.card ι := by linarith [hcard l]
    have : 4 * Δ' l0 / Δ' lN = 4 * (Δp (e l0) / Δp (e lN)) := by
      simp only [Δ']
      field_simp
    rw [this]
    have := hR (e l0).1 (e l0).2 (e lN).1 (e lN).2
    linarith
  have hrpos : 0 < 4 * Δ' l0 / Δ' lN := by
    have := hstruct.1 l0; have := hstruct.1 lN; positivity
  have hL2 : Real.logb 2 (4 * Δ' l0 / Δ' lN) ≤ Real.logb 2 (4 * R) :=
    Real.logb_le_logb_of_le (by norm_num) hrpos hratio
  have hsq : Real.sqrt (Δ' l * Real.logb 2 (4 * Δ' l0 / Δ' lN)) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
    apply Real.sqrt_le_sqrt
    rw [← hΔ'l]
    exact mul_le_mul_of_nonneg_left hL2 (hstruct.1 l).le
  calc C * Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) *
        Real.sqrt (Δ' l * Real.logb 2 (4 * Δ' l0 / Δ' lN))
      ≤ C * Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) *
          Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hL1 hC0) hsq (Real.sqrt_nonneg _)
        exact mul_nonneg hC0 (le_trans hL1pos hL1)

end ProportionalGroupDivision.Main.TreeAux


namespace ProportionalGroupDivision.Main.TreeAux

noncomputable def qq (x : ℝ) : ℝ := x ^ ((1:ℝ)/4)

theorem qq_pow4 {x : ℝ} (hx : 0 ≤ x) : qq x ^ 4 = x := by
  unfold qq
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem qq_pos {x : ℝ} (hx : 0 < x) : 0 < qq x := Real.rpow_pos_of_pos hx _

theorem qq_one : qq 1 = 1 := by simp [qq]

theorem arith_step (K c : ℕ) (hK : 2 ≤ K) (h1 : K ≤ 3 * c) (h2 : 3 * c ≤ 2 * K) :
    (1 + Real.logb 2 K) * Real.sqrt K / c ≤ 300 * (1 / qq c - 1 / qq K) := by
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hc1 : 1 ≤ c := by omega
  have hcr : (1:ℝ) ≤ c := by exact_mod_cast hc1
  have h1r : (K:ℝ) ≤ 3 * c := by exact_mod_cast h1
  have h2r : 3 * (c:ℝ) ≤ 2 * K := by exact_mod_cast h2
  set Q := qq K with hQ
  set Qc := qq c with hQc
  have hQ4 : Q ^ 4 = K := qq_pow4 (by linarith)
  have hQc4 : Qc ^ 4 = c := qq_pow4 (by linarith)
  have hQpos : 0 < Q := qq_pos (by linarith)
  have hQcpos : 0 < Qc := qq_pos (by linarith)
  have hQ1 : 1 ≤ Q := by
    by_contra h; push Not at h
    have : Q ^ 4 < 1 := by
      calc Q ^ 4 < 1 ^ 4 := by gcongr
        _ = 1 := by norm_num
    linarith
  have hsq : Real.sqrt K = Q ^ 2 := by
    rw [← hQ4]
    rw [show Q ^ 4 = (Q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.logb 2 K ≤ 6 * Q := by
    have hlogK : Real.log K = 4 * Real.log Q := by
      rw [← hQ4, Real.log_pow]; norm_num
    have hlq : Real.log Q ≤ Q - 1 := Real.log_le_sub_one_of_pos hQpos
    have hl2 : (0.69:ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [Real.logb, div_le_iff₀ (by linarith), hlogK]
    nlinarith
  have hQcQ : 1.1 * Qc ≤ Q := by
    have : (1.1 * Qc) ^ 4 ≤ Q ^ 4 := by
      rw [mul_pow, hQc4, hQ4]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hQpos.le this
  have hL : (1 + Real.logb 2 K) * Real.sqrt K / c ≤ 21 / Q := by
    rw [hsq, div_le_div_iff₀ (by linarith) hQpos]
    have h7 : 1 + Real.logb 2 K ≤ 7 * Q := by linarith
    have : (1 + Real.logb 2 K) * Q ^ 2 * Q ≤ 7 * Q * Q ^ 2 * Q := by
      have : 0 ≤ Q ^ 2 * Q := by positivity
      nlinarith
    have hK3 : 7 * Q * Q ^ 2 * Q = 7 * Q ^ 4 := by ring
    rw [hQ4] at hK3
    nlinarith
  have hR : 30 / Q ≤ 300 * (1 / Qc - 1 / Q) := by
    have : 1.1 / Q ≤ 1 / Qc := by
      rw [div_le_div_iff₀ hQpos hQcpos]; linarith
    have : 30 / Q = 300 * (1.1 / Q - 1 / Q) := by field_simp; ring
    rw [this]; gcongr
  have : 21 / Q ≤ 30 / Q := by gcongr; norm_num
  linarith

end ProportionalGroupDivision.Main.TreeAux

namespace ProportionalGroupDivision.Main.TreeAux

theorem split_bound (G Tc TT X c K : ℝ) (hc : 0 < c) (hrel : |Tc / c - TT / K| = |X| / c) :
    |G - TT / K| ≤ |G - Tc / c| + |X| / c := by
  calc |G - TT / K| = |(G - Tc / c) + (Tc / c - TT / K)| := by ring_nf
    _ ≤ |G - Tc / c| + |Tc / c - TT / K| := abs_add_le _ _
    _ = _ := by rw [hrel]

theorem tree_rec (C : ℝ) (hC : TopDownBound C) {k : ℕ} (n : Fin k → ℕ) {m : ℕ}
    (A : GroupMatrices n m) (Δ : (i : Fin k) → Fin (n i) → ℝ)
    (hA : ∀ i, IsStructured (A i) (Δ i)) (r d n0 : ℝ)
    (hr : ∀ (i : Fin k) (j : Fin (n i)) (i' : Fin k) (j' : Fin (n i')), Δ i j / Δ i' j' ≤ r)
    (hd : 0 < d) (hdn : d ≤ n0) (hn0 : ∀ i, (n i : ℝ) ≤ n0) (hdΔ : ∀ i j, d ≤ Δ i j) :
    ∀ K : ℕ, 1 ≤ K → ∀ S : Finset (Fin k), S.card = K → ∀ T : Finset (Fin m),
      ∃ τ : Fin m → Fin k, (∀ g ∈ T, τ g ∈ S) ∧ ∀ i ∈ S, ∀ j,
        |∑ g ∈ T.filter (fun g => τ g = i), A i j g - (∑ g ∈ T, A i j g) / K| ≤
          300 * C * Real.logb 2 (4 * (n0 / d)) * Real.sqrt (Real.logb 2 (4 * r)) *
            (1 - 1 / qq K) * Real.sqrt (Δ i j) := by
  classical
  have hC0 := C_nonneg C hC
  set Lg := Real.logb 2 (4 * (n0 / d)) with hLg
  set ρ := Real.sqrt (Real.logb 2 (4 * r)) with hρ
  have hn0d : 1 ≤ n0 / d := by rw [le_div_iff₀ hd]; linarith
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  intro K
  induction K using Nat.strong_induction_on with
  | _ K IH =>
  intro hK1 S hS T
  by_cases hK : K = 1
  · subst hK
    obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp hS
    refine ⟨fun _ => i0, fun g _ => Finset.mem_singleton_self _, ?_⟩
    intro i hi j
    rw [Finset.mem_singleton] at hi
    subst hi
    simp [qq_one]
  have hK2 : 2 ≤ K := by omega
  set a := K / 2 with ha
  set b := K - a with hb
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have haK : a < K := by omega
  have hbK : b < K := by omega
  obtain ⟨S1, hS1sub, hS1card⟩ := Finset.exists_subset_card_eq (show a ≤ S.card by omega)
  set S2 := S \ S1 with hS2
  have hS2card : S2.card = b := by
    rw [hS2, Finset.card_sdiff_of_subset hS1sub]; omega
  -- corollary 7 on the node
  let A'' : (i : ↥S) → Fin (n i) → ↥T → ℝ := fun i j g => A i j g
  have hA'' : ∀ i : ↥S, IsStructured (A'' i) (Δ i) := fun i =>
    ⟨(hA i).1, (hA i).2.1, fun j g => (hA i).2.2.1 j g, fun j g => (hA i).2.2.2 j g⟩
  have hx0 : ∀ g : ↥T, ((a : ℝ) / K) ∈ Set.Icc (0:ℝ) 1 := by
    intro g
    have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hKpos]; exact_mod_cast haK.le
  obtain ⟨x, hx01, hxb⟩ := cor7_gen C hC (fun i : ↥S => n i) A'' (fun i j => Δ i j) hA'' d r hd
    (fun i j => hdΔ i j) (fun i j i' j' => hr i j i' j') (fun _ => (a : ℝ) / K) hx0
  set T1 := T.filter (fun g => ∃ h : g ∈ T, x ⟨g, h⟩ = 1) with hT1
  set T2 := T \ T1 with hT2
  have hT1sub : T1 ⊆ T := Finset.filter_subset _ _
  obtain ⟨τ1, hτ1map, hτ1⟩ := IH a haK ha1 S1 hS1card T1
  obtain ⟨τ2, hτ2map, hτ2⟩ := IH b hbK hb1 S2 hS2card T2
  refine ⟨fun g => if g ∈ T1 then τ1 g else τ2 g, ?_, ?_⟩
  · intro g hg
    by_cases hg1 : g ∈ T1
    · simp only [hg1, if_true]; exact hS1sub (hτ1map g hg1)
    · simp only [hg1, if_false]
      exact (Finset.mem_sdiff.mp (hτ2map g (Finset.mem_sdiff.mpr ⟨hg, hg1⟩))).1
  intro i hi j
  -- the corollary-7 quantity
  set AT := ∑ g ∈ T, A i j g with hAT
  set AT1 := ∑ g ∈ T1, A i j g with hAT1
  set X := (a : ℝ) / K * AT - AT1 with hX
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hapos : (0:ℝ) < a := by exact_mod_cast ha1
  have hbpos : (0:ℝ) < b := by exact_mod_cast hb1
  have habK : (a:ℝ) + b = K := by exact_mod_cast (by omega : a + b = K)
  have hXeq : ∑ g : ↥T, A'' ⟨i, hi⟩ j g * ((a:ℝ) / K - x g) = X := by
    have hpt : ∀ g : ↥T, A'' ⟨i, hi⟩ j g * ((a:ℝ) / K - x g) =
        (a:ℝ) / K * A i j g - (if (g : Fin m) ∈ T1 then A i j g else 0) := by
      intro g
      have hmem : (g : Fin m) ∈ T1 ↔ x g = 1 := by
        rw [hT1, Finset.mem_filter]
        constructor
        · rintro ⟨-, h, hx⟩; exact hx
        · intro hx; exact ⟨g.2, g.2, hx⟩
      rcases hx01 g with h0 | h1
      · have : ¬ (g : Fin m) ∈ T1 := by rw [hmem, h0]; norm_num
        simp [A'', this, h0]; ring
      · have : (g : Fin m) ∈ T1 := hmem.mpr h1
        simp [A'', this, h1]; ring
    rw [Finset.sum_congr rfl (fun g _ => hpt g), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort T (fun g => A i j g),
      Finset.sum_coe_sort T (fun g => if g ∈ T1 then A i j g else 0)]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT1sub]
  have hEcor := hxb ⟨i, hi⟩ j
  rw [show (∑ g, A'' ⟨i, hi⟩ j g * ((fun _ => (a : ℝ) / K) g - x g)) = X from hXeq] at hEcor
  -- bound Ecor
  have hcardS : (Fintype.card ↥S : ℝ) = K := by rw [Fintype.card_coe, hS]
  have hNtot : (∑ i : ↥S, ((fun i : ↥S => n i) i : ℝ)) ≤ K * n0 := by
    rw [Finset.sum_coe_sort S (fun i => (n i : ℝ))]
    calc ∑ i ∈ S, (n i : ℝ) ≤ ∑ _i ∈ S, n0 := Finset.sum_le_sum (fun i _ => hn0 i)
      _ = K * n0 := by rw [Finset.sum_const, hS, nsmul_eq_mul]
  set lK := Real.logb 2 K with hlK
  have hlK0 : 0 ≤ lK := Real.logb_nonneg (by norm_num) (by exact_mod_cast hK1)
  have hΔ0 : 0 ≤ Δ i j := ((hA i).1 j).le
  set sΔ := Real.sqrt (Δ i j) with hsΔ
  have hsΔ0 : 0 ≤ sΔ := Real.sqrt_nonneg _
  have hEcor2 : |X| ≤ C * Lg * ρ * sΔ * ((1 + lK) * Real.sqrt K) := by
    refine le_trans hEcor ?_
    rw [hcardS]
    have hmax : max 1 ((∑ i : ↥S, ((fun i : ↥S => n i) i : ℝ)) / d) ≤ (n0 / d) * K := by
      have hK1r : (1:ℝ) ≤ K := by exact_mod_cast hK1
      apply max_le
      · nlinarith
      · rw [div_le_iff₀ hd]
        calc _ ≤ K * n0 := hNtot
          _ = n0 / d * K * d := by field_simp
    have hlog : Real.logb 2 (4 * max 1 ((∑ i : ↥S, ((fun i : ↥S => n i) i : ℝ)) / d)) ≤ Lg + lK := by
      have : Lg + lK = Real.logb 2 (4 * (n0 / d) * K) := by
        rw [Real.logb_mul (by positivity) (by positivity)]
      rw [this]
      apply Real.logb_le_logb_of_le (by norm_num)
      · have := le_max_left 1 ((∑ i : ↥S, ((fun i : ↥S => n i) i : ℝ)) / d); positivity
      · nlinarith
    have hsqrt : Real.sqrt (K * Δ i j * Real.logb 2 (4 * r)) = Real.sqrt K * sΔ * ρ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [hsqrt]
    have hsK : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
    have h1 : Lg + lK ≤ Lg * (1 + lK) := by nlinarith
    have hpos : 0 ≤ Real.sqrt K * sΔ * ρ := by positivity
    calc C * Real.logb 2 (4 * max 1 ((∑ i : ↥S, ((fun i : ↥S => n i) i : ℝ)) / d)) *
          (Real.sqrt K * sΔ * ρ) ≤ C * (Lg * (1 + lK)) * (Real.sqrt K * sΔ * ρ) := by
          apply mul_le_mul_of_nonneg_right _ hpos
          exact mul_le_mul_of_nonneg_left (le_trans hlog h1) hC0
      _ = C * Lg * ρ * sΔ * ((1 + lK) * Real.sqrt K) := by ring
  have hW : 0 ≤ C * Lg * ρ * sΔ := by
    have : 0 ≤ Lg := by linarith
    positivity
  -- generic finishing step
  have finish : ∀ (c : ℕ) (Tc G : ℝ), 1 ≤ c → K ≤ 3 * c → 3 * c ≤ 2 * K →
      |Tc / c - AT / K| = |X| / c →
      |G - Tc / c| ≤ 300 * C * Lg * ρ * (1 - 1 / qq c) * sΔ →
      |G - AT / K| ≤ 300 * C * Lg * ρ * (1 - 1 / qq K) * sΔ := by
    intro c Tc G hc1 hc2 hc3 hrel hIH
    have hcpos : (0:ℝ) < c := by exact_mod_cast hc1
    have har := arith_step K c hK2 hc2 hc3
    have hXc : |X| / c ≤ C * Lg * ρ * sΔ * (300 * (1 / qq c - 1 / qq K)) := by
      calc |X| / c ≤ C * Lg * ρ * sΔ * ((1 + lK) * Real.sqrt K) / c :=
            div_le_div_of_nonneg_right hEcor2 hcpos.le
        _ = C * Lg * ρ * sΔ * ((1 + lK) * Real.sqrt K / c) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left har hW
    have := split_bound G Tc AT X c K hcpos hrel
    nlinarith
  by_cases hi1 : i ∈ S1
  · have hfil : T.filter (fun g => (if g ∈ T1 then τ1 g else τ2 g) = i) =
        T1.filter (fun g => τ1 g = i) := by
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hgT, hτ⟩
        by_cases hg1 : g ∈ T1
        · simp only [hg1, if_true] at hτ; exact ⟨hg1, hτ⟩
        · simp only [hg1, if_false] at hτ
          have h2 := hτ2map g (Finset.mem_sdiff.mpr ⟨hgT, hg1⟩)
          rw [hτ] at h2
          exact absurd hi1 (Finset.mem_sdiff.mp h2).2
      · rintro ⟨hg1, hτ⟩
        exact ⟨hT1sub hg1, by simp only [hg1, if_true]; exact hτ⟩
    rw [hfil]
    refine finish a AT1 _ ha1 (by omega) (by omega) ?_ (hτ1 i hi1 j)
    have : AT1 / a - AT / K = -X / a := by
      rw [hX]; field_simp; ring
    rw [this, neg_div, abs_neg, abs_div, abs_of_pos hapos]
  · have hi2 : i ∈ S2 := Finset.mem_sdiff.mpr ⟨hi, hi1⟩
    have hfil : T.filter (fun g => (if g ∈ T1 then τ1 g else τ2 g) = i) =
        T2.filter (fun g => τ2 g = i) := by
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hgT, hτ⟩
        by_cases hg1 : g ∈ T1
        · simp only [hg1, if_true] at hτ
          have h1 := hτ1map g hg1
          rw [hτ] at h1
          exact absurd h1 hi1
        · simp only [hg1, if_false] at hτ
          exact ⟨Finset.mem_sdiff.mpr ⟨hgT, hg1⟩, hτ⟩
      · rintro ⟨hg2, hτ⟩
        have hg2' := Finset.mem_sdiff.mp hg2
        exact ⟨hg2'.1, by simp only [hg2'.2, if_false]; exact hτ⟩
    rw [hfil]
    have hAT2 : ∑ g ∈ T2, A i j g = AT - AT1 := by
      rw [hAT, hAT1, hT2, ← Finset.sum_sdiff hT1sub]; ring
    refine finish b (∑ g ∈ T2, A i j g) _ hb1 (by omega) (by omega) ?_ (hτ2 i hi2 j)
    rw [hAT2]
    have : (AT - AT1) / b - AT / K = X / b := by
      rw [hX]
      have hb' : (b:ℝ) = K - a := by linarith
      field_simp
      rw [hb']; ring
    rw [this, abs_div, abs_of_pos hbpos]

end ProportionalGroupDivision.Main.TreeAux

open ProportionalGroupDivision.Main ProportionalGroupDivision.Main.TreeAux

theorem solution (C : ℝ) (hC : TopDownBound C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (k : ℕ) (hk : 0 < k) (n : Fin k → ℕ), Antitone n → (∀ i, 0 < n i) →
      ∀ (m : ℕ) (A : GroupMatrices n m) (Δ : (i : Fin k) → Fin (n i) → ℝ),
        (∀ i, IsStructured (A i) (Δ i)) →
      ∀ r d : ℝ, (∀ (i : Fin k) (j : Fin (n i)) (i' : Fin k) (j' : Fin (n i')),
          Δ i j / Δ i' j' ≤ r) →
        0 < d → d ≤ (n ⟨0, hk⟩ : ℝ) → (∀ (i : Fin k) (j : Fin (n i)), d ≤ Δ i j) →
        ∃ σ : Fin m → Fin k, ∀ (i : Fin k) (j : Fin (n i)),
          |rowGain A σ i j - rowShare A i j| ≤
            C' * Xi C ((n ⟨0, hk⟩ : ℝ) / d) r * Real.sqrt (Δ i j) := by
  classical
  refine ⟨300, by norm_num, ?_⟩
  intro k hk n hanti hnpos m A Δ hA r d hr hd hdn hdΔ
  have hn0 : ∀ i, (n i : ℝ) ≤ (n ⟨0, hk⟩ : ℝ) := fun i =>
    by exact_mod_cast hanti (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
  obtain ⟨τ, -, hτ⟩ := tree_rec C hC n A Δ hA r d (n ⟨0, hk⟩) hr hd hdn hn0 hdΔ k hk
    Finset.univ (by simp) Finset.univ
  refine ⟨τ, fun i j => ?_⟩
  have hC0 := C_nonneg C hC
  have hn0d : 1 ≤ (n ⟨0, hk⟩ : ℝ) / d := by rw [le_div_iff₀ hd]; linarith
  have hLg : 0 ≤ Real.logb 2 (4 * ((n ⟨0, hk⟩ : ℝ) / d)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hX : 0 ≤ 300 * C * Real.logb 2 (4 * ((n ⟨0, hk⟩ : ℝ) / d)) *
      Real.sqrt (Real.logb 2 (4 * r)) := by positivity
  have hq : 0 < qq k := qq_pos (by exact_mod_cast hk)
  have h1 : 1 - 1 / qq k ≤ 1 := by
    have : 0 < 1 / qq k := by positivity
    linarith
  have hs := hτ i (Finset.mem_univ _) j
  have hsq : 0 ≤ Real.sqrt (Δ i j) := Real.sqrt_nonneg _
  have hrg : rowGain A τ i j = ∑ g ∈ Finset.univ.filter (fun g => τ g = i), A i j g := rfl
  have hrs : rowShare A i j = (∑ g ∈ Finset.univ, A i j g) / k := rfl
  rw [hrg, hrs]
  refine le_trans hs ?_
  simp only [Xi]
  have := mul_le_mul_of_nonneg_left h1 hX
  have := mul_le_mul_of_nonneg_right this hsq
  nlinarith
