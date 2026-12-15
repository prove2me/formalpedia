-- Prove2me | solution 1 for NearestDSM.theorem_3_10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T21:49:07.555804+00:00
-- url     : https://prove2.me/submissions/57310093-0374-4c4e-84e9-3eb7817e447e

import Mathlib
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_cd.hex_36.Def_NearestDSM_IsMaximalM
import Definitions.hex_90.hex_34.Def_NearestDSM_IsConnectedMat

open Classical Matrix NearestDSM

private def rowVal {n : ℕ} (d : Dual n) (a : Fin (n + 1)) : ℝ :=
  Fin.lastCases (0 : ℝ) (fun r => d (Sum.inr r)) a

private lemma Amat_transpose_mulVec_apply {n : ℕ} (y : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) = y (Sum.inl b) + rowVal y a := by
  simp only [mulVec, dotProduct, transpose_apply, Amat, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hc : ∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * y (Sum.inl j) = y (Sum.inl b) := by simp
  rw [hc]; congr 1; unfold rowVal
  refine Fin.lastCases ?_ (fun r => by simp [Fin.castSucc_inj]) a
  simp [fun r : Fin n => (Fin.castSucc_ne_last r).symm]

private lemma Ymat_add_smul {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y w : Dual n) (t : ℝ) (a b : Fin (n + 1)) :
    Ymat Xh (y + t • w) a b = Ymat Xh y a b + t * ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) := by
  unfold Ymat; rw [show WithLp.ofLp (y + t • w) = WithLp.ofLp y + t • WithLp.ofLp w from rfl]
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma ker_eq_zero_of_connected {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Dual n) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hM : IsMaximalM Xh y M)
    (hconn : IsConnectedMat M) (w : Dual n)
    (hw : ∀ a b, 0 ≤ Ymat Xh y a b → ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) = 0) : w = 0 := by
  let pot : Fin (n + 1) ⊕ Fin (n + 1) → ℝ := Sum.elim (rowVal w) (fun b => -w (Sum.inl b))
  have hpot : ∀ u v, (bipGraph M).Reachable u v → pot u = pot v := by
    intro u v hreach
    have hedge : ∀ u v, (bipGraph M).Adj u v → pot u = pot v := by
      intro u v hadj; rw [bipGraph, SimpleGraph.fromRel_adj] at hadj
      have hkey : ∀ a b, M a b ≠ 0 → pot (Sum.inl a) = pot (Sum.inr b) := fun a b hne => by
        have hnn : 0 ≤ Ymat Xh y a b := by
          by_contra hlt; exact hne ((hM.1 a b).2.2 (lt_of_not_ge hlt))
        have h0 := hw a b hnn; rw [Amat_transpose_mulVec_apply] at h0
        dsimp only [pot, Sum.elim_inl, Sum.elim_inr]; linarith
      rcases hadj.2 with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, b, rfl, rfl, hne⟩
      · exact hkey a b hne
      · exact (hkey a b hne).symm
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  have h0 : pot (Sum.inl (Fin.last n)) = 0 := by simp [pot, rowVal]
  ext i; simp only [WithLp.ofLp_zero, Pi.zero_apply]; rcases i with b | r
  · have hr := hpot (Sum.inr b) (Sum.inl (Fin.last n)) (hconn.preconnected _ _)
    rw [h0] at hr; dsimp only [pot, Sum.elim_inr] at hr; linarith
  · have hr := hpot (Sum.inl (Fin.castSucc r)) (Sum.inl (Fin.last n)) (hconn.preconnected _ _)
    rw [h0] at hr; simpa [pot, rowVal] using hr

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt y : Dual n)
    (hy : y ∈ equivClass Xh yt) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : IsMaximalM Xh y M) :
    y ∈ Set.extremePoints ℝ (equivClass Xh yt) ↔ IsConnectedMat M := by
  constructor
  · intro hext; by_contra hnc; let G := bipGraph M
    obtain ⟨v₀, hnr⟩ : ∃ v₀, ¬ G.Reachable (Sum.inl (Fin.last n)) v₀ := by
      by_contra hall; push Not at hall
      exact hnc ⟨fun u v => (hall u).symm.trans (hall v)⟩
    let κ₁ := G.connectedComponentMk v₀
    have hκ : G.connectedComponentMk (Sum.inl (Fin.last n)) ≠ κ₁ :=
      fun heq => hnr (SimpleGraph.ConnectedComponent.exact heq)
    let w : Dual n := WithLp.toLp 2 (Sum.elim
      (fun b => if G.connectedComponentMk (Sum.inr b) = κ₁ then (-1 : ℝ) else 0)
      (fun r => if G.connectedComponentMk (Sum.inl (Fin.castSucc r)) = κ₁ then (1 : ℝ) else 0))
    have hw_ne : w ≠ 0 := fun hw0 => by
      rcases v₀ with a | b
      · have hlt : a.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) fun h =>
          hκ (congrArg (G.connectedComponentMk ∘ Sum.inl) (Fin.ext h.symm))
        have h1 : w (Sum.inr ⟨a.1, hlt⟩) = 1 := by
          simp [w, show Fin.castSucc ⟨a.1, hlt⟩ = a from Fin.ext rfl, κ₁]
        have h0 : w (Sum.inr ⟨a.1, hlt⟩) = 0 := by rw [hw0]; rfl
        linarith
      · have h1 : w (Sum.inl b) = -1 := by simp [w, κ₁]
        have h0 : w (Sum.inl b) = 0 := by rw [hw0]; rfl
        linarith
    have hAw : ∀ a b, ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) =
        (if G.connectedComponentMk (Sum.inl a) = κ₁ then (1 : ℝ) else 0) -
          (if G.connectedComponentMk (Sum.inr b) = κ₁ then 1 else 0) := fun a b => by
      rw [Amat_transpose_mulVec_apply]
      have hrow : rowVal w a = if G.connectedComponentMk (Sum.inl a) = κ₁ then 1 else 0 := by
        refine Fin.lastCases (motive := fun x => rowVal w x =
            if G.connectedComponentMk (Sum.inl x) = κ₁ then 1 else 0)
          (by simp [rowVal, if_neg hκ]) (fun r => by simp [rowVal, w, κ₁]) a
      have hcol : w (Sum.inl b) = -(if G.connectedComponentMk (Sum.inr b) = κ₁ then (1 : ℝ) else 0) := by
        simp only [w, Sum.elim_inl]; split_ifs <;> ring
      rw [hrow, hcol]; ring
    have hAw_nn : ∀ a b, 0 ≤ Ymat Xh y a b → ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) = 0 := fun a b hnn => by
      have hM1 : M a b ≠ 0 := by rw [hM.2 a b hnn]; norm_num
      have hadj : G.Adj (Sum.inl a) (Sum.inr b) := by
        dsimp only [G]; rw [bipGraph, SimpleGraph.fromRel_adj]; exact ⟨by simp, Or.inl ⟨a, b, rfl, rfl, hM1⟩⟩
      rw [hAw, SimpleGraph.ConnectedComponent.sound hadj.reachable, sub_self]
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a b, Ymat Xh y a b < 0 → ε < -Ymat Xh y a b := by
      let s := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => Ymat Xh y p.1 p.2 < 0
      by_cases hs : s.Nonempty
      · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image s (fun p => -Ymat Xh y p.1 p.2) hs
        have hp₀_lt : Ymat Xh y p₀.1 p₀.2 < 0 := (Finset.mem_filter.mp hp₀).2
        exact ⟨(-Ymat Xh y p₀.1 p₀.2) / 2, by linarith, fun a b hab => by
          linarith [hmin (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)]⟩
      · exact ⟨1, one_pos, fun a b hab => absurd ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩ hs⟩
    have hmem : ∀ sgn : ℝ, |sgn| = 1 → y + (sgn * ε) • w ∈ equivClass Xh yt := fun sgn hsgn => by
      change Xmat Xh (y + (sgn * ε) • w) = Xmat Xh yt; rw [← hy]; ext a b; unfold Xmat
      by_cases hnn : 0 ≤ Ymat Xh y a b
      · rw [Ymat_add_smul, hAw_nn a b hnn, mul_zero, add_zero]
      · have hlt : Ymat Xh y a b < 0 := lt_of_not_ge hnn
        have hbd : |((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b)| ≤ 1 := by rw [hAw]; split_ifs <;> norm_num
        have h1 : |sgn * ε * ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b)| ≤ ε := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
          exact mul_le_of_le_one_right hε_pos.le hbd
        have hneg : Ymat Xh (y + (sgn * ε) • w) a b < 0 := by
          rw [Ymat_add_smul]; linarith [(abs_le.mp h1).2, hε_lt a b hlt]
        rw [max_eq_right hneg.le, max_eq_right hlt.le]
    have hseg : y ∈ openSegment ℝ (y + ε • w) (y - ε • w) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by ext i; simp; ring⟩
    have heq := (mem_extremePoints.mp hext).2 (y + ε • w) (by simpa using hmem 1 (by norm_num))
      (y - ε • w) (by simpa [sub_eq_add_neg, neg_smul] using hmem (-1) (by norm_num)) hseg
    have h0 : ε • w = 0 := by have := congrArg (· - y) heq.1; simpa using this
    exact hw_ne ((smul_eq_zero.mp h0).resolve_left hε_pos.ne')
  · intro hconn; rw [mem_extremePoints]
    refine ⟨hy, fun x₁ hx₁ x₂ hx₂ ⟨a₁, a₂, ha₁, ha₂, ha12, hcomb⟩ => ?_⟩
    have hker : ∀ a b, 0 ≤ Ymat Xh y a b → ((Amat n)ᵀ *ᵥ WithLp.ofLp (x₁ - x₂)) (a, b) = 0 := fun a b hnn => by
      have hX1 : Xmat Xh x₁ a b = Xmat Xh y a b := (congrFun (congrFun hx₁ a) b).trans (congrFun (congrFun hy a) b).symm
      have hX2 : Xmat Xh x₂ a b = Xmat Xh y a b := (congrFun (congrFun hx₂ a) b).trans (congrFun (congrFun hy a) b).symm
      have hY12 : Ymat Xh x₁ a b = Ymat Xh x₂ a b := by
        rcases lt_or_eq_of_le hnn with hpos | hzero
        · have hpos_of : ∀ z, Xmat Xh z a b = Xmat Xh y a b → Ymat Xh z a b = Ymat Xh y a b := fun z hXz => by
            unfold Xmat at hXz; rw [max_eq_left hpos.le] at hXz
            by_cases hp : 0 ≤ Ymat Xh z a b
            · rwa [max_eq_left hp] at hXz
            · rw [max_eq_right (le_of_not_ge hp)] at hXz; linarith
          exact (hpos_of x₁ hX1).trans (hpos_of x₂ hX2).symm
        · have hle_of : ∀ z, Xmat Xh z a b = Xmat Xh y a b → Ymat Xh z a b ≤ 0 := fun z hXz => by
            have := le_max_left (Ymat Xh z a b) 0; change Ymat Xh z a b ≤ Xmat Xh z a b at this
            rw [hXz] at this; unfold Xmat at this; rw [← hzero, max_self] at this; exact this
          have hlin : a₁ * Ymat Xh x₁ a b + a₂ * Ymat Xh x₂ a b = 0 := by
            suffices hs : a₁ * Ymat Xh x₁ a b + a₂ * Ymat Xh x₂ a b = Ymat Xh y a b by linarith
            rw [← hcomb]; unfold Ymat
            have hof : WithLp.ofLp (a₁ • x₁ + a₂ • x₂) = a₁ • WithLp.ofLp x₁ + a₂ • WithLp.ofLp x₂ := rfl
            rw [hof, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul]
            have : a₁ * Xh a b + a₂ * Xh a b = Xh a b := by rw [← add_mul, ha12, one_mul]
            linarith
          have ht1 := mul_nonpos_of_nonneg_of_nonpos ha₁.le (hle_of x₁ hX1)
          have ht2 := mul_nonpos_of_nonneg_of_nonpos ha₂.le (hle_of x₂ hX2)
          have hz1 : Ymat Xh x₁ a b = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha₁.ne'
          have hz2 : Ymat Xh x₂ a b = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha₂.ne'
          rw [hz1, hz2]
      unfold Ymat at hY12
      have hof : WithLp.ofLp (x₁ - x₂) = WithLp.ofLp x₁ - WithLp.ofLp x₂ := rfl
      rw [hof, mulVec_sub, Pi.sub_apply]; linarith
    rcases sub_eq_zero.mp (ker_eq_zero_of_connected Xh y M hM hconn (x₁ - x₂) hker) with rfl
    have hyx : x₁ = y := by rw [← hcomb, ← add_smul, ha12, one_smul]
    exact ⟨hyx, hyx⟩
