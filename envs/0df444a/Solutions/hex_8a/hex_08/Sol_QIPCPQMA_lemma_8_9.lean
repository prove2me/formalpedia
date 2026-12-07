-- Prove2me | solution 1 for QIPCPQMA.lemma_8_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:57:00.555813+00:00
-- url     : https://prove2.me/submissions/d3ed59a8-b2ea-4591-81ea-94c2d2bf76a2

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace Sol
open Matrix QIPCPQMA

theorem l64 (C : CodeSetup) (W : PauliBasis) (u v : F2Vec C.M)
    (hu : C.H W *ᵥ u = 0) (hv : C.H W *ᵥ v = 0) (huv : (hamming u v : ℕ∞) < C.dW W) :
    C.K W *ᵥ u = C.K W *ᵥ v := by
  have hw0 : C.H W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, hu, hv, sub_zero]
  have hmem : (u - v) ∈ Set.range (fun y => (C.H' W)ᵀ *ᵥ y) := by
    by_contra hn
    have : C.dW W ≤ (hw (u - v) : ℕ∞) := by
      unfold CodeSetup.dW dqW
      exact iInf₂_le (u - v) ⟨hw0, hn⟩
    exact absurd huv (not_lt.2 this)
  obtain ⟨y, hy⟩ := hmem
  have hK : C.K W * (C.H' W)ᵀ = 0 := by
    cases W
    · exact C.logical.2.2.2.2.2.2.2.1
    · exact C.logical.2.2.2.2.2.2.2.2
  have : C.K W *ᵥ (u - v) = 0 := by
    rw [← hy]; simp only []; rw [Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub] at this; exact sub_eq_zero.1 this

theorem l65 (C : CodeSetup) (W : PauliBasis) (p : F2Vec C.M)
    (hp : BelowEtaD (C.η W) (C.dW W) (hw p)) (v : F2Vec (C.BW W)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) = C.K W *ᵥ (C.E W *ᵥ v) := by
  have hgen : IsGenerator (C.H W) (C.E W) := by
    cases W
    · exact C.genX
    · exact C.genZ
  have hloc : IsLocalDecoder (C.H W) (C.H' W) (C.E W) (C.D W) (C.η W) := by
    cases W
    · exact C.locX
    · exact C.locZ
  obtain ⟨hη, hl⟩ := hloc
  have h1 := hl p v hp
  apply l64 C W _ _ (hgen.1 _) (hgen.1 _)
  have hham : hamming (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) (C.E W *ᵥ v)
      = hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) := by
    unfold hamming; congr 1
    rw [add_comm p]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; rw [CharTwo.sub_eq_add, add_comm]
  rw [hham, ← ENat.toENNReal_lt, ENat.toENNReal_coe]
  unfold BelowEtaD at hp
  calc ((hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) : ENNReal)
      = ENNReal.ofReal (hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal ((hw p : ℝ) / C.η W) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (hw p) / ENNReal.ofReal (C.η W) := ENNReal.ofReal_div_of_pos hη
    _ < _ := by
        rw [ENNReal.div_lt_iff (Or.inl (by simpa using hη)) (Or.inl ENNReal.ofReal_ne_top)]
        rwa [mul_comm]


lemma sgn_norm (b : ZMod 2) : ‖sgn b‖ = 1 := by
  unfold sgn; split_ifs <;> simp

lemma hw_add_le {n : ℕ} (a b : F2Vec n) : hw (a + b) ≤ hw a + hw b := by
  classical
  unfold hw
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hcon
  push Not at hcon
  exact hi (by rw [hcon.1, hcon.2, add_zero])

lemma block_card (M m k : ℕ) (hm : 0 < m) :
    (Finset.univ.filter fun j : Fin M => j.val / m = k).card ≤ m := by
  have : (Finset.univ.filter fun j : Fin M => j.val / m = k).card ≤ (Finset.range m).card := by
    apply Finset.card_le_card_of_injOn (fun j => j.val % m)
    · intro j _; exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hm))
    · intro a ha b hb hab
      have ha' : a.val / m = k := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb' : b.val / m = k := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      have hab' : a.val % m = b.val % m := hab
      apply Fin.ext
      calc a.val = m * (a.val / m) + a.val % m := (Nat.div_add_mod _ _).symm
        _ = m * (b.val / m) + b.val % m := by rw [ha', hb', hab']
        _ = b.val := Nat.div_add_mod _ _
  simpa using this

lemma key (C : CodeSetup) (W : PauliBasis) (m i : ℕ) (hm : 0 < m) (hi : 1 ≤ i)
    (x w x' w' : F2Vec C.M)
    (hag : ∀ j : Fin C.M, j.val / m ≠ i - 1 → x' j = x j ∧ w' j = w j)
    (hnear : BelowEtaD C.ηq (C.dW W)
      ((distCode (C.H W) (partialMix m (i - 1) x w) : ℝ) + m)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m i x' w')) =
      C.K W *ᵥ (C.E W *ᵥ C.D W (partialMix m (i - 1) x w)) := by
  have hdiff : hw (partialMix m i x' w' - partialMix m (i - 1) x w) ≤ m := by
    refine le_trans (Finset.card_le_card ?_) (block_card C.M m (i - 1) hm)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hne
    apply hj
    obtain ⟨h1, h2⟩ := hag j hne
    simp only [Pi.sub_apply, partialMix, mixSel]
    by_cases hge : i ≤ j.val / m
    · have : i - 1 ≤ j.val / m := by omega
      simp [hge, this, h2]
    · have : ¬ (i - 1 ≤ j.val / m) := by omega
      simp [hge, this, h1]
  generalize partialMix m (i - 1) x w = r at hnear hdiff ⊢
  generalize partialMix m i x' w' = r' at hdiff ⊢
  have hgen : IsGenerator (C.H W) (C.E W) := by
    cases W
    · exact C.genX
    · exact C.genZ
  have hne : ((fun y => hamming r y) '' kerCode (C.H W)).Nonempty :=
    ⟨_, 0, by simp [kerCode], rfl⟩
  obtain ⟨z, hz, hzd⟩ := Nat.sInf_mem hne
  obtain ⟨v, rfl⟩ := hgen.2.2 z hz
  have hd : hw (r - C.E W *ᵥ v) = distCode (C.H W) r := hzd
  have hηle : C.ηq ≤ C.η W := by
    cases W
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hb : ∀ t : ℝ, t ≤ (distCode (C.H W) r : ℝ) + m → BelowEtaD (C.η W) (C.dW W) t := by
    intro t ht
    unfold BelowEtaD at hnear ⊢
    calc ENNReal.ofReal t ≤ ENNReal.ofReal ((distCode (C.H W) r : ℝ) + m) :=
          ENNReal.ofReal_le_ofReal ht
      _ < ENNReal.ofReal C.ηq * (C.dW W : ENNReal) := hnear
      _ ≤ ENNReal.ofReal (C.η W) * (C.dW W : ENNReal) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hηle) _
  have h3 : hw (r' - C.E W *ᵥ v) ≤ distCode (C.H W) r + m := by
    have := hw_add_le (r' - r) (r - C.E W *ᵥ v)
    rw [sub_add_sub_cancel] at this
    omega
  have e1 := l65 C W (r - C.E W *ᵥ v) (hb _ (by rw [hd]; simp)) v
  have e2 := l65 C W (r' - C.E W *ᵥ v) (hb _ (by exact_mod_cast h3)) v
  rw [sub_add_cancel] at e1 e2
  rw [e1, e2]

lemma nsq_eq {ι : Type*} [Fintype ι] (a : ι → ℂ) : ((nsq a : ℝ) : ℂ) = star a ⬝ᵥ a := by
  unfold nsq dotProduct
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

lemma nsq_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a : ι → ℂ) : nsq (U *ᵥ a) = nsq a := by
  have : ((nsq (U *ᵥ a) : ℝ) : ℂ) = ((nsq a : ℝ) : ℂ) := by
    rw [nsq_eq, nsq_eq, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
    rw [h1, Matrix.vecMul_one]
  exact_mod_cast this

lemma nsq_phase {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ZMod 2) (a : ι → ℂ) :
    nsq (phaseOp g *ᵥ a) = nsq a := by
  unfold nsq phaseOp
  apply Finset.sum_congr rfl; intro i _
  rw [Matrix.mulVec_diagonal, norm_mul, sgn_norm, one_mul]

lemma nsq_sub_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have := norm_sub_le (a i) (b i)
  simp only [Pi.sub_apply]
  nlinarith [norm_nonneg (a i), norm_nonneg (b i), norm_nonneg (a i - b i),
    sq_nonneg (‖a i‖ - ‖b i‖)]

theorem l89 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ (i : ℕ), 1 ≤ i → i ≤ r →
      ∀ (f : F2Vec C.B → ZMod 2) (U : Matrix (P × F2Vec C.M × F2Vec C.M)
        (P × F2Vec C.M × F2Vec C.M) ℂ), IsRoundUnitary m i U →
      ∀ α : P × F2Vec C.M × F2Vec C.M → ℂ, nsq α = 1 →
      nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ α) - extractQ C W P m i f *ᵥ (U *ᵥ α)) ≤
        K₀ * (farWeight C W m (partialMix m (i - 1)) α +
          farWeight C W m (partialMix m (i - 1)) (U *ᵥ α)) := by
  classical
  refine ⟨4, by norm_num, ?_⟩
  intro C W P _ _ m r hm hM i hi1 hir f U hU α hα
  obtain ⟨hUu, V, hV⟩ := hU
  have hfw : ∀ β : P × F2Vec C.M × F2Vec C.M → ℂ,
      0 ≤ farWeight C W m (partialMix m (i - 1)) β := by
    intro β; unfold farWeight
    apply Finset.sum_nonneg; intro y _
    split_ifs <;> positivity
  let αF : P × F2Vec C.M × F2Vec C.M → ℂ := fun y =>
    if BelowEtaD C.ηq (C.dW W)
      ((distCode (C.H W) (partialMix m (i - 1) y.2.1 y.2.2) : ℝ) + m) then 0 else α y
  have hαF : nsq αF = farWeight C W m (partialMix m (i - 1)) α := by
    unfold nsq farWeight
    apply Finset.sum_congr rfl; intro y _
    by_cases hn : BelowEtaD C.ηq (C.dW W)
      ((distCode (C.H W) (partialMix m (i - 1) y.2.1 y.2.2) : ℝ) + m)
    · simp [αF, hn]
    · simp [αF, hn]
  have heq : U *ᵥ (extractQ C W P m (i - 1) f *ᵥ α) - extractQ C W P m i f *ᵥ (U *ᵥ α)
       = U *ᵥ (extractQ C W P m (i - 1) f *ᵥ αF) - extractQ C W P m i f *ᵥ (U *ᵥ αF) := by
    funext y'
    have hQ : ∀ (g : P × F2Vec C.M × F2Vec C.M → ZMod 2) (β : P × F2Vec C.M × F2Vec C.M → ℂ),
        phaseOp g *ᵥ β = fun y => sgn (g y) * β y := by
      intro g β; funext y; unfold phaseOp; rw [Matrix.mulVec_diagonal]
    simp only [Pi.sub_apply, extractQ, hQ]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases hn : BelowEtaD C.ηq (C.dW W)
      ((distCode (C.H W) (partialMix m (i - 1) y.2.1 y.2.2) : ℝ) + m)
    · have hαFy : αF y = 0 := if_pos hn
      by_cases hU0 : U y' y = 0
      · rw [hαFy, hU0]; ring
      · have hag : ∀ j : Fin C.M, j.val / m ≠ i - 1 →
            y'.2.1 j = y.2.1 j ∧ y'.2.2 j = y.2.2 j := by
          by_contra hcon
          apply hU0
          have := hV y'.1 y'.2.1 y'.2.2 y.1 y.2.1 y.2.2
          rw [if_neg hcon] at this
          exact this
        have hk := key C W m i hm hi1 y.2.1 y.2.2 y'.2.1 y'.2.2 hag hn
        rw [hαFy, hk]; ring
    · have hαFy : αF y = α y := if_neg hn
      rw [hαFy]
  rw [heq]
  calc nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ αF) - extractQ C W P m i f *ᵥ (U *ᵥ αF))
      ≤ 2 * nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ αF))
          + 2 * nsq (extractQ C W P m i f *ᵥ (U *ᵥ αF)) := nsq_sub_le _ _
    _ = 4 * nsq αF := by
        rw [nsq_unitary _ hUu]
        unfold extractQ
        rw [nsq_phase, nsq_phase, nsq_unitary _ hUu]; ring
    _ ≤ 4 * (farWeight C W m (partialMix m (i - 1)) α +
          farWeight C W m (partialMix m (i - 1)) (U *ᵥ α)) := by
        rw [hαF]; nlinarith [hfw (U *ᵥ α), hfw α]

end Sol

open Matrix QIPCPQMA in
theorem solution :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m → ∀ (i : ℕ), 1 ≤ i → i ≤ r →
      ∀ (f : F2Vec C.B → ZMod 2) (U : Matrix (P × F2Vec C.M × F2Vec C.M)
        (P × F2Vec C.M × F2Vec C.M) ℂ), IsRoundUnitary m i U →
      ∀ α : P × F2Vec C.M × F2Vec C.M → ℂ, nsq α = 1 →
      nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ α) - extractQ C W P m i f *ᵥ (U *ᵥ α)) ≤
        K₀ * (farWeight C W m (partialMix m (i - 1)) α +
          farWeight C W m (partialMix m (i - 1)) (U *ᵥ α)) := Sol.l89
