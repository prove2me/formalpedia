-- Prove2me | solution 1 for QIPCPQMA.lemma_8_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:00:29.408999+00:00
-- url     : https://prove2.me/submissions/ab6044db-ec1d-4d83-a4bd-0ec3552e7a05

import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace Sol
open Matrix QIPCPQMA

lemma queries_le {m n N R : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (hR : ∀ i, hw (H i) ≤ R)
    (s : Fin N → Fin m) : (rowTesterQueries H s).card ≤ N * R := by
  classical
  have hsub : rowTesterQueries H s ⊆
      (Finset.univ : Finset (Fin N)).biUnion (fun j => Finset.univ.filter fun i => H (s j) i ≠ 0) := by
    intro i hi
    unfold rowTesterQueries at hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ j : Fin N, (Finset.univ.filter fun i => H (s j) i ≠ 0).card
      ≤ ∑ _j : Fin N, R := Finset.sum_le_sum (fun j _ => by
        have := hR (s j); unfold hw at this; convert this)
    _ = N * R := by simp

lemma rej_eq {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (N : ℕ) (x : F2Vec n) :
    rowTesterRejProb H N x = ((m : ℝ) ^ N - ((m : ℝ) - hw (H *ᵥ x)) ^ N) / (m : ℝ) ^ N := by
  classical
  unfold rowTesterRejProb
  congr 1
  set Z : Finset (Fin m) := Finset.univ.filter fun i => (H *ᵥ x) i = 0 with hZ
  have hcompl : (Finset.univ.filter fun s : Fin N → Fin m => ∃ j, (H *ᵥ x) (s j) ≠ 0)
      = (Fintype.piFinset fun _ : Fin N => Z)ᶜ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Fintype.mem_piFinset, hZ, not_forall]
  have hZc : (Z.card : ℝ) = (m : ℝ) - hw (H *ᵥ x) := by
    have h1 : Z.card + hw (H *ᵥ x) = m := by
      unfold hw
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => (H *ᵥ x) i = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      rw [hZ]; convert this
    have : (Z.card : ℝ) + hw (H *ᵥ x) = m := by exact_mod_cast h1
    linarith
  have hle : (Fintype.piFinset fun _ : Fin N => Z).card ≤ Fintype.card (Fin N → Fin m) :=
    Finset.card_le_univ _
  rw [hcompl, Finset.card_compl, Nat.cast_sub hle, Fintype.card_piFinset_const, Fintype.card_fun]
  simp only [Fintype.card_fin]
  push_cast
  rw [hZc]

lemma hw_le {m : ℕ} (y : F2Vec m) : hw y ≤ m := by
  unfold hw
  exact (Finset.card_le_univ _).trans (by simp)

/-- core bound: with `t = ρ d / n`, `1 - (1 - t)^N ≤ rej`. -/
lemma rej_ge {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ : ℝ) (hρ : 0 < ρ)
    (hltc : IsLTC H ρ) (N : ℕ) (x : F2Vec n) :
    0 ≤ ρ * (distCode H x : ℝ) / n ∧ ρ * (distCode H x : ℝ) / n ≤ 1 ∧
    1 - (1 - ρ * (distCode H x : ℝ) / n) ^ N ≤ rowTesterRejProb H N x := by
  have h0 : 0 ≤ ρ * (distCode H x : ℝ) / n := by positivity
  have hl := hltc x
  have hh : (hw (H *ᵥ x) : ℝ) ≤ m := by exact_mod_cast hw_le _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [Nat.cast_zero, div_zero] at hl
    have ht : ρ * (distCode H x : ℝ) / n = 0 := le_antisymm hl h0
    rw [ht]
    refine ⟨le_refl _, by norm_num, ?_⟩
    simp only [sub_zero, one_pow, sub_self]
    unfold rowTesterRejProb; positivity
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : (hw (H *ᵥ x) : ℝ) / m ≤ 1 := (div_le_one hm').2 hh
    refine ⟨h0, hl.trans h1, ?_⟩
    rw [rej_eq, sub_div, div_self (by positivity), ← div_pow, sub_div, div_self hm'.ne']
    have : (1 - (hw (H *ᵥ x) : ℝ) / m) ^ N ≤ (1 - ρ * (distCode H x : ℝ) / n) ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    linarith

lemma chord (L y : ℝ) (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    y / L * (1 - Real.exp (-L)) ≤ 1 - Real.exp (-y) := by
  have hs0 : 0 ≤ y / L := by positivity
  have hs1 : y / L ≤ 1 := (div_le_one hL).2 hyL
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-L)) (sub_nonneg.2 hs1) hs0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have : y / L * -L = -y := by field_simp
  rw [this] at hc
  nlinarith

theorem main {m n R : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ρ κ : ℝ) (hρ : 0 < ρ)
    (hltc : IsLTC H ρ) (hR : ∀ i, hw (H i) ≤ R) (hκ : ρ < κ) :
    (∀ N : ℕ, (∀ s : Fin N → Fin m, (rowTesterQueries H s).card ≤ N * R) ∧
      ∀ x : F2Vec n, 1 - (1 - ρ * (distCode H x : ℝ) / n) ^ N ≤ rowTesterRejProb H N x) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ s : Fin (amplifiedSamples κ ρ ε) → Fin m,
          (rowTesterQueries H s).card ≤ amplifiedSamples κ ρ ε * R) ∧
      ∀ x : F2Vec n, min (κ * (distCode H x : ℝ) / n) (1 - ε) ≤
        rowTesterRejProb H (amplifiedSamples κ ρ ε) x) := by
  refine ⟨fun N => ⟨queries_le H hR, fun x => (rej_ge H ρ hρ hltc N x).2.2⟩, ?_⟩
  intro ε hε0 hε1
  refine ⟨queries_le H hR, fun x => ?_⟩
  obtain ⟨ht0, ht1, hrej⟩ := rej_ge H ρ hρ hltc (amplifiedSamples κ ρ ε) x
  refine le_trans ?_ hrej
  set t : ℝ := ρ * (distCode H x : ℝ) / n with ht
  set N := amplifiedSamples κ ρ ε with hN
  set L : ℝ := Real.log (1 / ε) with hLdef
  have hL : 0 < L := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε0).2 hε1)
  have hexpL : Real.exp (-L) = ε := by
    rw [hLdef, one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
  have hNge : κ / ρ * L / (1 - ε) ≤ (N : ℝ) := Nat.le_ceil _
  have hpow : (1 - t) ^ N ≤ Real.exp (-(t * N)) := by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    calc (1 - t) ^ N ≤ (Real.exp (-t)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp (-(t * N)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hκt : κ * (distCode H x : ℝ) / n = κ / ρ * t := by
    rw [ht]; field_simp
  rcases le_or_gt L (t * N) with hbig | hsmall
  · apply (min_le_right _ _).trans
    have : Real.exp (-(t * N)) ≤ ε := by
      rw [← hexpL]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  · apply (min_le_left _ _).trans
    rw [hκt]
    have hy0 : 0 ≤ t * N := by positivity
    have hch := chord L (t * N) hL hy0 hsmall.le
    rw [hexpL] at hch
    have h1ε : 0 < 1 - ε := by linarith
    have hκρ : 0 ≤ κ / ρ := by have : 0 < κ := hρ.trans hκ; positivity
    have h2 : κ / ρ * t ≤ t * N / L * (1 - ε) := by
      have h3 : κ / ρ * L ≤ N * (1 - ε) := by
        have := (div_le_iff₀ h1ε).1 hNge; linarith
      have h4 : κ / ρ * t * L ≤ t * N * (1 - ε) := by nlinarith
      have h5 : t * N / L * (1 - ε) = t * N * (1 - ε) / L := by ring
      rw [h5, le_div_iff₀ hL]; linarith
    linarith


theorem l88 (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m : ℕ)
    (sel : ℕ → Bool) (α : P × F2Vec C.M × F2Vec C.M → ℂ) :
    ∑ pxw, ‖α pxw‖ ^ 2 *
        min (C.κ * (distCode (C.H W) (mixSel m sel pxw.2.1 pxw.2.2) : ℝ) / C.M) (1 - C.ε) ≤
      validityRej (C.H W) (C.N W) m sel α := by
  unfold validityRej
  apply Finset.sum_le_sum; intro pxw _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hltc : IsLTC (C.H W) C.ρ := by
    cases W
    · exact C.ltcX
    · exact C.ltcZ
  have hκ : C.ρ < C.κW W := by
    cases W
    · exact C.ρ_lt_κX
    · exact C.ρ_lt_κZ
  have hκle : C.κ ≤ C.κW W := by
    cases W
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h2 := ((main (C.H W) C.ρ (C.κW W) C.ρ_pos hltc (fun i => hw_le _) hκ).2 C.ε C.ε_pos
    C.ε_lt_one).2 (mixSel m sel pxw.2.1 pxw.2.2)
  refine le_trans (min_le_min ?_ le_rfl) h2
  gcongr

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

lemma l89s (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
    (m i : ℕ) (hm : 0 < m) (hi1 : 1 ≤ i) (f : F2Vec C.B → ZMod 2)
    (U : Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ)
    (hU : IsRoundUnitary m i U) (α : P × F2Vec C.M × F2Vec C.M → ℂ) :
    nsq (U *ᵥ (extractQ C W P m (i - 1) f *ᵥ α) - extractQ C W P m i f *ᵥ (U *ᵥ α)) ≤
        4 * farWeight C W m (partialMix m (i - 1)) α := by
  classical
  obtain ⟨hUu, V, hV⟩ := hU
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
    _ = 4 * farWeight C W m (partialMix m (i - 1)) α := by rw [hαF]

lemma nsq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℂ) (k : ℝ) (hk : 0 ≤ k) :
    k * nsq (a + b) ≤ (k + 1) * nsq a + k * (k + 1) * nsq b := by
  unfold nsq
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have h := norm_add_le (a i) (b i)
  simp only [Pi.add_apply]
  have h1 : ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 := by
    nlinarith [norm_nonneg (a i + b i), norm_nonneg (a i), norm_nonneg (b i)]
  nlinarith [sq_nonneg (‖a i‖ - k * ‖b i‖), mul_le_mul_of_nonneg_left h1 hk,
    norm_nonneg (a i), norm_nonneg (b i)]

lemma tele (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
    (m r : ℕ) (hm : 0 < m) (f : F2Vec C.B → ZMod 2)
    (U : ℕ → Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ)
    (hU : ∀ k, 1 ≤ k → k ≤ r → IsRoundUnitary m k (U k))
    (φ : P × F2Vec C.M × F2Vec C.M → ℂ) :
    ∀ k, k ≤ r → nsq (applyRounds U (extractQ C W P m 0 f *ᵥ φ) k -
          extractQ C W P m k f *ᵥ applyRounds U φ k) ≤
        (k : ℝ) * ∑ j ∈ Finset.range k,
          4 * farWeight C W m (partialMix m j) (applyRounds U φ j)
  | 0, _ => by simp [applyRounds, nsq]
  | k + 1, hk => by
    have ih := tele C W P m r hm f U hU φ k (by omega)
    have hUk := hU (k + 1) (by omega) hk
    have hb := l89s C W P m (k + 1) hm (by omega) f (U (k + 1)) hUk (applyRounds U φ k)
    simp only [Nat.add_sub_cancel] at hb
    have hdec : applyRounds U (extractQ C W P m 0 f *ᵥ φ) (k + 1) -
          extractQ C W P m (k + 1) f *ᵥ applyRounds U φ (k + 1) =
        U (k + 1) *ᵥ (applyRounds U (extractQ C W P m 0 f *ᵥ φ) k -
            extractQ C W P m k f *ᵥ applyRounds U φ k) +
          (U (k + 1) *ᵥ (extractQ C W P m k f *ᵥ applyRounds U φ k) -
            extractQ C W P m (k + 1) f *ᵥ (U (k + 1) *ᵥ applyRounds U φ k)) := by
      simp only [applyRounds]; rw [Matrix.mulVec_sub]; abel
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      rw [hdec]
      simp only [applyRounds, sub_self, Matrix.mulVec_zero, zero_add, Finset.range_one,
        Finset.sum_singleton, Nat.cast_one, one_mul]
      simpa [applyRounds] using hb
    · rw [hdec, Finset.sum_range_succ]
      have h1 := nsq_add_le (U (k + 1) *ᵥ (applyRounds U (extractQ C W P m 0 f *ᵥ φ) k -
              extractQ C W P m k f *ᵥ applyRounds U φ k))
            (U (k + 1) *ᵥ (extractQ C W P m k f *ᵥ applyRounds U φ k) -
              extractQ C W P m (k + 1) f *ᵥ (U (k + 1) *ᵥ applyRounds U φ k)) k (by positivity)
      rw [nsq_unitary _ hUk.1] at h1
      generalize nsq (U (k + 1) *ᵥ (applyRounds U (extractQ C W P m 0 f *ᵥ φ) k -
              extractQ C W P m k f *ᵥ applyRounds U φ k) +
            (U (k + 1) *ᵥ (extractQ C W P m k f *ᵥ applyRounds U φ k) -
              extractQ C W P m (k + 1) f *ᵥ (U (k + 1) *ᵥ applyRounds U φ k))) = X at h1 ⊢
      generalize nsq (applyRounds U (extractQ C W P m 0 f *ᵥ φ) k -
              extractQ C W P m k f *ᵥ applyRounds U φ k) = a at h1 ih
      generalize nsq (U (k + 1) *ᵥ (extractQ C W P m k f *ᵥ applyRounds U φ k) -
              extractQ C W P m (k + 1) f *ᵥ (U (k + 1) *ᵥ applyRounds U φ k)) = b at h1 hb
      generalize ∑ j ∈ Finset.range k,
            4 * farWeight C W m (partialMix m j) (applyRounds U φ j) = T at ih ⊢
      generalize farWeight C W m (partialMix m k) (applyRounds U φ k) = F at hb ⊢
      push_cast
      have hkpos : (0:ℝ) < k := by exact_mod_cast hpos
      have e1 : 0 ≤ ((k:ℝ) + 1) * (k * T - a) := by nlinarith
      have e2 : 0 ≤ (k:ℝ) * (k + 1) * (4 * F - b) := by
        apply mul_nonneg (by positivity); linarith
      have : (k:ℝ) * X ≤ k * (((k:ℝ) + 1) * (T + 4 * F)) := by nlinarith
      exact le_of_mul_le_mul_left this hkpos

lemma kappa_pos (C : CodeSetup) : 0 < C.κ :=
  lt_min (C.ρ_pos.trans C.ρ_lt_κX) (C.ρ_pos.trans C.ρ_lt_κZ)

lemma etaq_pos (C : CodeSetup) : 0 < C.ηq := lt_min C.locX.1 C.locZ.1

lemma vrej_nonneg {P : Type*} [Fintype P] {c M : ℕ} (HW : Matrix (Fin c) (Fin M) (ZMod 2))
    (N m : ℕ) (sel : ℕ → Bool) (α : P × F2Vec M × F2Vec M → ℂ) :
    0 ≤ validityRej HW N m sel α := by
  unfold validityRej
  apply Finset.sum_nonneg; intro y _
  apply mul_nonneg (by positivity)
  unfold rowTesterRejProb; positivity

lemma far_le (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] (m j d : ℕ)
    (hd : C.dW W = d) (α : P × F2Vec C.M × F2Vec C.M → ℂ) :
    farWeight C W m (partialMix m j) α * min (C.κ * (C.ηq * d - m) / C.M) (1 - C.ε) ≤
      validityRej (C.H W) (C.N W) m (fun b => decide (j ≤ b)) α := by
  classical
  refine le_trans ?_ (l88 C W m _ α)
  unfold farWeight
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro y _
  have hmix : mixSel m (fun b => decide (j ≤ b)) y.2.1 y.2.2 = partialMix m j y.2.1 y.2.2 := rfl
  rw [hmix]
  have hκ := kappa_pos C
  by_cases hn : BelowEtaD C.ηq (C.dW W)
      ((distCode (C.H W) (partialMix m j y.2.1 y.2.2) : ℝ) + m)
  · rw [if_pos hn, zero_mul]
    apply mul_nonneg (by positivity)
    apply le_min
    · positivity
    · linarith [C.ε_lt_one]
  · rw [if_neg hn]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply min_le_min _ le_rfl
    have hdist : C.ηq * d - m ≤ (distCode (C.H W) (partialMix m j y.2.1 y.2.2) : ℝ) := by
      unfold BelowEtaD at hn
      rw [hd, not_lt] at hn
      have h1 : ENNReal.ofReal C.ηq * (((d : ℕ) : ℕ∞) : ENNReal) = ENNReal.ofReal (C.ηq * d) := by
        rw [ENNReal.ofReal_mul (etaq_pos C).le, ENNReal.ofReal_natCast]; simp
      rw [h1, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hn
      linarith
    gcongr

theorem l810 :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m →
      ∀ (f : F2Vec C.B → ZMod 2)
        (U : ℕ → Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ),
      (∀ k, 1 ≤ k → k ≤ r → IsRoundUnitary m k (U k)) →
      ∀ φ : P × F2Vec C.M × F2Vec C.M → ℂ, nsq φ = 1 →
      ∀ εs : ℕ → ℝ,
      (∀ j ≤ r, validityRej (C.H W) (C.N W) m (fun b => decide (j ≤ b)) (applyRounds U φ j)
        ≤ εs j) →
      ∀ d : ℕ, C.dW W = d → (m : ℝ) < C.ηq * d →
      nsq (applyRounds U (extractQ C W P m 0 f *ᵥ φ) r -
          extractQ C W P m r f *ᵥ applyRounds U φ r) ≤
        K₀ * ((r : ℝ) ^ 2 * ((∑ j ∈ Finset.range (r + 1), εs j) / (r + 1)) * C.M /
          (min C.κ ((1 - C.ε) * C.M / (C.ηq * d - m)) * (C.ηq * d - m))) := by
  refine ⟨8, by norm_num, ?_⟩
  intro C W P _ _ m r hm hM f U hU φ hφ εs hε d hd hmd
  have ht := tele C W P m r hm f U hU φ r le_rfl
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · subst h0
    refine ht.trans ?_
    simp
  have hMpos : (0:ℝ) < C.M := by
    have : 0 < C.M := by rw [hM]; exact Nat.mul_pos hr hm
    exact_mod_cast this
  have hκ := kappa_pos C
  have hg : 0 < C.ηq * d - m := sub_pos.2 hmd
  have h1ε : 0 < 1 - C.ε := by linarith [C.ε_lt_one]
  obtain ⟨c, hc⟩ : ∃ c, c = min (C.κ * (C.ηq * d - m) / C.M) (1 - C.ε) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; exact lt_min (by positivity) h1ε
  have hfar : ∀ j ≤ r, farWeight C W m (partialMix m j) (applyRounds U φ j) ≤ εs j / c := by
    intro j hj
    rw [le_div_iff₀ hcpos, hc]
    exact (far_le C W m j d hd _).trans (hε j hj)
  have hεnn : ∀ j ≤ r, 0 ≤ εs j := fun j hj => (vrej_nonneg _ _ _ _ _).trans (hε j hj)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range (r + 1), εs j := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]; exact Finset.sum_nonneg (fun j hj => hεnn j (by have := Finset.mem_range.1 hj; omega))
  have hsum : ∑ j ∈ Finset.range r,
      4 * farWeight C W m (partialMix m j) (applyRounds U φ j) ≤ 4 * S / c := by
    calc ∑ j ∈ Finset.range r, 4 * farWeight C W m (partialMix m j) (applyRounds U φ j)
        ≤ ∑ j ∈ Finset.range r, 4 * (εs j / c) := Finset.sum_le_sum (fun j hj => by
          have := hfar j (le_of_lt (Finset.mem_range.1 hj)); linarith)
      _ ≤ ∑ j ∈ Finset.range (r + 1), 4 * (εs j / c) := by
          rw [Finset.sum_range_succ]
          have : 0 ≤ 4 * (εs r / c) := by
            have := hεnn r le_rfl; positivity
          linarith
      _ = 4 * S / c := by rw [hS, ← Finset.mul_sum, ← Finset.sum_div]; ring
  have hden : min C.κ ((1 - C.ε) * C.M / (C.ηq * d - m)) * (C.ηq * d - m) = c * C.M := by
    rw [hc, min_mul_of_nonneg _ _ hg.le, min_mul_of_nonneg _ _ hMpos.le]
    congr 1 <;> field_simp
  rw [← hS, hden]
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have e : 8 * ((r:ℝ) ^ 2 * (S / (r + 1)) * C.M / (c * C.M))
      = r * (4 * S / c) + (4 * r * S / c) * ((r - 1) / (r + 1)) := by
    field_simp; ring
  rw [e]
  have h2 : 0 ≤ (4 * (r:ℝ) * S / c) * ((r - 1) / (r + 1)) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg (by linarith) (by positivity)
  have h3 : (r:ℝ) * ∑ j ∈ Finset.range r,
      4 * farWeight C W m (partialMix m j) (applyRounds U φ j) ≤ r * (4 * S / c) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

end Sol

open Matrix QIPCPQMA in
theorem solution :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (C : CodeSetup) (W : PauliBasis) (P : Type) [Fintype P] [DecidableEq P]
      (m r : ℕ), 0 < m → C.M = r * m →
      ∀ (f : F2Vec C.B → ZMod 2)
        (U : ℕ → Matrix (P × F2Vec C.M × F2Vec C.M) (P × F2Vec C.M × F2Vec C.M) ℂ),
      (∀ k, 1 ≤ k → k ≤ r → IsRoundUnitary m k (U k)) →
      ∀ φ : P × F2Vec C.M × F2Vec C.M → ℂ, nsq φ = 1 →
      ∀ εs : ℕ → ℝ,
      (∀ j ≤ r, validityRej (C.H W) (C.N W) m (fun b => decide (j ≤ b)) (applyRounds U φ j)
        ≤ εs j) →
      ∀ d : ℕ, C.dW W = d → (m : ℝ) < C.ηq * d →
      nsq (applyRounds U (extractQ C W P m 0 f *ᵥ φ) r -
          extractQ C W P m r f *ᵥ applyRounds U φ r) ≤
        K₀ * ((r : ℝ) ^ 2 * ((∑ j ∈ Finset.range (r + 1), εs j) / (r + 1)) * C.M /
          (min C.κ ((1 - C.ε) * C.M / (C.ηq * d - m)) * (C.ηq * d - m))) := Sol.l810
