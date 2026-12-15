-- Prove2me | solution 1 for ReplicableDecisions.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:10:50.754006+00:00
-- url     : https://prove2.me/submissions/300eab69-3f35-4b0b-ab0c-6f7d2852366a

import Mathlib
import Definitions.hex_94.hex_e2.Def_ReplicableDecisions_forcedDist
import Definitions.hex_6b.hex_29.Def_ReplicableDecisions_profileValues

open ReplicableDecisions

open Classical in
theorem t32_ub {ι : Type*} [Fintype ι] [DecidableEq ι] (Adm : (ι → Bool) → Prop)
    (B : (ι → Bool) → Set ι) (m c : ℕ) (hm : 1 ≤ m) (F : ℕ → ι → Bool)
    (hF : ∀ q < m, Adm (F q))
    (hc : ∀ i, ((Finset.range m).filter (fun q => i ∈ B (F q))).card ≤ c) :
    ∃ μ ∈ stdSimplex ℝ (ι → Bool), (∀ f, μ f ≠ 0 → Adm f) ∧ worstCase μ B ≤ (c : ℝ) / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun f => ∑ q ∈ Finset.range m, if F q = f then (1 : ℝ) / m else 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f
    exact Finset.sum_nonneg fun q _ => by split_ifs <;> positivity
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro f hf
    obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    have : F q = f := by by_contra h; simp [h] at hq0
    rw [← this]
    exact hF q (Finset.mem_range.mp hq)
  · unfold worstCase
    refine Real.iSup_le (fun i => ?_) (by positivity)
    unfold finProb
    have h1 : ∀ f : ι → Bool, Set.indicator {f | i ∈ B f}
        (fun f => ∑ q ∈ Finset.range m, if F q = f then (1 : ℝ) / m else 0) f =
        ∑ q ∈ Finset.range m, if F q = f then (if i ∈ B (F q) then (1 : ℝ) / m else 0) else 0 := by
      intro f
      by_cases hi : i ∈ B f
      · rw [Set.indicator_of_mem (by exact hi)]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : F q = f
        · simp [hq, hi]
        · simp [hq]
      · rw [Set.indicator_of_notMem (by exact hi)]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : F q = f
        · simp [hq, hi]
        · simp [hq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := hc i
    have h2 : (((Finset.range m).filter (fun q => i ∈ B (F q))).card : ℝ) ≤ c := by exact_mod_cast this
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h2 hm0.le

theorem t32_wc_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : (ι → Bool) → ℝ)
    (hμ : μ ∈ stdSimplex ℝ (ι → Bool)) (B : (ι → Bool) → Set ι) : 0 ≤ worstCase μ B := by
  unfold worstCase
  refine Real.iSup_nonneg fun i => ?_
  unfold finProb
  exact Finset.sum_nonneg fun f _ => Set.indicator_nonneg (fun f _ => hμ.1 f) f

theorem t32_lb {ι : Type*} [Fintype ι] [DecidableEq ι] (Adm : (ι → Bool) → Prop)
    (B : (ι → Bool) → Set ι) (m : ℕ) (w : ℕ → ι)
    (hw : ∀ f, Adm f → ∃ q < m, w q ∈ B f)
    (μ : (ι → Bool) → ℝ) (hμ : μ ∈ stdSimplex ℝ (ι → Bool)) (hsupp : ∀ f, μ f ≠ 0 → Adm f) :
    1 ≤ (m : ℝ) * worstCase μ B := by
  have h1 : ∀ f, μ f ≤ ∑ q ∈ Finset.range m, Set.indicator {f | w q ∈ B f} μ f := by
    intro f
    have hnn : ∀ q ∈ Finset.range m, 0 ≤ Set.indicator {f | w q ∈ B f} μ f :=
      fun q _ => Set.indicator_nonneg (fun f _ => hμ.1 f) f
    by_cases h0 : μ f = 0
    · rw [h0]; exact Finset.sum_nonneg hnn
    · obtain ⟨q, hq, hqB⟩ := hw f (hsupp f h0)
      calc μ f = Set.indicator {f | w q ∈ B f} μ f := by
            rw [Set.indicator_of_mem (by exact hqB)]
        _ ≤ _ := Finset.single_le_sum hnn (Finset.mem_range.mpr hq)
  have h2 : ∀ q, finProb μ {f | w q ∈ B f} ≤ worstCase μ B := by
    intro q
    exact le_ciSup (f := fun i => finProb μ {f | i ∈ B f}) (Set.finite_range _).bddAbove (w q)
  calc (1 : ℝ) = ∑ f, μ f := hμ.2.symm
    _ ≤ ∑ f, ∑ q ∈ Finset.range m, Set.indicator {f | w q ∈ B f} μ f :=
        Finset.sum_le_sum fun f _ => h1 f
    _ = ∑ q ∈ Finset.range m, finProb μ {f | w q ∈ B f} := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ q ∈ Finset.range m, worstCase μ B := Finset.sum_le_sum fun q _ => h2 q
    _ = (m : ℝ) * worstCase μ B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- combined: exact value `1/m`. -/
theorem t32_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (Adm : (ι → Bool) → Prop)
    (B : (ι → Bool) → Set ι) (m : ℕ) (hm : 1 ≤ m) (F : ℕ → ι → Bool)
    (hF : ∀ q < m, Adm (F q)) (tag : ι → ℕ) (htag : ∀ q < m, ∀ i ∈ B (F q), tag i = q)
    (w : ℕ → ι) (hw : ∀ f, Adm f → ∃ q < m, w q ∈ B f) :
    IsLeast (profileValues Adm B) (1 / (m : ℝ)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨μ, hμ, hsupp, hle⟩ := t32_ub Adm B m 1 hm F hF (by
    intro i
    have : (Finset.range m).filter (fun q => i ∈ B (F q)) ⊆ {tag i} := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      rw [Finset.mem_singleton]
      exact (htag q hq.1 i hq.2).symm
    exact (Finset.card_le_card this).trans (by simp))
  have hlb : ∀ μ ∈ stdSimplex ℝ (ι → Bool), (∀ f, μ f ≠ 0 → Adm f) → 1 / (m : ℝ) ≤ worstCase μ B := by
    intro μ hμ hsupp
    have := t32_lb Adm B m w hw μ hμ hsupp
    rw [div_le_iff₀ hm0]; linarith
  refine ⟨⟨μ, hμ, hsupp, ?_⟩, ?_⟩
  · push_cast at hle
    exact le_antisymm (hlb μ hμ hsupp) hle
  · rintro v ⟨μ, hμ, hsupp, rfl⟩
    exact hlb μ hμ hsupp

theorem t32_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (Adm : (ι → Bool) → Prop)
    (B : (ι → Bool) → Set ι) (f : ι → Bool) (hf : Adm f) (hB : B f = ∅) :
    IsLeast (profileValues Adm B) 0 := by
  classical
  obtain ⟨μ, hμ, hsupp, hle⟩ := t32_ub Adm B 1 0 le_rfl (fun _ => f) (fun _ _ => hf) (by
    intro i; simp [hB])
  refine ⟨⟨μ, hμ, hsupp, ?_⟩, ?_⟩
  · simp at hle
    exact le_antisymm (t32_wc_nonneg μ hμ B) hle
  · rintro v ⟨μ, hμ, hsupp, rfl⟩
    exact t32_wc_nonneg μ hμ B

theorem t32_ld_zero {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) {a : ι}
    (ha : Γ a = {false}) : layerDist G Γ a = 0 := by
  apply le_antisymm _ (by simp)
  unfold layerDist
  exact iInf₂_le_of_le a ha (by simp)

theorem t32_ld_adj {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) {i j : ι}
    (h : G.Adj i j) : layerDist G Γ j ≤ layerDist G Γ i + 1 := by
  by_contra hcon
  push_neg at hcon
  have hne : layerDist G Γ i ≠ ⊤ := by
    intro h'; rw [h'] at hcon; simp at hcon
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have h1 : layerDist G Γ i < (n : ℕ∞) + 1 := by
    rw [← hn]; exact (ENat.lt_add_one_iff (ENat.coe_ne_top n)).mpr le_rfl
  unfold layerDist at h1
  rw [iInf_lt_iff] at h1
  obtain ⟨a, h1⟩ := h1
  rw [iInf_lt_iff] at h1
  obtain ⟨ha, h1⟩ := h1
  have h2 : G.edist a i ≤ n := (ENat.lt_add_one_iff (ENat.coe_ne_top n)).mp h1
  have h3 : G.edist a j ≤ n + 1 :=
    (G.edist_triangle (v := i)).trans (add_le_add h2 (SimpleGraph.edist_eq_one_iff_adj.mpr h).le)
  have h4 : layerDist G Γ j ≤ n + 1 := iInf₂_le_of_le a ha h3
  rw [← hn] at hcon
  exact absurd h4 (not_le.mpr hcon)

theorem t32_ld_forced {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) {b : ι}
    (hb : Γ b = {true}) : forcedDist G Γ false true ≤ layerDist G Γ b :=
  le_iInf₂ fun a ha => iInf₂_le_of_le a ha (iInf₂_le b hb)

theorem t32_nbhd {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) {i j : ι}
    (h : j ∈ closedNbhd G i) :
    layerDist G Γ j ≤ layerDist G Γ i + 1 ∧ layerDist G Γ i ≤ layerDist G Γ j + 1 := by
  rcases h with rfl | hadj
  · exact ⟨le_self_add, le_self_add⟩
  · exact ⟨t32_ld_adj G Γ hadj, t32_ld_adj G Γ hadj.symm⟩

theorem t32_E1 (x y : ℕ∞) (t : ℕ) (hx : x < t) (hy : (t : ℕ∞) ≤ y) (hxy : y ≤ x + 1) :
    ∃ n : ℕ, x = n ∧ y = t ∧ n + 1 = t := by
  lift x to ℕ using ne_top_of_lt hx
  have hy' : y ≠ ⊤ := ne_top_of_le_ne_top (by exact_mod_cast ENat.coe_ne_top (x + 1)) hxy
  lift y to ℕ using hy'
  norm_cast at hx hy hxy
  refine ⟨x, rfl, ?_, ?_⟩
  · norm_cast; omega
  · omega

theorem t32_boolset (s : Set Bool) (hs : s.Nonempty) (b : Bool) (hb : b ∉ s) : s = {!b} := by
  obtain ⟨c, hc⟩ := hs
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    have h1 : x ≠ b := fun h => hb (h ▸ hx)
    exact (by decide : ∀ b x : Bool, x ≠ b → x = !b) b x h1
  · intro hx
    have h1 : c ≠ b := fun h => hb (h ▸ hc)
    have h2 : c = x := (by decide : ∀ b c x : Bool, c ≠ b → x = (!b) → c = x) b c x h1 hx
    exact h2 ▸ hc

open Classical in
noncomputable def t32_g {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (t : ℕ) (i : ι) : Bool :=
  decide ((t : ℕ∞) ≤ layerDist G Γ i)

theorem t32_bdry {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (t : ℕ) (i : ι)
    (hi : i ∈ boundary G (t32_g G Γ t)) :
    ∃ n : ℕ, layerDist G Γ i = n ∧ (n = t ∨ n + 1 = t) := by
  obtain ⟨j, hj, hne⟩ := hi
  obtain ⟨h1, h2⟩ := t32_nbhd G Γ hj
  unfold t32_g at hne
  by_cases hi : (t : ℕ∞) ≤ layerDist G Γ i <;> by_cases hj' : (t : ℕ∞) ≤ layerDist G Γ j
  · simp [hi, hj'] at hne
  · obtain ⟨n, -, hy, -⟩ := t32_E1 _ _ t (not_le.mp hj') hi h2
    exact ⟨t, hy, Or.inl rfl⟩
  · obtain ⟨n, hx, -, hn⟩ := t32_E1 _ _ t (not_le.mp hi) hj' h1
    exact ⟨n, hx, Or.inr hn⟩
  · simp [hi, hj'] at hne

theorem t32_incorrect {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty)
    (t : ℕ) (i : ι) (hi : t32_g G Γ t i ∉ Γ i) :
    (t = 0 ∧ layerDist G Γ i = 0) ∨ forcedDist G Γ false true < t := by
  have hs := t32_boolset _ (hΓ i) _ hi
  unfold t32_g at hs
  by_cases h : (t : ℕ∞) ≤ layerDist G Γ i
  · left
    simp only [h, decide_true, Bool.not_true] at hs
    have h0 := t32_ld_zero G Γ hs
    rw [h0] at h
    refine ⟨?_, h0⟩
    simpa using h
  · right
    simp only [h, decide_false, Bool.not_false] at hs
    exact lt_of_le_of_lt (t32_ld_forced G Γ hs) (not_le.mp h)

theorem t32_bad {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty)
    (D : ℕ) (hD : forcedDist G Γ false true = D) (t : ℕ) (ht : t ≤ D) (i : ι)
    (hi : i ∈ badSet G Γ (t32_g G Γ t)) :
    ∃ n : ℕ, layerDist G Γ i = n ∧ (n = t ∨ n + 1 = t) := by
  rcases hi with hi | hi
  · exact t32_bdry G Γ t i hi
  · rcases t32_incorrect G Γ hΓ t i hi with ⟨h0, h1⟩ | h
    · exact ⟨0, by simpa using h1, Or.inl h0.symm⟩
    · rw [hD] at h
      norm_cast at h
      omega

theorem t32_NC {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty)
    (D : ℕ) (hD : forcedDist G Γ false true = D) (t : ℕ) (ht2 : 2 ≤ t) (ht : t + 1 ≤ D) :
    NeighborhoodCorrect G Γ (t32_g G Γ t) := by
  intro i j hj
  by_contra hn
  obtain ⟨h1, h2⟩ := t32_nbhd G Γ hj
  have hs := t32_boolset _ (hΓ i) _ hn
  unfold t32_g at hs
  by_cases h : (t : ℕ∞) ≤ layerDist G Γ j
  · simp only [h, decide_true, Bool.not_true] at hs
    rw [t32_ld_zero G Γ hs] at h1
    have : (t : ℕ∞) ≤ 1 := by simpa using h.trans h1
    norm_cast at this
    omega
  · simp only [h, decide_false, Bool.not_false] at hs
    have h3 := t32_ld_forced G Γ hs
    rw [hD] at h3
    have h4 := not_le.mp h
    have h5 := h3.trans h2
    lift layerDist G Γ j to ℕ using ne_top_of_lt h4 with m
    norm_cast at h4 h5
    omega

theorem t32_change (g : ℕ → Bool) (n : ℕ) (h : g 0 ≠ g n) : ∃ j < n, g j ≠ g (j + 1) := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    by_cases hn : g 0 = g n
    · exact ⟨n, Nat.lt_succ_self n, by rw [← hn]; exact h⟩
    · obtain ⟨j, hj, hj'⟩ := ih hn
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩

theorem t32_walk {ι : Type*} (G : SimpleGraph ι) (Γ : ι → Set Bool)
    (D : ℕ) (hD : forcedDist G Γ false true = D) :
    ∃ v : ℕ → ι, Γ (v 0) = {false} ∧ Γ (v D) = {true} ∧ ∀ j < D, G.Adj (v j) (v (j + 1)) := by
  have hex : ∃ a ∈ forcedClass Γ false, ∃ b ∈ forcedClass Γ true, G.edist a b ≤ D := by
    by_contra hcon
    push_neg at hcon
    have : (D : ℕ∞) + 1 ≤ forcedDist G Γ false true :=
      le_iInf₂ fun a ha => le_iInf₂ fun b hb =>
        (ENat.add_one_le_iff (ENat.coe_ne_top D)).mpr (hcon a ha b hb)
    rw [hD] at this
    norm_cast at this
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have hge : forcedDist G Γ false true ≤ G.edist a b := iInf₂_le_of_le a ha (iInf₂_le b hb)
  rw [hD] at hge
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe (le_antisymm hab hge)
  refine ⟨p.getVert, ?_, ?_, ?_⟩
  · rw [p.getVert_zero]; exact ha
  · rw [← hp, p.getVert_length]; exact hb
  · intro j hj
    exact p.adj_getVert_succ (by omega)

theorem t32_ceil (D : ℕ) : ⌈(D : ℝ) / 2⌉₊ = (D + 1) / 2 := by
  rcases Nat.even_or_odd' D with ⟨q, rfl | rfl⟩
  · rw [show (2 * q + 1) / 2 = q by omega]
    push_cast
    rw [show (2 * (q : ℝ)) / 2 = q by ring]
    exact Nat.ceil_natCast q
  · rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega]
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

theorem t32_fin {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) (D : ℕ) (hD : forcedDist G Γ false true = D) :
      IsLeast (phiValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) + 1)) ∧
        IsLeast (psiValues G Γ) (1 / (⌈(D : ℝ) / 2⌉₊ : ℝ)) ∧
        (3 ≤ D → IsLeast (lambdaValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) - 1))) ∧
        (D ≤ 2 → ¬ ∃ f : ι → Bool, NeighborhoodCorrect G Γ f) := by
  classical
  obtain ⟨v, hv0, hvD, hadj⟩ := t32_walk G Γ D hD
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h
      rw [hv0] at hvD
      have : (false : Bool) ∈ ({true} : Set Bool) := by rw [← hvD]; rfl
      simp at this
    · exact h
  rw [t32_ceil]
  obtain ⟨k, hk⟩ : ∃ k, k = (D + 1) / 2 := ⟨_, rfl⟩
  rw [← hk]
  have hbdL : ∀ (f : ι → Bool) j, j < D → f (v j) ≠ f (v (j + 1)) → v j ∈ boundary G f :=
    fun f j hj hne => ⟨v (j + 1), Or.inr (hadj j hj), hne.symm⟩
  have hbdR : ∀ (f : ι → Bool) j, j < D → f (v j) ≠ f (v (j + 1)) → v (j + 1) ∈ boundary G f :=
    fun f j hj hne => ⟨v j, Or.inr (hadj j hj).symm, hne⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Φ
    have := t32_exact (fun _ => True) (badSet G Γ) (k + 1) (by omega)
      (fun q => if q < k then t32_g G Γ (2 * q) else fun _ => false) (fun _ _ => trivial)
      (fun i => if (D : ℕ∞) ≤ layerDist G Γ i then k else ((layerDist G Γ i).toNat + 1) / 2)
      ?_ (fun q => v (min (2 * q) D)) ?_
    · unfold phiValues
      convert this using 2
      push_cast; ring
    · intro q hq i hi
      by_cases hqk : q < k
      · simp only [hqk, if_true] at hi
        obtain ⟨n, hn, hn'⟩ := t32_bad G Γ hΓ D hD (2 * q) (by omega) i hi
        rw [hn]
        have : ¬ ((D : ℕ∞) ≤ (n : ℕ∞)) := by norm_cast; omega
        rw [if_neg this]
        simp only [ENat.toNat_coe]
        omega
      · simp only [hqk, if_false] at hi
        rcases hi with ⟨j, _, hj⟩ | hi
        · exact absurd rfl hj
        · have hs := t32_boolset _ (hΓ i) _ hi
          have h3 := t32_ld_forced G Γ hs
          rw [hD] at h3
          rw [if_pos h3]
          omega
    · intro f _
      by_cases h0 : f (v 0) = false
      · by_cases hDt : f (v D) = true
        · obtain ⟨j, hj, hne⟩ := t32_change (fun n => f (v n)) D (by simp [h0, hDt])
          rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
          · refine ⟨r, by omega, Or.inl ?_⟩
            have : min (2 * r) D = 2 * r := by omega
            simp only [this]
            exact hbdL f _ hj hne
          · refine ⟨r + 1, by omega, Or.inl ?_⟩
            have : min (2 * (r + 1)) D = 2 * r + 1 + 1 := by omega
            simp only [this]
            exact hbdR f _ hj hne
        · refine ⟨k, by omega, Or.inr ?_⟩
          have : min (2 * k) D = D := by omega
          simp only [this, Set.mem_setOf_eq, hvD]
          simpa using hDt
      · refine ⟨0, by omega, Or.inr ?_⟩
        simp only [Nat.mul_zero, Nat.zero_min, Set.mem_setOf_eq, hv0]
        simpa using h0
  · -- Ψ
    have := t32_exact (EverywhereCorrect Γ) (boundary G) k (by omega)
      (fun q => t32_g G Γ (2 * q + 1)) ?_
      (fun i => (layerDist G Γ i).toNat / 2)
      ?_ (fun q => v (2 * q + 1)) ?_
    · exact this
    · intro q hq i
      by_contra hc
      rcases t32_incorrect G Γ hΓ _ i hc with ⟨h0, _⟩ | h
      · omega
      · rw [hD] at h; norm_cast at h; omega
    · intro q hq i hi
      obtain ⟨n, hn, hn'⟩ := t32_bdry G Γ _ i hi
      rw [hn]
      simp only [ENat.toNat_coe]
      omega
    · intro f hf
      have h0 : f (v 0) = false := by have := hf (v 0); rw [hv0] at this; simpa using this
      have hDt : f (v D) = true := by have := hf (v D); rw [hvD] at this; simpa using this
      obtain ⟨j, hj, hne⟩ := t32_change (fun n => f (v n)) D (by simp [h0, hDt])
      rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
      · exact ⟨r, by omega, hbdR f _ hj hne⟩
      · exact ⟨r, by omega, hbdL f _ hj hne⟩
  · -- Λ
    intro hD3
    have := t32_exact (NeighborhoodCorrect G Γ) (boundary G) (k - 1) (by omega)
      (fun q => t32_g G Γ (2 * q + 2)) ?_
      (fun i => ((layerDist G Γ i).toNat - 1) / 2)
      ?_ (fun q => v (2 * q + 2)) ?_
    · unfold lambdaValues
      convert this using 2
      rw [Nat.cast_sub (by omega)]; simp
    · intro q hq
      exact t32_NC G Γ hΓ D hD _ (by omega) (by omega)
    · intro q hq i hi
      obtain ⟨n, hn, hn'⟩ := t32_bdry G Γ _ i hi
      rw [hn]
      simp only [ENat.toNat_coe]
      omega
    · intro f hf
      have h0 : f (v 1) = false := by
        have := hf (v 0) (v 1) (Or.inr (hadj 0 (by omega))); rw [hv0] at this; simpa using this
      have hDt : f (v (D - 2 + 1)) = true := by
        have h' := hadj (D - 2 + 1) (by omega)
        rw [show D - 2 + 1 + 1 = D by omega] at h'
        have := hf (v D) (v (D - 2 + 1)) (Or.inr h'.symm); rw [hvD] at this; simpa using this
      obtain ⟨j, hj, hne⟩ := t32_change (fun n => f (v (n + 1))) (D - 2) (by simp [h0, hDt])
      rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
      · exact ⟨r, by omega, hbdR f _ (by omega) hne⟩
      · exact ⟨r, by omega, hbdL f _ (by omega) hne⟩
  · rintro hD2 ⟨f, hf⟩
    have h0 : f (v 1) = false := by
      have := hf (v 0) (v 1) (Or.inr (hadj 0 (by omega))); rw [hv0] at this; simpa using this
    rcases (by omega : D = 1 ∨ D = 2) with rfl | rfl
    · have := hf (v 1) (v 1) (Or.inl rfl); rw [hvD] at this
      simp [h0] at this
    · have := hf (v 2) (v 1) (Or.inr (hadj 1 (by omega)).symm); rw [hvD] at this
      simp [h0] at this

theorem t32_top {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) (hD : forcedDist G Γ false true = ⊤) :
    IsLeast (phiValues G Γ) 0 ∧ IsLeast (psiValues G Γ) 0 ∧ IsLeast (lambdaValues G Γ) 0 := by
  classical
  let f : ι → Bool := fun i => decide (layerDist G Γ i = ⊤)
  have hNC : NeighborhoodCorrect G Γ f := by
    intro i j hj
    by_contra hn
    obtain ⟨h1, h2⟩ := t32_nbhd G Γ hj
    have hs := t32_boolset _ (hΓ i) _ hn
    by_cases h : layerDist G Γ j = ⊤
    · simp only [f, h, decide_true, Bool.not_true] at hs
      rw [t32_ld_zero G Γ hs, h] at h1
      simp at h1
    · simp only [f, h, decide_false, Bool.not_false] at hs
      have h3 := t32_ld_forced G Γ hs
      rw [hD] at h3
      have h5 := h3.trans h2
      simp at h5
      exact h h5
  have hbd : boundary G f = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, hne⟩
    obtain ⟨h1, h2⟩ := t32_nbhd G Γ hj
    apply hne
    simp only [f, decide_eq_decide]
    constructor
    · intro h; rw [h] at h1; simpa using h1
    · intro h; rw [h] at h2; simpa using h2
  have hEC : EverywhereCorrect Γ f := fun i => hNC i i (Or.inl rfl)
  refine ⟨t32_zero _ _ f trivial ?_, t32_zero _ _ f hEC hbd, t32_zero _ _ f hNC hbd⟩
  unfold badSet
  rw [hbd, Set.empty_union]
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact hEC i

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) :
    (∀ D : ℕ, forcedDist G Γ false true = D →
      IsLeast (phiValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) + 1)) ∧
        IsLeast (psiValues G Γ) (1 / (⌈(D : ℝ) / 2⌉₊ : ℝ)) ∧
        (3 ≤ D → IsLeast (lambdaValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) - 1))) ∧
        (D ≤ 2 → ¬ ∃ f : ι → Bool, NeighborhoodCorrect G Γ f)) ∧
      (forcedDist G Γ false true = ⊤ →
        IsLeast (phiValues G Γ) 0 ∧ IsLeast (psiValues G Γ) 0 ∧ IsLeast (lambdaValues G Γ) 0) :=
  ⟨fun D hD => t32_fin G Γ hΓ D hD, fun hD => t32_top G Γ hΓ hD⟩
