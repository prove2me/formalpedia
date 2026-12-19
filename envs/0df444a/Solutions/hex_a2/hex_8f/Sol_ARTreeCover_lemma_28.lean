-- Prove2me | solution 1 for ARTreeCover.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:59.751769+00:00
-- url     : https://prove2.me/submissions/f46c2780-0f5e-41ab-a6e2-b8c5a7d53f3f

import Mathlib
import Definitions.hex_fa.hex_64.Def_ARTreeCover_WGraph
import Definitions.hex_e0.hex_2c.Def_ARTreeCover_logL
import Definitions.hex_88.hex_f2.Def_ARTreeCover_WMinor
import Definitions.hex_12.hex_d9.Def_ARTreeCover_WForest
import Definitions.hex_12.hex_ef.Def_ARTreeCover_HST
import Definitions.hex_2a.hex_31.Def_ARTreeCover_IsForestCover
import Definitions.hex_3d.hex_87.Def_ARTreeCover_IsHSTCover

open scoped ENNReal
open ARTreeCover

section Routes
variable {V : Type} (G : WGraph V)

private def Route (U : Set V) (a b : V) (r : ℝ≥0∞) : Prop :=
  ∃ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) ∧ G.walkWeight p ≤ r

private theorem route_min [Fintype V] {U : Set V} {a b : V} {r : ℝ≥0∞}
    (h : G.distIn U a b ≤ r) (hr : r ≠ ∞) : Route G U a b r := by
  classical
  let P := Finset.univ.filter fun p : G.graph.Path a b => ∀ x ∈ p.val.support, x ∈ U
  have mem : ∀ p : G.graph.Walk a b, (∀ x ∈ p.support, x ∈ U) → p.toPath ∈ P := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => hp x (p.support_toPath_subset_support hx)⟩
  have hn : P.Nonempty := by
    by_contra he
    have htop : ∞ ≤ G.distIn U a b := le_iInf fun p => le_iInf fun hp => (he ⟨_, mem p hp⟩).elim
    exact hr (top_unique (htop.trans h))
  obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p => G.walkWeight p.val) hn
  refine ⟨p.val, (Finset.mem_filter.mp hp).2, le_trans ?_ h⟩
  refine le_iInf fun q => le_iInf fun hq => (hmin _ (mem q hq)).trans ?_
  exact (q.edges_bypass_sublist_edges.map (fun e => ENNReal.ofReal (G.w e))).sum_le_sum
    (fun _ _ => bot_le)

private theorem graph_self (x : V) : G.dist x x = 0 := by
  exact le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp [WGraph.walkWeight])) (bot_le)

end Routes

section MetricFacts
variable {V : Type} (G : WGraph V)

private theorem graph_symm (x y : V) : G.dist x y = G.dist y x := by
  have aux : ∀ a b, G.dist a b ≤ G.dist b a := by
    intro a b
    refine le_iInf fun p => iInf_le_of_le p.reverse ?_
    simp [WGraph.walkWeight]
  exact le_antisymm (aux x y) (aux y x)

private theorem graph_triangle (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z := by
  unfold WGraph.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => iInf_le_of_le (p.append q) ?_
  simp [WGraph.walkWeight]

private theorem self_minor : WMinor G G := by
  refine ⟨fun x => {x}, ?_, ?_, ?_⟩
  · intro a
    exact ⟨Set.singleton_nonempty a, SimpleGraph.Connected.of_subsingleton⟩
  · intro a b h
    simpa using h
  · intro a b h
    exact ⟨a, rfl, b, rfl, h, rfl⟩

end MetricFacts

section Light
open SimpleGraph
variable {V : Type} (G : WGraph V)

private def light (d : ℝ) : SimpleGraph V where
  Adj x y := G.graph.Adj x y ∧ G.w s(x, y) ≤ d
  symm := ⟨fun _ _ e => ⟨e.1.symm, by rw [Sym2.eq_swap]; exact e.2⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

private theorem graph_min [Fintype V] {x y : V} {d : ℝ≥0∞}
    (h : G.dist x y ≤ d) (hd : d ≠ ∞) : ∃ p : G.graph.Walk x y, G.walkWeight p ≤ d := by
  have hall : G.distIn Set.univ x y ≤ d := by simpa [WGraph.distIn, WGraph.dist] using h
  obtain ⟨p, _, hp⟩ := route_min G hall hd
  exact ⟨p, hp⟩

private theorem graph_sep [Fintype V] (x y : V) (h : G.dist x y = 0) : x = y := by
  obtain ⟨p, hp⟩ := graph_min G h.le ENNReal.zero_ne_top
  cases p with
  | nil => rfl
  | cons e p =>
    have hpos := ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr e))
    simp only [WGraph.walkWeight, Walk.edges_cons, List.map_cons, List.sum_cons] at hp
    exact (hpos.not_ge ((le_add_right le_rfl).trans hp)).elim

private theorem light_path [Fintype V] {d : ℝ} (hd : 0 ≤ d) {x y : V}
    (h : G.dist x y ≤ ENNReal.ofReal d) :
    ∃ p : (light G d).Walk x y, (p.edges.map fun e => ENNReal.ofReal (G.w e)).sum ≤ ENNReal.ofReal d := by
  obtain ⟨p, hp⟩ := graph_min G h ENNReal.ofReal_ne_top
  have hm : ∀ e ∈ p.edges, e ∈ (light G d).edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      exact ⟨p.edges_subset_edgeSet he, (ENNReal.ofReal_le_ofReal_iff hd).mp
        ((List.le_sum_of_mem (List.mem_map_of_mem he)).trans hp)⟩
  exact ⟨p.transfer _ hm, by rw [Walk.edges_transfer]; exact hp⟩

private theorem small_component [Fintype V] {d : ℝ} (hd : 0 ≤ d) {x y : V}
    (h : (light G d).Reachable x y) : G.dist x y ≤ ENNReal.ofReal (Fintype.card V * d) := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hle : light G d ≤ G.graph := fun _ _ h => h.1
  refine iInf_le_of_le (p.mapLe hle) ?_
  rw [WGraph.walkWeight, Walk.edges_mapLe_eq_edges]
  have hwt : ∀ e ∈ p.edges, ENNReal.ofReal (G.w e) ≤ ENNReal.ofReal d := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have h : (light G d).Adj a b := p.edges_subset_edgeSet he
      exact ENNReal.ofReal_le_ofReal h.2
  refine (List.sum_le_sum (g := fun _ => ENNReal.ofReal d) hwt).trans ?_
  rw [List.map_const', List.sum_replicate, Walk.length_edges, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.mpr hp.length_lt.le) le_rfl

end Light

private theorem pad {m M : ℕ} (hm : 0 < m) (h : m ≤ M) :
    ∃ f : Fin M → Fin m, Function.Surjective f := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨Function.invFun (Fin.castLE h), (Function.leftInverse_invFun (Fin.castLE_injective h)).surjective⟩

private def Gap (n ε t d : ℝ) : Prop := 128 * n ^ 5 * t ≤ ε * d

private theorem periods (n ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ 90 * ε⁻¹ * logL n ∧
      (n ^ 2 ≤ K ∨ 128 * n ^ 5 ≤ ε * (1 + ε / 4) ^ K) := by
  let a := ⌈4 / ε⌉₊
  let b := ⌈10 + 7 * logL n⌉₊
  have hl : 1 ≤ logL n := le_max_left _ _
  have ha : 4 / ε ≤ a := Nat.le_ceil _
  have hb : 10 + 7 * logL n ≤ b := Nat.le_ceil _
  have ha' : 0 < (a : ℝ) := lt_of_lt_of_le (by positivity) ha
  have hb' : 1 ≤ (b : ℝ) := by linarith
  have ha₁ : (a : ℝ) ≤ 5 * ε⁻¹ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 / ε by positivity)
    unfold a
    rw [← div_eq_mul_inv]
    field_simp at h ⊢
    linarith
  have hb₁ : (b : ℝ) ≤ 18 * logL n := by
    have h : (b : ℝ) < 10 + 7 * logL n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨a * b, Nat.mul_pos (by exact_mod_cast ha') (by exact_mod_cast hb'), ?_, ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul ha₁ hb₁ (by positivity) (by positivity)).trans_eq ?_
    ring
  by_cases h : n ^ 2 ≤ ((a * b : ℕ) : ℝ)
  · exact Or.inl h
  right
  rw [Nat.cast_mul] at h
  have hnε : 1 ≤ ε * n ^ 2 := by
    have h₁ := (div_le_iff₀ he).mp ha
    have h₂ : (a : ℝ) ≤ n ^ 2 := (le_mul_of_one_le_right ha'.le hb').trans (le_of_not_ge h)
    nlinarith
  have htwo : (2 : ℝ) ≤ (1 + ε / 4) ^ a := by
    have h₁ := (div_le_iff₀ he).mp ha
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) _)
  have hlarge : 128 * n ^ 7 ≤ (2 : ℝ) ^ b := by
    have hn₀ : 0 < n := by linarith
    have h₀ : n ≤ (2 : ℝ) ^ (logL n) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hn₀).mp (le_max_right _ _)
    calc
      128 * n ^ 7 ≤ (2 : ℝ) ^ 10 * ((2 : ℝ) ^ (logL n)) ^ 7 := by gcongr <;> norm_num
      _ = (2 : ℝ) ^ (10 + 7 * logL n) := by
        rw [Real.rpow_add (by norm_num), mul_comm (7 : ℝ)]
        norm_cast
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  calc
    128 * n ^ 5 ≤ 128 * n ^ 5 * (ε * n ^ 2) := le_mul_of_one_le_right (by positivity) hnε
    _ = ε * (128 * n ^ 7) := by ring
    _ ≤ ε * (1 + ε / 4) ^ (a * b) := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (hlarge.trans (pow_le_pow_left₀ (by norm_num) htwo _)) he.le

private theorem split_scales (n ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1)
    (D : Finset ℝ) (hD : ∀ d ∈ D, 0 < d) (hcard : (D.card : ℝ) ≤ n ^ 2) :
    ∃ K : ℕ, 0 < K ∧ (K : ℝ) ≤ 90 * ε⁻¹ * logL n ∧ ∃ S : Fin K → Finset ℝ,
      (∀ i, ∀ d ∈ S i, 0 < d ∧ ∀ t ∈ S i, t < d → Gap n ε t d) ∧
      ∀ d ∈ D, ∃ i, ∃ a ∈ S i, d ≤ a ∧ a ≤ (1 + ε / 4) * d := by
  classical
  obtain ⟨K, hk, hk', hsep⟩ := periods n ε hn he he'
  let b := 1 + ε / 4
  have hb : 1 < b := by unfold b; linarith
  have hb' := one_pos.trans hb
  let j := fun x : ↥D => ⌈Real.logb b x.val⌉
  let r := fun x : ↥D => b ^ (j x : ℝ)
  have colors : ∃ c : ↥D → Fin K, ∀ x y, c x = c y → r x < r y → Gap n ε (r x) (r y) := by
    rcases hsep with h | h
    · have hle : Fintype.card ↥D ≤ K := by
        rw [Fintype.card_coe]
        exact_mod_cast hcard.trans h
      refine ⟨fun x => Fin.castLE hle (Fintype.equivFin _ x), ?_⟩
      intro x y hxy hlt
      have heq := (Fintype.equivFin _).injective (Fin.castLE_injective hle hxy)
      exact (hlt.ne (congrArg r heq)).elim
    have hk₀ : (0 : ℤ) < K := by exact_mod_cast hk
    let c : ↥D → Fin K := fun x => ⟨(j x % K).toNat, by
      have := Int.emod_lt_of_pos (j x) hk₀
      omega⟩
    refine ⟨c, ?_⟩
    intro x y hxy hlt
    have hj : j x < j y := by
      by_contra! hz
      exact hlt.not_ge (Real.rpow_le_rpow_of_exponent_le hb.le (by exact_mod_cast hz))
    have heq : j x ≡ j y [ZMOD (K : ℤ)] := by
      have hval : (j x % K).toNat = (j y % K).toNat := congrArg Fin.val hxy
      have hx := Int.emod_nonneg (j x) hk₀.ne'
      have hy := Int.emod_nonneg (j y) hk₀.ne'
      unfold Int.ModEq
      omega
    have hkxy := Int.le_of_dvd (sub_pos.mpr hj) heq.dvd
    have hrd : b ^ K * r x ≤ r y := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_add hb']
      apply Real.rpow_le_rpow_of_exponent_le hb.le
      exact_mod_cast (show (K : ℤ) + j x ≤ j y by omega)
    unfold Gap
    refine (mul_le_mul_of_nonneg_right h (show 0 ≤ r x from Real.rpow_nonneg hb'.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hrd he.le
  obtain ⟨c, hc⟩ := colors
  let S := fun i => (Finset.univ.filter fun x => c x = i).image r
  refine ⟨K, hk, hk', S, ?_, ?_⟩
  · intro i d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    refine ⟨Real.rpow_pos_of_pos hb' _, ?_⟩
    intro t ht hlt
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact hc x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hlt
  · intro d hd
    let x : ↥D := ⟨d, hd⟩
    have hpos := hD d hd
    refine ⟨c x, r x, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩,
      (Real.logb_le_iff_le_rpow hb hpos).mp (Int.le_ceil _), ?_⟩
    have h := Real.rpow_le_rpow_of_exponent_le hb.le (Int.ceil_lt_add_one (Real.logb b d)).le
    rw [Real.rpow_add hb', Real.rpow_logb hb' hb.ne' hpos, Real.rpow_one, mul_comm d] at h
    exact h

private theorem Gap.small {n ε t d : ℝ} (h : Gap n ε t d) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    n * t ≤ n ^ 5 * t ∧ 128 * (n * t) ≤ ε * d := by
  have hpow : n ≤ n ^ 5 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 5)
  have hle := mul_le_mul_of_nonneg_right hpow ht
  exact ⟨hle, le_trans (by linarith only [hle]) h⟩

private theorem Gap.le {n ε t d : ℝ} (h : Gap n ε t d) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (hd : 0 < d) (he : ε ≤ 1) : t ≤ d := by
  have h₁ := (h.small hn ht).2
  have h₂ := le_mul_of_one_le_left ht hn
  nlinarith

section ScaleAssembly
variable {V X : Type} [Fintype V] (G : WGraph V) (cost : X → V → V → ℝ≥0∞)
    (ramsey : Bool) (α ε : ℝ) (M : ℕ)

private def Service (F : Fin M → X) (d : ℝ) : Prop :=
  (∀ x y, G.dist x y ≤ ENNReal.ofReal d →
    ∃ i, cost (F i) x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d)) ∧
  (ramsey = true → ∀ x, ∃ i, ∀ y, G.dist x y ≤ ENNReal.ofReal d →
    cost (F i) x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d))

private def Upgrade (ok : ℝ → X → Prop) : Prop :=
  ∀ t d : ℝ, 0 ≤ t → 0 < d → Gap (Fintype.card V) ε t d →
    ∀ F : Fin M → X, (∀ i, ok t (F i)) → ∃ T : Fin M → X,
      (∀ i, ok d (T i)) ∧ Service G cost ramsey α ε M T d ∧
      ∀ i u v, G.dist u v ≤ ENNReal.ofReal t → cost (T i) u v ≤ cost (F i) u v

private theorem one_chain (ok : ℝ → X → Prop) (base : X) (hbase : ok 0 base)
    (step : Upgrade G cost ramsey α ε M ok) (S : Finset ℝ)
    (hs : ∀ d ∈ S, 0 < d ∧ ∀ t ∈ S, t < d → Gap (Fintype.card V) ε t d) (he : 0 < ε) :
    ∃ (t : ℝ) (F : Fin M → X), (t = 0 ∨ t ∈ S) ∧ 0 ≤ t ∧
      (∀ i, ok t (F i)) ∧ ∀ d ∈ S, d ≤ t ∧ Service G cost ramsey α ε M F d := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ => base, Or.inl rfl, le_rfl, fun _ => hbase, by simp⟩
  | insert d S hd ih =>
    obtain ⟨t, F, ht, ht₀, hF, hservice⟩ := ih (fun x hx =>
      ⟨(hs x (Finset.mem_insert_of_mem hx)).1,
        fun y hy => (hs _ (Finset.mem_insert_of_mem hx)).2 y (Finset.mem_insert_of_mem hy)⟩)
    obtain ⟨hd₀, hgap⟩ := hs d (Finset.mem_insert_self _ _)
    have hsep : Gap (Fintype.card V) ε t d := by
      rcases ht with rfl | ht
      · unfold Gap
        rw [mul_zero]
        positivity
      exact hgap _ (Finset.mem_insert_of_mem ht) (hd _ ht)
    obtain ⟨T, hT, hg, hle⟩ := step t d ht₀ hd₀ hsep F hF
    refine ⟨d, T, Or.inr (Finset.mem_insert_self _ _), hd₀.le, hT, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨le_rfl, hg⟩
    obtain ⟨hrt, hp, hn⟩ := hservice r hr
    refine ⟨(hd _ hr).le, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨i, hi⟩ := hp _ _ hxy
      exact ⟨i, (hle i x y (hxy.trans (ENNReal.ofReal_le_ofReal hrt))).trans hi⟩
    · intro h x
      obtain ⟨i, hi⟩ := hn h x
      exact ⟨i, fun y hxy => (hle i x y (hxy.trans (ENNReal.ofReal_le_ofReal hrt))).trans (hi y hxy)⟩

private theorem assemble (ok : ℝ → X → Prop) (good : X → Prop) (base : X) (hbase : ok 0 base)
    (step : Nonempty V → Upgrade G cost ramsey α ε M ok)
    (hout : ∀ t A, ok t A → good A ∧ ∀ x, cost A x x = 0)
    (hM : Nonempty V → 0 < M) (he : 0 < ε) (he' : ε ≤ 1) (ha : 1 ≤ α)
    (hzero : ∀ x y, G.dist x y = 0 → x = y) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧ ∃ F : Fin m → X,
      (∀ i, good (F i)) ∧
      (∀ x y, ∃ i, cost (F i) x y ≤ ENNReal.ofReal ((1 + ε) * α) * G.dist x y) ∧
      (ramsey = true → ∀ x, ∀ Δ : ℝ, 0 < Δ → ∃ i, ∀ y, G.dist x y ≤ ENNReal.ofReal Δ →
        cost (F i) x y ≤ ENNReal.ofReal ((1 + ε) * α * Δ)) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    refine ⟨0, ?_, Fin.elim0, fun i => i.elim0, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  | inr h =>
    have hm := hM h
    have hn : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    let D := (Finset.univ.image fun e : V × V => (G.dist e.1 e.2).toReal).filter (0 < ·)
    have hmem : ∀ x y, x ≠ y → G.dist x y ≠ ∞ → (G.dist x y).toReal ∈ D := by
      intro x y hne hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩,
        ENNReal.toReal_pos (mt (hzero x y) hne) hf⟩
    have hcard : (D.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have hl : D.card ≤ (Finset.univ : Finset (V × V)).card :=
        (Finset.card_filter_le _ _).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_prod] at hl
      rw [sq]
      exact_mod_cast hl
    obtain ⟨K, hk, hsize, S, hs, hcov⟩ := split_scales _ ε hn he he' D
      (fun _ hx => (Finset.mem_filter.mp hx).2) hcard
    choose t F _ _ hF hserv using fun i => one_chain G cost ramsey α ε M ok base hbase (step h) (S i) (hs i) he
    let e : Fin K × Fin M ≃ Fin (K * M) := Fintype.equivFinOfCardEq (by simp)
    let T := fun j => F (e.symm j).1 (e.symm j).2
    let j₀ := e (⟨0, hk⟩, ⟨0, hm⟩)
    have hcost : ∀ j, good (T j) ∧ ∀ x, cost (T j) x x = 0 := fun j => hout _ _ (hF _ _)
    have hround : ∀ d ≥ (0 : ℝ), ∀ a ≤ (1 + ε / 4) * d,
        ENNReal.ofReal ((1 + ε / 4) * α * a) ≤ ENNReal.ofReal ((1 + ε) * α * d) := by
      intro d hd a h
      apply ENNReal.ofReal_le_ofReal
      have hab : (1 + ε / 4) ^ 2 ≤ 1 + ε := by nlinarith
      calc
        _ ≤ (1 + ε / 4) * α * ((1 + ε / 4) * d) := by gcongr
        _ = (1 + ε / 4) ^ 2 * α * d := by ring
        _ ≤ _ := by gcongr
    refine ⟨K * M, ?_, T, fun i => (hcost i).1, ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _)).trans_eq (by ring)
    · intro x y
      by_cases hxy : x = y
      · exact ⟨j₀, by rw [hxy, (hcost j₀).2]; exact bot_le⟩
      by_cases hf : G.dist x y = ∞
      · exact ⟨j₀, by rw [hf, ENNReal.mul_top (by positivity)]; exact le_top⟩
      obtain ⟨i, a, hi, h₁, h₂⟩ := hcov _ (hmem x y hxy hf)
      obtain ⟨j, hj⟩ := (hserv _ a hi).2.1 x y ((ENNReal.le_ofReal_iff_toReal_le hf (hs i a hi).1.le).mpr h₁)
      refine ⟨e (i,j), ?_⟩
      simp only [T, Equiv.symm_apply_apply]
      refine (hj.trans (hround _ ENNReal.toReal_nonneg _ h₂)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf]
    · intro hr x Δ hΔ
      let E := D.filter (· ≤ Δ)
      by_cases hem : E.Nonempty
      · obtain ⟨d, hd, hmax⟩ := E.exists_max_image id hem
        obtain ⟨hdD, hdΔ⟩ := Finset.mem_filter.mp hd
        obtain ⟨i, a, hi, h₁, h₂⟩ := hcov d hdD
        obtain ⟨j, hj⟩ := (hserv i a hi).2.2 hr x
        refine ⟨e (i,j), ?_⟩
        intro y hy
        by_cases heq : x = y
        · rw [heq, (hcost _).2]; exact bot_le
        have hf := (hy.trans_lt ENNReal.ofReal_lt_top).ne
        have hm : (G.dist x y).toReal ≤ d := hmax _ (Finset.mem_filter.mpr
          ⟨hmem x y heq hf, (ENNReal.le_ofReal_iff_toReal_le hf hΔ.le).mp hy⟩)
        simp only [T, Equiv.symm_apply_apply]
        exact (hj _ ((ENNReal.le_ofReal_iff_toReal_le hf (hs i a hi).1.le).mpr (hm.trans h₁))).trans
          (hround Δ hΔ.le a (h₂.trans (mul_le_mul_of_nonneg_left hdΔ (by positivity))))
      · refine ⟨j₀, ?_⟩
        intro y hy
        by_cases heq : x = y
        · rw [heq, (hcost _).2]; exact bot_le
        have hf := (hy.trans_lt ENNReal.ofReal_lt_top).ne
        exact (hem ⟨_, Finset.mem_filter.mpr ⟨hmem x y heq hf,
          (ENNReal.le_ofReal_iff_toReal_le hf hΔ.le).mp hy⟩⟩).elim

end ScaleAssembly

section MergeHST
variable {V : Type}

private theorem all_ultra (H : HST V) (x y z : V) : H.ρ x z ≤ max (H.ρ x y) (H.ρ y z) := by
  by_cases hx : x ∈ H.leaves
  · by_cases hy : y ∈ H.leaves
    · by_cases hz : z ∈ H.leaves
      · exact H.ultra x hx y hy z hz
      rw [H.off y z (Or.inr hz), max_eq_right le_top]
      exact le_top
    rw [H.off x y (Or.inr hy), max_eq_left le_top]
    exact le_top
  rw [H.off x y (Or.inl hx), max_eq_left le_top]
  exact le_top

private noncomputable def mergeH (A B : HST V) (q : V → V) (r : ℝ≥0∞)
    (ha : A.leaves = Set.univ) : HST V := by
  classical
  let f := fun x y => if q x = q y then min (A.ρ x y) r else B.ρ (q x) (q y) + (r + r)
  refine ⟨Set.univ, f, ?_, ?_, ?_, by simp⟩
  · intro x _
    simp [f, A.self x (by rw [ha]; trivial)]
  · intro x y
    simp only [f, eq_comm (a := q y) (b := q x), A.symm x y, B.symm (q x) (q y)]
  · intro x _ y _ z _
    unfold f
    by_cases hxy : q x = q y
    · rw [if_pos hxy, hxy]
      split
      next he =>
        have h := all_ultra A x y z
        exact (min_le_min_right r h).trans_eq (min_max_distrib_right _ _ _)
      exact le_max_right _ _
    rw [if_neg hxy]
    by_cases hyz : q y = q z
    · rw [if_pos hyz, ← hyz, if_neg hxy]
      exact le_max_left _ _
    rw [if_neg hyz]
    split
    · exact (min_le_right _ _).trans ((le_add_left (le_add_right le_rfl)).trans (le_max_left _ _))
    · rw [max_add_add_right]
      exact add_le_add (all_ultra B _ _ _) le_rfl

private def HOk (G : WGraph V) (_ : ℝ) (A : HST V) : Prop :=
  A.leaves = Set.univ ∧ ∀ x y, G.dist x y ≤ A.ρ x y

private noncomputable def discreteH (V : Type) : HST V := by
  classical
  refine ⟨Set.univ, fun x y => if x = y then 0 else ∞, by simp, ?_, ?_, by simp⟩
  · intro x y; simp [eq_comm]
  · intro x _ y _ z _; split_ifs <;> simp_all

private theorem hupgrade [Fintype V] [Nonempty V] (G : WGraph V) (α ε : ℝ) (M : ℕ) (ramsey : Bool)
    (ha : 1 ≤ α) (he : 0 < ε)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∃ m ≤ M, ∃ B : Fin m → HST V,
      IsHSTCover G B ∧ HSTScaleLE G B Δ α ∧ (ramsey = true → HSTRamseyScale G B Δ α)) :
    Upgrade G HST.ρ ramsey α ε M (HOk G) := by
  classical
  intro t d ht hd hgap F hF
  let n := (Fintype.card V : ℝ)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α := V)
  let r := n * t
  have hr : 0 ≤ r := mul_nonneg (zero_le_one.trans hn) ht
  let R := ENNReal.ofReal r
  let L := light G t
  choose rep hrep using fun C : L.ConnectedComponent => C.nonempty_supp
  let q := fun x => rep (L.connectedComponentMk x)
  have hq : ∀ x, L.connectedComponentMk (q x) = L.connectedComponentMk x :=
    fun x => hrep (L.connectedComponentMk x)
  have hclose : ∀ x, G.dist (q x) x ≤ R :=
    fun x => small_component G ht (SimpleGraph.ConnectedComponent.exact (hq x))
  have hsame : ∀ x y, q x = q y → G.dist x y ≤ R := fun x y h =>
    small_component G ht (SimpleGraph.ConnectedComponent.exact
      ((hq x).symm.trans ((congrArg L.connectedComponentMk h).trans (hq y))))
  have hb : ∀ x y z w, G.dist x z ≤ R → G.dist w y ≤ R → G.dist x y ≤ G.dist z w + (R + R) := by
    intro x y z w hx hy
    exact (graph_triangle G x z y).trans ((add_le_add hx ((graph_triangle G z w y).trans
      (add_le_add le_rfl hy))).trans_eq (by ac_rfl))
  let Δ := d + (r + r)
  have hΔ : 0 < Δ := by unfold Δ; positivity
  obtain ⟨m, hm, B, hdom, hpair, hram⟩ := scale Δ hΔ
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨j, _⟩ := hpair x x (by simp [graph_self])
  obtain ⟨f, hf⟩ := pad (Nat.zero_lt_of_lt j.isLt) hm
  let T := fun i => mergeH (F i) (B (f i)) q R (hF i).1
  have harg : ∀ x y, G.dist x y ≤ ENNReal.ofReal d → G.dist (q x) (q y) ≤ ENNReal.ofReal Δ := by
    intro x y h
    unfold Δ
    rw [ENNReal.ofReal_add hd.le (by positivity), ENNReal.ofReal_add hr hr]
    exact (hb _ _ _ _ (hclose x) (by rw [graph_symm]; exact hclose y)).trans (add_le_add h le_rfl)
  have hc : ENNReal.ofReal (α * Δ) + (R + R) ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    unfold R
    rw [← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : 128 * r ≤ ε * d := (hgap.small hn ht).2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ α by linarith)
    unfold Δ
    nlinarith
  have huse : ∀ i x y, (B (f i)).ρ (q x) (q y) ≤ ENNReal.ofReal (α * Δ) →
      (T i).ρ x y ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    intro i x y h
    simp only [T, mergeH]
    split
    · exact (min_le_right _ _).trans ((le_add_left (le_add_right le_rfl)).trans hc)
    exact (add_le_add h le_rfl).trans hc
  refine ⟨T, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨rfl, ?_⟩
    intro u v
    simp only [T, mergeH]
    split
    next h => exact le_min ((hF i).2 u v) (hsame u v h)
    exact (hb u v (q u) (q v) (by rw [graph_symm]; exact hclose u) (hclose v)).trans
      (add_le_add (hdom _ _ _) le_rfl)
  · intro u v huv
    obtain ⟨j, hj⟩ := hpair _ _ (harg u v huv)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, huse i u v hj⟩
  · intro hr u
    obtain ⟨j, hj⟩ := hram hr (q u)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, fun v hv => huse i u v (hj _ (harg u v hv))⟩
  · intro i u v huv
    obtain ⟨p, _⟩ := light_path G ht huv
    have heq : q u = q v := congrArg rep (SimpleGraph.ConnectedComponent.sound p.reachable)
    simp only [T, mergeH, if_pos heq]
    exact min_le_left _ _

end MergeHST

private theorem global_hst {V : Type} [Fintype V] (G : WGraph V) (α ε : ℝ) (M : ℕ) (ramsey : Bool)
    (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∃ m ≤ M, ∃ B : Fin m → HST V,
      IsHSTCover G B ∧ HSTScaleLE G B Δ α ∧ (ramsey = true → HSTRamseyScale G B Δ α)) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧ ∃ H : Fin m → HST V,
      IsHSTCover G H ∧ HSTStretchLE G H ((1 + ε) * α) ∧
        (ramsey = true → HSTAlmostRamsey G H ((1 + ε) * α)) := by
  classical
  have hM : Nonempty V → 0 < M := by
    rintro ⟨x⟩
    obtain ⟨m, hm, B, _, hp, _⟩ := scale 1 one_pos
    obtain ⟨i, _⟩ := hp x x (by simp [graph_self])
    exact (Nat.zero_lt_of_lt i.isLt).trans_le hm
  exact assemble G HST.ρ ramsey α ε M (HOk G) (fun A => ∀ x y, G.dist x y ≤ A.ρ x y)
    (discreteH V) ⟨rfl, by intro x y; simp only [discreteH]; split; next h => simp [h, graph_self]
                           exact le_top⟩
    (fun _ => hupgrade G α ε M ramsey ha he scale)
    (fun _ A h => ⟨h.2, fun x => A.self x (by rw [h.1]; trivial)⟩) hM he he' ha (graph_sep G)

private theorem larger_log (n : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) : logL n ≤ logL (n / ε) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact max_le_max le_rfl (Real.logb_le_logb_of_le (by norm_num) (by positivity)
    ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (by positivity) he')))

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (ε α : ℝ) (M : ℕ) (ramsey : Bool),
        0 < ε → ε ≤ 1 → 1 ≤ α →
        (∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
          ∃ m ≤ M, ∃ T : Fin m → HST W,
            IsHSTCover H T ∧ HSTScaleLE H T Δ α ∧
            (ramsey = true → HSTRamseyScale H T Δ α)) →
        ∃ m : ℕ, (m : ℝ) ≤ C * M * ε⁻¹ * logL ((Fintype.card V : ℝ) / ε) ∧
          ∃ T : Fin m → HST V,
            IsHSTCover G T ∧ HSTStretchLE G T ((1 + ε) * α) ∧
            (ramsey = true → HSTAlmostRamsey G T ((1 + ε) * α)) := by
  refine ⟨90, by norm_num, ?_⟩
  intro V _ G ε α M ramsey he he' ha hall
  obtain ⟨m, hm, H, hh⟩ := global_hst G α ε M ramsey ha he he'
    (fun Δ hΔ => hall Δ hΔ V G (self_minor G))
  exact ⟨m, hm.trans (mul_le_mul_of_nonneg_left (larger_log _ he he') (by positivity)), H, hh⟩
