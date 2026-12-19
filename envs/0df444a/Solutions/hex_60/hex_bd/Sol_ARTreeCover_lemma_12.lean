-- Prove2me | solution 1 for ARTreeCover.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:12:01.516503+00:00
-- url     : https://prove2.me/submissions/e77dd4a0-99bb-4f69-b27b-8e9c2612355d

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

section Projection
open SimpleGraph
variable {V W : Type}

private theorem lift_cost [Fintype W] (B : SimpleGraph W) (w : Sym2 W → ℝ≥0∞)
    (D : V → V → ℝ≥0∞) (q : V → W) (r e : ℝ≥0∞)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (hr : ∀ x y, q x = q y → D x y ≤ r)
    (he : ∀ x b, B.Adj (q x) b → w s(q x,b) ≠ ∞ → ∃ y, q y = b ∧ D x y ≤ w s(q x,b) + e)
    (x y : V) : D x y ≤ (⨅ p : B.Walk (q x) (q y), (p.edges.map w).sum) +
      (Fintype.card W * e + r) := by
  classical
  have aux : ∀ {a b} (p : B.Walk a b) (u v : V), q u = a → q v = b →
      D u v ≤ (p.edges.map w).sum + (p.length * e + r) := by
    intro a b p
    induction p with
    | nil =>
      intro u v hu hv
      simpa using hr u v (hu.trans hv.symm)
    | @cons a b c h p ih =>
      intro u v hu hv
      subst a
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.length_cons, Nat.cast_succ, add_mul, one_mul]
      by_cases htop : w s(q u,b) = ∞
      · simp [htop]
      obtain ⟨z, hz, hcost⟩ := he u b h htop
      exact (htri u z v).trans ((add_le_add hcost (ih z v hz hv)).trans_eq (by ac_rfl))
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => (aux p.toPath.val x y rfl rfl).trans ?_
  have hlen := p.toPath.property.length_lt
  exact add_le_add ((p.edges_bypass_sublist_edges.map w).sum_le_sum (fun _ _ => bot_le))
    (add_le_add (mul_le_mul' (Nat.cast_le.mpr hlen.le) le_rfl) le_rfl)

private theorem path_project (B : SimpleGraph V) (H : SimpleGraph W) (q : V → W)
    (h : ∀ x y, B.Adj x y → q x = q y ∨ H.Adj (q x) (q y)) {x y : V}
    (hp : B.Reachable x y) : H.Reachable (q x) (q y) := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact .rfl
  | cons e _ ih =>
    rcases h _ _ e with he | he
    · rw [he]; exact ih
    exact he.reachable.trans ih

private theorem bridge_lift (T : SimpleGraph V) (B : SimpleGraph W) (q : V → W)
    (h : ∀ x y, T.Adj x y → q x = q y ∨ B.Adj (q x) (q y)) (hb : B.IsAcyclic)
    {a b : W} (he : B.Adj a b) {x y : V} (hx : q x = a) (hy : q y = b) (ht : T.Reachable x y) :
    ∃ u v, q u = a ∧ q v = b ∧ T.Adj u v := by
  by_contra hn
  have hh : ∀ u v, T.Adj u v → q u = q v ∨ (B.deleteEdges {s(a,b)}).Adj (q u) (q v) := by
    intro u v huv
    refine (h u v huv).imp_right fun hadj => deleteEdges_adj.mpr ⟨hadj, ?_⟩
    intro hmem
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact hn ⟨u,v,h₁,h₂,huv⟩
    · exact hn ⟨v,u,h₂,h₁,huv.symm⟩
  have hr := path_project _ _ _ hh ht
  rw [hx, hy] at hr
  exact (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hb (B.mem_edgeSet.mpr he))) hr

private theorem contract [Fintype V] (G : WGraph V) (d : ℝ) (q : V → W) :
    ∃ H : WGraph W,
      (∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b)) ∧
      (∀ x y, (light G d).Adj x y → q x ≠ q y →
        H.graph.Adj (q x) (q y) ∧ H.w s(q x,q y) ≤ G.w s(x,y)) := by
  classical
  let L := light G d
  let J := L.map q
  let candidates := fun e : Sym2 W =>
    Finset.univ.filter fun f : Sym2 V => f ∈ L.edgeSet ∧ Sym2.map q f = e
  have hc : ∀ e ∈ J.edgeSet, (candidates e).Nonempty := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨_, x, y, hx, rfl, rfl⟩ := (map_adj' q L a b).mp he
      exact ⟨s(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩⟩
  choose f hf hmin using fun e he => (candidates e).exists_min_image G.w (hc e he)
  let wt := fun e => if he : e ∈ J.edgeSet then G.w (f e he) else 0
  have pos : ∀ e ∈ J.edgeSet, 0 < wt e := by
    intro e he
    rw [show wt e = G.w (f e he) from dif_pos he]
    have hle : L ≤ G.graph := fun _ _ h => h.1
    exact G.w_pos _ (edgeSet_mono hle (Finset.mem_filter.mp (hf e he)).2.1)
  let H : WGraph W := ⟨J, wt, pos⟩
  refine ⟨H, ?_, ?_⟩
  · intro a b he
    have hm : s(a,b) ∈ J.edgeSet := he
    have hh := (Finset.mem_filter.mp (hf _ hm)).2
    suffices h : ∀ z : Sym2 V, z ∈ L.edgeSet → Sym2.map q z = s(a,b) → G.w z = H.w s(a,b) →
        ∃ x y, q x = a ∧ q y = b ∧ L.Adj x y ∧ G.w s(x,y) = H.w s(a,b) from
      h _ hh.1 hh.2 (show H.w s(a,b) = G.w (f _ hm) from dif_pos hm).symm
    intro z
    induction z using Sym2.inductionOn with
    | _ x y =>
      intro hxy hq hw
      rw [Sym2.map_mk, Sym2.eq_iff] at hq
      rcases hq with h | h
      · exact ⟨x, y, h.1, h.2, hxy, hw⟩
      · exact ⟨y, x, h.2, h.1, (L.mem_edgeSet.mp hxy).symm, by rw [Sym2.eq_swap]; exact hw⟩
  · intro x y hx hne
    have he : s(q x,q y) ∈ J.edgeSet := map_adj_apply' hx hne
    exact ⟨he, (show H.w s(q x,q y) = G.w (f _ he) from dif_pos he).trans_le
      (hmin _ he s(x,y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩))⟩

private theorem projected_distance [Fintype V] (G : WGraph V) (H : WGraph W) (q : V → W)
    (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x y, (light G d).Adj x y → q x ≠ q y →
        H.graph.Adj (q x) (q y) ∧ H.w s(q x,q y) ≤ G.w s(x,y))
    (x y : V) (hxy : G.dist x y ≤ ENNReal.ofReal d) : H.dist (q x) (q y) ≤ ENNReal.ofReal d := by
  obtain ⟨p, hp⟩ := light_path G hd hxy
  refine le_trans ?_ hp
  clear hp hxy
  induction p with
  | nil => simp [graph_self]
  | @cons x y z e p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons]
    by_cases he : q x = q y
    · rw [he]
      exact le_add_left ih
    obtain ⟨he, hw⟩ := h x y e he
    have hed : H.dist (q x) (q y) ≤ ENNReal.ofReal (G.w s(x,y)) :=
      iInf_le_of_le (Walk.cons he Walk.nil) (by simpa [WGraph.walkWeight] using ENNReal.ofReal_le_ofReal hw)
    exact (graph_triangle H _ _ _).trans (add_le_add hed ih)

private theorem connected_fibers (G : WGraph V) (H : WGraph W) (q : V → W) (d : ℝ)
    (hclose : ∀ u v, q u = q v → (light G d).Reachable u v)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    {u v : V} (h : H.dist (q u) (q v) ≠ ∞) : (light G d).Reachable u v := by
  have hex : H.graph.Reachable (q u) (q v) := by
    by_contra he
    exact h (top_unique (le_iInf fun p => (he p.reachable).elim))
  have aux : ∀ {a b} (p : H.graph.Walk a b) (x y : V), q x = a → q y = b →
      (light G d).Reachable x y := by
    intro a b p
    induction p with
    | nil => intro x y hx hy; exact hclose _ _ (hx.trans hy.symm)
    | cons e p ih =>
      intro x y hx hy
      obtain ⟨z, w, hz, hw, he, _⟩ := hlift _ _ e
      exact (hclose x z (hx.trans hz.symm)).trans (he.reachable.trans (ih w y hw hy))
  obtain ⟨p⟩ := hex
  exact aux p u v rfl rfl

private theorem original_lift [Fintype V] [Fintype W]
    (G : WGraph V) (H : WGraph W) (q : V → W) (t d : ℝ) (ht : 0 ≤ t)
    (heq : ∀ x y, q x = q y ↔ (light G t).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    (x y : V) :
    G.dist x y ≤ H.dist (q x) (q y) +
      (Fintype.card W * ENNReal.ofReal (Fintype.card V * t) + ENNReal.ofReal (Fintype.card V * t)) := by
  apply lift_cost H.graph (fun e => ENNReal.ofReal (H.w e)) G.dist q _ _ (graph_triangle G)
  · exact fun a b h => small_component G ht ((heq _ _).mp h)
  intro u b e _
  obtain ⟨z, w, hz, hw, he, hwt⟩ := hlift _ _ e
  have hedge : G.dist z w ≤ ENNReal.ofReal (H.w s(q u,b)) := by
    refine iInf_le_of_le (Walk.cons he.1 Walk.nil) ?_
    simp [WGraph.walkWeight, hwt]
  refine ⟨w, hw, (graph_triangle G u z w).trans ?_⟩
  rw [add_comm (ENNReal.ofReal (H.w _))]
  exact add_le_add (small_component G ht ((heq _ _).mp hz.symm)) hedge

end Projection

section ForestLift
open SimpleGraph
variable {V W : Type}

private noncomputable def fixedCost (G : WGraph V) (s : Bool) : Sym2 V → ℝ≥0∞ :=
  if s then (fun e => ENNReal.ofReal (G.w e)) else Sym2.lift ⟨G.dist, graph_symm G⟩

private def Allowed (G : WGraph V) (s : Bool) (d : ℝ) (A : SimpleGraph V) : Prop :=
  ∀ x y, A.Adj x y → (light G d).Reachable x y ∧ (s = true → (light G d).Adj x y)

private def FOk (G : WGraph V) (s : Bool) (d : ℝ) (A : WForest V) : Prop :=
  Allowed G s d A.graph ∧ A.w = fixedCost G s

private theorem canonical [Fintype V] (G : WGraph V) (s : Bool) (d : ℝ) (A : SimpleGraph V)
    (ht : A.IsAcyclic) (h : Allowed G s d A) : ∃ F : WForest V, F.graph = A ∧ FOk G s d F := by
  have hpos : ∀ e ∈ A.edgeSet, 0 < fixedCost G s e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have hadj := A.mem_edgeSet.mp he
      cases s with
      | false => exact pos_iff_ne_zero.mpr (mt (graph_sep G x y) hadj.ne)
      | true => exact ENNReal.ofReal_pos.mpr (G.w_pos _ (G.graph.mem_edgeSet.mpr ((h x y hadj).2 rfl).1))
  exact ⟨⟨A, ht, fixedCost G s, hpos⟩, rfl, h, rfl⟩

private theorem forest_triangle (A : WForest V) (x y z : V) :
    A.dist x z ≤ A.dist x y + A.dist y z := by
  unfold WForest.dist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => iInf_le_of_le (p.append q) ?_
  simp

private theorem forest_edge (A : WForest V) {x y : V} (he : A.graph.Adj x y) :
    A.dist x y ≤ A.w s(x,y) := iInf_le_of_le (Walk.cons he Walk.nil) (by simp)

private theorem forest_out (G : WGraph V) (s : Bool) (t : ℝ) (A : WForest V) (h : FOk G s t A) :
    ((∀ x y, G.dist x y ≤ A.dist x y) ∧ (s = true → A.IsSpanning G)) ∧ ∀ x, A.dist x x = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    refine le_iInf fun p => ?_
    induction p with
    | nil => simp [graph_self]
    | @cons x y z e p ih =>
      rw [Walk.edges_cons, List.map_cons, List.sum_cons]
      refine (graph_triangle G x y z).trans (add_le_add ?_ ih)
      rw [h.2]
      cases s with
      | false => exact le_rfl
      | true =>
        exact iInf_le_of_le (Walk.cons ((h.1 x y e).2 rfl).1 Walk.nil) (by simp [WGraph.walkWeight, fixedCost])
  · intro hs
    subst s
    exact ⟨fun x y e => ((h.1 x y e).2 rfl).1, fun e _ => congrFun h.2 e⟩
  · intro x
    exact le_antisymm (iInf_le_of_le Walk.nil (by simp)) bot_le

private theorem internal_cost [Fintype V] [Nonempty V] (G : WGraph V) (s : Bool) (t : ℝ)
    (ht : 0 ≤ t) (B : SimpleGraph V) (hb : Allowed G s t B)
    (T : WForest V) (htw : T.w = fixedCost G s) (hle : B ≤ T.graph) {x y : V} (hr : B.Reachable x y) :
    T.dist x y ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 2 * t) := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine iInf_le_of_le (p.mapLe hle) ?_
  rw [Walk.edges_mapLe_eq_edges, htw]
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hw : ∀ e ∈ p.edges, fixedCost G s e ≤ ENNReal.ofReal (Fintype.card V * t) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have h := hb u v (p.edges_subset_edgeSet he)
      cases s with
      | false => exact small_component G ht h.1
      | true => exact ENNReal.ofReal_le_ofReal (((h.2 rfl).2).trans (le_mul_of_one_le_left ht hn))
  refine (List.sum_le_sum (g := fun _ => ENNReal.ofReal (Fintype.card V * t)) hw).trans ?_
  rw [List.map_const', List.sum_replicate, Walk.length_edges, nsmul_eq_mul, sq, mul_assoc,
    ENNReal.ofReal_mul (q := Fintype.card V * t) (by positivity), ENNReal.ofReal_natCast]
  exact mul_le_mul' (Nat.cast_le.mpr hp.length_lt.le) le_rfl

private def crossGraph (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (d : ℝ)
    (B : WForest W) : SimpleGraph V where
  Adj x y := B.graph.Adj (q x) (q y) ∧ (light G d).Reachable x y ∧
    (s = true → (light G d).Adj x y ∧ G.w s(x,y) = H.w s(q x,q y))
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.1.symm, fun hs =>
    ⟨(h.2.2 hs).1.symm, by rw [Sym2.eq_swap, show s(q y,q x) = s(q x,q y) from Sym2.eq_swap]; exact (h.2.2 hs).2⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem can_cross (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (d : ℝ)
    (B : WForest W) (hdom : ∀ a b, H.dist a b ≤ B.dist a b)
    (hspan : s = true → B.IsSpanning H)
    (hsurj : Function.Surjective q)
    (hclose : ∀ x y, q x = q y → (light G d).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b))
    (a b : W) (he : B.graph.Adj a b) (hf : B.w s(a,b) ≠ ∞) :
    ∃ x y, q x = a ∧ q y = b ∧ (crossGraph G H q s d B).Adj x y := by
  by_cases hs : s = true
  · obtain ⟨x, y, hx, hy, hxy, hw⟩ := hlift a b ((hspan hs).1 he)
    subst a b
    exact ⟨x, y, rfl, rfl, he, hxy.reachable, fun _ => ⟨hxy, hw⟩⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  have hr := connected_fibers G H q d hclose hlift (u := x) (v := y)
    (((hdom _ _).trans (forest_edge B he)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  exact ⟨x, y, rfl, rfl, he, hr, fun h => (hs h).elim⟩

private theorem forest_step [Fintype V] [Nonempty V] [Fintype W]
    (G : WGraph V) (H : WGraph W) (q : V → W) (s : Bool) (t d : ℝ)
    (ht : 0 ≤ t) (htd : t ≤ d) (A : WForest V) (ha : FOk G s t A)
    (B : WForest W) (hdom : ∀ a b, H.dist a b ≤ B.dist a b)
    (hspan : s = true → B.IsSpanning H)
    (hsurj : Function.Surjective q)
    (heq : ∀ x y, q x = q y ↔ (light G t).Reachable x y)
    (hlift : ∀ a b, H.graph.Adj a b → ∃ x y, q x = a ∧ q y = b ∧
        (light G d).Adj x y ∧ G.w s(x,y) = H.w s(a,b)) :
    let n : ℝ := Fintype.card V
    let e₁ := ENNReal.ofReal (n * t)
    let e₂ := ENNReal.ofReal (n ^ 2 * t)
    ∃ T : WForest V, FOk G s d T ∧ (∀ x y, T.dist x y ≤ A.dist x y) ∧
      ∀ x y, T.dist x y ≤ B.dist (q x) (q y) +
        (Fintype.card W * (e₂ + (Fintype.card W * e₁ + e₁)) + e₂) := by
  classical
  intro n e₁ e₂
  let L := light G t
  let C := crossGraph G H q s d B
  have hle : L ≤ light G d := fun _ _ e => ⟨e.1, e.2.trans htd⟩
  have hclose := fun x y h => ((heq x y).mp h).mono hle
  obtain ⟨P, hAP, hPL, hp, hpR⟩ :=
    (A.graph ⊔ L).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_sup_left A.acyclic
  have ph : Allowed G s t P := by
    intro x y h
    rcases hPL h with e | e
    · exact ha.1 x y e
    exact ⟨e.reachable, fun _ => e⟩
  obtain ⟨J, hPJ, hJC, hJ, hreach⟩ :=
    (P ⊔ C).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic le_sup_left hp
  have hallow : Allowed G s d J := by
    intro x y h
    rcases hJC h with e | e
    · exact ⟨(ph _ _ e).1.mono hle, fun hs => hle ((ph _ _ e).2 hs)⟩
    exact ⟨e.2.1, fun hs => (e.2.2 hs).1⟩
  obtain ⟨T, hT, hgood⟩ := canonical G s d J hJ hallow
  have hPT : P ≤ T.graph := hT.symm ▸ hPJ
  have hcheap : ∀ x y, q x = q y → T.dist x y ≤ e₂ := by
    intro x y hxy
    refine internal_cost G s t ht P ph T hgood.2 hPT ?_
    rw [hpR]
    exact ((heq _ _).mp hxy).mono le_sup_right
  have hproject : ∀ x y, J.Adj x y → q x = q y ∨ C.Adj x y := by
    intro x y h
    exact (hJC h).imp_left fun e => (heq _ _).mpr (ph _ _ e).1
  refine ⟨T, hgood, ?_, ?_⟩
  · intro x y
    refine le_iInf fun p => iInf_le_of_le (p.mapLe (hAP.trans hPT)) ?_
    rw [Walk.edges_mapLe_eq_edges, hgood.2, ha.2]
  intro x y
  apply lift_cost B.graph B.w T.dist q _ _ (forest_triangle T) hcheap
  intro u b e hf
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀⟩ := can_cross G H q s d B hdom hspan hsurj hclose hlift _ _ e hf
  have hr : J.Reachable x₀ y₀ := by
    rw [hreach]
    exact (show (P ⊔ C).Adj x₀ y₀ from Or.inr hxy₀).reachable
  obtain ⟨z, w, hz, hw, hzw⟩ := bridge_lift J B.graph q
    (fun x y h => (hproject x y h).imp_right (fun e => e.1)) B.acyclic e hx₀ hy₀ hr
  have he : C.Adj z w := (hproject z w hzw).resolve_left (fun he => e.ne (hz.symm.trans (he.trans hw)))
  have hwgt : T.w s(z,w) ≤ B.w s(q z,q w) + (Fintype.card W * e₁ + e₁) := by
    rw [hgood.2]
    cases s with
    | true =>
      have hcost := (hspan rfl).2 _ (B.graph.mem_edgeSet.mpr he.1)
      simp only [fixedCost, if_true, (he.2.2 rfl).2, hcost]
      exact le_add_right le_rfl
    | false =>
      exact (original_lift G H q t d ht heq hlift z w).trans
        (add_le_add ((hdom _ _).trans (forest_edge B he.1)) le_rfl)
  rw [hz, hw] at hwgt
  have hcross := (forest_edge T (show T.graph.Adj z w by rw [hT]; exact hzw)).trans hwgt
  exact ⟨w, hw, (forest_triangle T u z w).trans
    ((add_le_add (hcheap _ _ hz.symm) hcross).trans_eq (by ac_rfl))⟩

end ForestLift

private theorem extra_cost {m n : ℕ} {t d α ε : ℝ}
    (hm : m ≤ n) (hn : (1 : ℝ) ≤ n) (ht : 0 ≤ t) (hd : 0 < d)
    (ha : 1 ≤ α) (he : 0 < ε) (hg : Gap n ε t d) :
    let e₁ := ENNReal.ofReal (n * t)
    let e₂ := ENNReal.ofReal ((n : ℝ) ^ 2 * t)
    ENNReal.ofReal (α * d) + (m * (e₂ + (m * e₁ + e₁)) + e₂) ≤
      ENNReal.ofReal ((1 + ε / 4) * α * d) := by
  intro e₁ e₂
  unfold e₁ e₂
  rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hn (by decide)
  have hp' : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ hn (by decide)
  unfold Gap at hg
  calc
    _ ≤ α * d + (n * ((n : ℝ) ^ 2 * t + (n * (n * t) + n * t)) + (n : ℝ) ^ 2 * t) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hp ht, mul_le_mul_of_nonneg_right hp' ht,
        hg, le_mul_of_one_le_left (mul_nonneg he.le hd.le) ha, mul_nonneg (pow_nonneg (zero_le_one.trans hn) 5) ht]

private theorem fupgrade {V : Type} [Fintype V] [Nonempty V] (G : WGraph V)
    (α ε : ℝ) (M : ℕ) (ramsey spanning : Bool) (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
          ∃ m ≤ M, ∃ F : Fin m → WForest W,
            IsForestCover H F ∧ ForestScaleLE H F Δ α ∧
            (ramsey = true → ForestRamseyScale H F Δ α) ∧
            (spanning = true → ∀ i, (F i).IsSpanning H)) :
    Upgrade G WForest.dist ramsey α ε M (FOk G spanning) := by
  classical
  intro t d ht hd hg A hA
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  let L := light G t
  let W := L.ConnectedComponent
  let q : V → W := L.connectedComponentMk
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨x, hx⟩ := a.nonempty_supp
    exact ⟨x, hx⟩
  let _ : Finite W := Finite.of_surjective q hq
  let _ := Fintype.ofFinite W
  have heq : ∀ x y, q x = q y ↔ L.Reachable x y := fun _ _ => SimpleGraph.ConnectedComponent.eq
  obtain ⟨H, hlift, hproj⟩ := contract G d q
  have hminor : WMinor H G := by
    refine ⟨fun a => a.supp, fun a => ⟨a.nonempty_supp, ?_⟩,
      L.pairwise_disjoint_supp_connectedComponent, ?_⟩
    · have hle : L.induce a.supp ≤ G.graph.induce a.supp := fun _ _ e => e.1
      exact a.maximal_connected_induce_supp.1.mono hle
    · intro a b h
      obtain ⟨x, y, hx, hy, he, hw⟩ := hlift a b h
      exact ⟨x, hx, y, hy, he.1, hw.symm⟩
  obtain ⟨m, hm, B, hdom, hp, hr, hs⟩ := scale d hd W H hminor
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨j, _⟩ := hp (q x) (q x) (by simp [graph_self])
  obtain ⟨f, hf⟩ := pad (Nat.zero_lt_of_lt j.isLt) hm
  choose T hgood hle hcost using fun i => forest_step G H q spanning t d ht (hg.le hn ht hd he')
    (A i) (hA i) (B (f i)) (hdom _) (fun h => hs h _) hq heq hlift
  have harg := projected_distance G H q d hd.le hproj
  have huse : ∀ i u v, (B (f i)).dist (q u) (q v) ≤ ENNReal.ofReal (α * d) →
      (T i).dist u v ≤ ENNReal.ofReal ((1 + ε / 4) * α * d) := by
    intro i u v h
    exact (hcost i u v).trans ((add_le_add h le_rfl).trans
      (extra_cost (Fintype.card_le_of_surjective q hq) hn ht hd ha he hg))
  refine ⟨T, hgood, ⟨?_, ?_⟩, fun i u v _ => hle i u v⟩
  · intro u v huv
    obtain ⟨j, hj⟩ := hp _ _ (harg u v huv)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, huse i u v hj⟩
  · intro h u
    obtain ⟨j, hj⟩ := hr h (q u)
    obtain ⟨i, rfl⟩ := hf j
    exact ⟨i, fun v hv => huse i u v (hj _ (harg u v hv))⟩

private theorem global_forest {V : Type} [Fintype V] (G : WGraph V)
    (α ε : ℝ) (M : ℕ) (ramsey spanning : Bool) (ha : 1 ≤ α) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : ∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
          ∃ m ≤ M, ∃ F : Fin m → WForest W,
            IsForestCover H F ∧ ForestScaleLE H F Δ α ∧
            (ramsey = true → ForestRamseyScale H F Δ α) ∧
            (spanning = true → ∀ i, (F i).IsSpanning H)) :
    ∃ m : ℕ, (m : ℝ) ≤ 90 * M * ε⁻¹ * logL (Fintype.card V) ∧
      ∃ F : Fin m → WForest V,
        IsForestCover G F ∧ ForestStretchLE G F ((1 + ε) * α) ∧
        (ramsey = true → ForestAlmostRamsey G F ((1 + ε) * α)) ∧
        (spanning = true → ∀ i, (F i).IsSpanning G) := by
  have hM : Nonempty V → 0 < M := by
    rintro ⟨x⟩
    obtain ⟨m, hm, B, _, hp, _⟩ := scale 1 one_pos V G (self_minor G)
    obtain ⟨i, _⟩ := hp x x (by simp [graph_self])
    exact (Nat.zero_lt_of_lt i.isLt).trans_le hm
  obtain ⟨base, _, hbase⟩ := canonical G spanning 0 ⊥ SimpleGraph.isAcyclic_bot (by
    intro x y h; exact (SimpleGraph.bot_adj x y |>.mp h).elim)
  obtain ⟨m, hm, F, hgood, hstr, hr⟩ := assemble G WForest.dist ramsey α ε M
    (FOk G spanning) (fun A => (∀ x y, G.dist x y ≤ A.dist x y) ∧ (spanning = true → A.IsSpanning G))
    base hbase (fun _ => fupgrade G α ε M ramsey spanning ha he he' scale)
    (forest_out G spanning) hM he he' ha (graph_sep G)
  exact ⟨m, hm, F, fun i => (hgood i).1, hstr, hr, fun h i => (hgood i).2 h⟩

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

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (G : WGraph V) (ε α : ℝ) (M : ℕ),
        0 < ε → ε ≤ 1 → 1 ≤ α →
        (∀ ramsey spanning : Bool,
          (∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
            ∃ m ≤ M, ∃ F : Fin m → WForest W,
              IsForestCover H F ∧ ForestScaleLE H F Δ α ∧
              (ramsey = true → ForestRamseyScale H F Δ α) ∧
              (spanning = true → ∀ i, (F i).IsSpanning H)) →
          ∃ m : ℕ, (m : ℝ) ≤ C * M * ε⁻¹ * logL (Fintype.card V) ∧
            ∃ F : Fin m → WForest V,
              IsForestCover G F ∧ ForestStretchLE G F ((1 + ε) * α) ∧
              (ramsey = true → ForestAlmostRamsey G F ((1 + ε) * α)) ∧
              (spanning = true → ∀ i, (F i).IsSpanning G)) ∧
        (∀ ramsey : Bool,
          (∀ Δ : ℝ, 0 < Δ → ∀ (W : Type) [Fintype W] (H : WGraph W), WMinor H G →
            ∃ m ≤ M, ∃ T : Fin m → HST W,
              IsHSTCover H T ∧ HSTScaleLE H T Δ α ∧
              (ramsey = true → HSTRamseyScale H T Δ α)) →
          ∃ m : ℕ, (m : ℝ) ≤ C * M * ε⁻¹ * logL (Fintype.card V) ∧
            ∃ T : Fin m → HST V,
              IsHSTCover G T ∧ HSTStretchLE G T ((1 + ε) * α) ∧
              (ramsey = true → HSTAlmostRamsey G T ((1 + ε) * α))) := by
  refine ⟨90, by norm_num, ?_⟩
  intro V _ G ε α M he he' ha
  constructor
  · intro ramsey spanning hall
    exact global_forest G α ε M ramsey spanning ha he he' hall
  · intro ramsey hall
    exact global_hst G α ε M ramsey ha he he' (fun d hd => hall d hd V G (self_minor G))
