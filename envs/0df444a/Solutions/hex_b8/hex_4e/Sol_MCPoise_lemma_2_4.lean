-- Prove2me | solution 1 for MCPoise.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:45:13.143956+00:00
-- url     : https://prove2.me/submissions/04fe8e32-8f4a-45a9-bb8e-98268337fe8f

import Mathlib
import Definitions.hex_a3.hex_39.Def_MCPoise_auxGraph
import Definitions.hex_40.hex_9c.Def_MCPoise_RouteState
import Definitions.hex_54.hex_ce.Def_MCPoise_IsSparseCut

open MCPoise

theorem MCP24_bip {k : ℕ} (lam : Fin k → Fin k → ℝ) (C : (auxGraph lam).Subgraph) {u v : AVert k}
    (h : C.Adj u v) :
    (∃ a c, u = Sum.inl a ∧ v = Sum.inr c) ∨ (∃ a c, u = Sum.inr c ∧ v = Sum.inl a) := by
  have h' := C.adj_sub h
  rcases u with a | c <;> rcases v with a' | c'
  · simp [auxGraph, auxRel] at h'
  · exact Or.inl ⟨a, c', rfl, rfl⟩
  · exact Or.inr ⟨a', c, rfl, rfl⟩
  · simp [auxGraph, auxRel] at h'

open scoped Classical in
theorem MCP24_copies_card {k : ℕ} (P : List (AVert k)) (i : Fin k) (hn : P.Nodup)
    (hh : P.head? = some (Sum.inl i)) :
    (Finset.univ.filter fun c : Copy k => Sum.inr c ∈ P).card ≤ (pEdges P).length := by
  classical
  have h1 : (Finset.univ.filter fun c : Copy k => Sum.inr c ∈ P).card
      ≤ (P.toFinset.erase (Sum.inl i)).card := by
    apply Finset.card_le_card_of_injOn (fun c => (Sum.inr c : AVert k))
    · intro c hc
      simp at hc ⊢
      exact hc
    · intro a _ b _ h; exact Sum.inr.inj h
  have hi : Sum.inl i ∈ P.toFinset := by
    rw [List.mem_toFinset]; exact List.mem_of_mem_head? (by rw [hh]; rfl)
  rw [Finset.card_erase_of_mem hi, List.toFinset_card_of_nodup hn] at h1
  have : (pEdges P).length = P.length - 1 := by simp [pEdges]
  omega

theorem MCP24_inv {k : ℕ} {A : SimpleGraph (AVert k)} (ρ : ℕ) (C : A.Subgraph) (i z : Fin k)
    (b : ℝ) (cap : Copy k → ℝ) (Q : List (List (AVert k) × ℝ)) (h : RouteState ρ C i z b cap Q) :
    (∀ c, 0 ≤ cap c) ∧ (∀ c, cap c ≤ (ρ : ℝ) ^ 3 * wt c) ∧
      ∑ c, ((ρ : ℝ) ^ 3 * wt c - cap c) ≤ (1 - b) * (ρ : ℝ) ^ 2 := by
  classical
  induction h with
  | init =>
    refine ⟨fun c => ?_, fun c => le_refl _, by simp⟩
    unfold wt; positivity
  | @step b cap Q P α hst hb hP hsh hlen hα ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hα0 : 0 ≤ α := by
      rcases hα.2.2 with h | ⟨c, _, h⟩
      · rw [h]; exact hb.le
      · rw [h]; exact h0 c
    refine ⟨fun c => ?_, fun c => ?_, ?_⟩
    · by_cases hc : Sum.inr c ∈ P
      · simp only [if_pos hc]; linarith [hα.2.1 c hc]
      · simp only [if_neg hc]; exact h0 c
    · by_cases hc : Sum.inr c ∈ P
      · simp only [if_pos hc]; linarith [h1 c]
      · simp only [if_neg hc]; exact h1 c
    · have hcard := MCP24_copies_card P _ hP.1 hP.2.2.1
      have hsum : ∑ c, ((ρ : ℝ) ^ 3 * wt c - (if Sum.inr c ∈ P then cap c - α else cap c))
          = ∑ c, ((ρ : ℝ) ^ 3 * wt c - cap c)
            + α * ((Finset.univ.filter fun c : Copy k => Sum.inr c ∈ P).card : ℝ) := by
        rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
      have hc2 : ((Finset.univ.filter fun c : Copy k => Sum.inr c ∈ P).card : ℝ) ≤ (ρ : ℝ) ^ 2 := by
        exact_mod_cast hcard.trans hlen
      beta_reduce
      rw [hsum]
      calc _ ≤ (1 - b) * (ρ : ℝ) ^ 2 + α * (ρ : ℝ) ^ 2 :=
            add_le_add h2 (mul_le_mul_of_nonneg_left hc2 hα0)
        _ = (1 - (b - α)) * (ρ : ℝ) ^ 2 := by ring

theorem MCP24_WU {k : ℕ} {A : SimpleGraph (AVert k)} (ρ : ℕ) (C : A.Subgraph) (i z : Fin k)
    (b : ℝ) (cap : Copy k → ℝ) (Q : List (List (AVert k) × ℝ)) (h : RouteState ρ C i z b cap Q)
    (hb : 0 < b) (hρ : 0 < ρ) :
    ∑ c : Copy k, (if cap c = 0 then wt c else 0) ≤ 1 / (ρ : ℝ) := by
  classical
  obtain ⟨h0, h1, h2⟩ := MCP24_inv ρ C i z b cap Q h
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρ3 : (0 : ℝ) < (ρ : ℝ) ^ 3 := by positivity
  have h3 : (ρ : ℝ) ^ 3 * ∑ c : Copy k, (if cap c = 0 then wt c else 0)
      ≤ ∑ c, ((ρ : ℝ) ^ 3 * wt c - cap c) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    split_ifs with hc
    · rw [hc]; simp
    · have := h1 c; simp only [mul_zero]; linarith
  have h4 : (1 - b) * (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith [sq_nonneg (ρ : ℝ)]
  have h5 : (1 : ℝ) / ρ = (ρ : ℝ) ^ 2 / (ρ : ℝ) ^ 3 := by field_simp
  rw [h5, le_div_iff₀ hρ3]
  linarith

theorem MCP24_walk_path {W : Type*} (H : SimpleGraph W) {u v : W} (w : H.Walk u v) :
    ∃ P : List W, IsPathIn H u v P ∧ (pEdges P).length ≤ w.length := by
  classical
  refine ⟨w.bypass.support, ⟨(w.bypass_isPath).support_nodup, w.bypass.isChain_adj_support, ?_, ?_⟩, ?_⟩
  · rw [List.head?_eq_some_head (w.bypass.support_ne_nil)]; simp
  · rw [List.getLast?_eq_some_getLast (w.bypass.support_ne_nil)]; simp
  · have h1 := w.length_bypass_le
    have h2 := w.bypass.length_support
    simp [pEdges]
    omega

theorem MCP24_disj {k : ℕ} {A : SimpleGraph (AVert k)} (C : A.Subgraph) (H : SimpleGraph (AVert k))
    (i z a : Fin k) (h n : ℕ)
    (hfail : ∀ P, IsPathIn H (Sum.inl i) (Sum.inl z) P → n < (pEdges P).length) (h4 : 4 * h ≤ n)
    (h1 : a ∈ ballZ C H i h) (h2 : a ∈ ballZ C H z h) : False := by
  obtain ⟨w1, hw1⟩ := h1.2.1.exists_walk_length_eq_dist
  obtain ⟨w2, hw2⟩ := h2.2.1.exists_walk_length_eq_dist
  obtain ⟨P, hP, hl⟩ := MCP24_walk_path H (w1.append w2.reverse)
  have h5 := hfail P hP
  simp at hl
  have h6 := h1.2.2
  have h7 := h2.2.2
  omega

theorem MCP24_step {k : ℕ} {A : SimpleGraph (AVert k)} (C : A.Subgraph) (H : SimpleGraph (AVert k))
    (z₀ a' a : Fin k) (v : AVert k) (h : ℕ) (ha' : a' ∈ ballZ C H z₀ h)
    (h1 : H.Adj (Sum.inl a') v) (h2 : H.Adj (Sum.inl a) v) (haC : Sum.inl a ∈ C.verts) :
    a ∈ ballZ C H z₀ (h + 1) := by
  obtain ⟨w, hw⟩ := ha'.2.1.exists_walk_length_eq_dist
  have hd := SimpleGraph.dist_le ((w.concat h1).concat h2.symm)
  refine ⟨haC, ⟨(w.concat h1).concat h2.symm⟩, ?_⟩
  simp at hd
  have := ha'.2.2
  omega

theorem MCP24_num (k ρ : ℕ) (hk : 1 ≤ k) (hρ : 128 * Real.logb 2 (2 * (k : ℝ)) ≤ ρ) :
    (k : ℝ) ≤ (1 + 1 / (ρ : ℝ)) ^ (ρ ^ 2 / 4 + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.logb 2 (2 * (k : ℝ)) = 1 + Real.logb 2 k := by
    rw [Real.logb_mul (by norm_num) hk'.ne']; simp
  have hl0 : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  rw [hlog] at hρ
  set m := ρ / 4 with hm
  have hm1 : (ρ : ℝ) < 4 * ((m : ℝ) + 1) := by
    have : ρ < 4 * (m + 1) := by omega
    exact_mod_cast this
  have hmk : Real.logb 2 k ≤ m := by nlinarith
  have h2m : (k : ℝ) ≤ 2 ^ m := by
    have : (2 : ℝ) ^ (Real.logb 2 k) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hmk
    rw [Real.rpow_logb (by norm_num) (by norm_num) hk', Real.rpow_natCast] at this
    exact this
  have hinv : (0 : ℝ) ≤ 1 / (ρ : ℝ) := by positivity
  have hρpos : (0 : ℝ) < ρ := by nlinarith
  have hb : (2 : ℝ) ≤ (1 + 1 / (ρ : ℝ)) ^ ρ := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (ρ : ℝ) by linarith) ρ
    have h1 : (ρ : ℝ) * (1 / (ρ : ℝ)) = 1 := by field_simp
    linarith
  have hexp : ρ * m ≤ ρ ^ 2 / 4 + 1 := by
    have : ρ * m ≤ ρ ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith [Nat.div_mul_le_self ρ 4]
    omega
  calc (k : ℝ) ≤ 2 ^ m := h2m
    _ ≤ ((1 + 1 / (ρ : ℝ)) ^ ρ) ^ m := pow_le_pow_left₀ (by norm_num) hb m
    _ = (1 + 1 / (ρ : ℝ)) ^ (ρ * m) := (pow_mul _ _ _).symm
    _ ≤ (1 + 1 / (ρ : ℝ)) ^ (ρ ^ 2 / 4 + 1) := pow_le_pow_right₀ (by linarith) hexp

theorem MCP24_growth (c : ℕ → ℕ) (k N : ℕ) (q : ℝ) (hq : 1 ≤ q) (h0 : 1 ≤ c 0) (hk : ∀ n, c n ≤ k)
    (hN : (k : ℝ) ≤ q ^ (N + 1)) : ∃ h ≤ N, (c (h + 1) : ℝ) ≤ q * c h := by
  by_contra hcon
  push Not at hcon
  have key : ∀ h, h ≤ N + 1 → q ^ h ≤ (c h : ℝ) := by
    intro h
    induction h with
    | zero => intro _; simpa using (by exact_mod_cast h0 : (1 : ℝ) ≤ c 0)
    | succ h ih =>
      intro hh
      have h1 := ih (by omega)
      have h2 := hcon h (by omega)
      have : q ^ (h + 1) = q * q ^ h := by ring
      rw [this]
      have : q * q ^ h ≤ q * c h := mul_le_mul_of_nonneg_left h1 (by linarith)
      linarith
  have h1 := key N (le_of_lt (Nat.lt_succ_self N))
  have h2 := hcon N (le_refl N)
  have h3 : (c (N + 1) : ℝ) ≤ k := by exact_mod_cast hk (N + 1)
  have : q ^ (N + 1) = q * q ^ N := by ring
  have : q * q ^ N ≤ q * c N := mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

theorem solution {k : ℕ} (lam : Fin k → Fin k → ℝ) (C : (auxGraph lam).Subgraph) (i z : Fin k) (ρ : ℕ)
    (b : ℝ) (cap : Copy k → ℝ) (Q : List (List (AVert k) × ℝ))
    (hw : ∀ a ∈ pairsOf C, wdeg C a ≤ 1)
    (hρ : 128 * Real.logb 2 (2 * (k : ℝ)) ≤ (ρ : ℝ))
    (hz : z ∈ pairsOf C) (hi : i ∈ pairsOf C) (hne : i ≠ z)
    (hst : RouteState ρ C i z b cap Q) (hb : 0 < b) (hfail : RouteFails ρ C i z cap) :
    ∃ S, IsSparseCut ρ C i z (zeroCap cap) S := by
  classical
  have hk : 1 ≤ k := i.pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hρpos : 0 < ρ := by
    have hlog : Real.logb 2 (2 * (k : ℝ)) = 1 + Real.logb 2 k := by
      rw [Real.logb_mul (by norm_num) hk'.ne']; simp
    have hl0 : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    rw [hlog] at hρ
    have : (0 : ℝ) < ρ := by nlinarith
    exact_mod_cast this
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρpos
  set H := avoid C (zeroCap cap) with hH
  set N := ρ ^ 2 / 4 with hNdef
  have h4N : 4 * N ≤ ρ ^ 2 := by omega
  have hWU := MCP24_WU ρ C i z b cap Q hst hb hρpos
  set WU := ∑ c : Copy k, (if cap c = 0 then wt c else 0) with hWUdef
  have hwt : ∀ c : Copy k, 0 ≤ wt c := fun c => by unfold wt; positivity
  have hWU0 : 0 ≤ WU := Finset.sum_nonneg (fun c _ => by split_ifs <;> simp [hwt])
  have hmemC : ∀ a : Fin k, a ∈ pairsOf C ↔ Sum.inl a ∈ C.verts := fun a => by simp [pairsOf]
  let Zf : Fin k → ℕ → Finset (Fin k) := fun z₀ h => Finset.univ.filter (fun a => a ∈ ballZ C H z₀ h)
  have hZf : ∀ z₀ h a, a ∈ Zf z₀ h ↔ a ∈ ballZ C H z₀ h := fun z₀ h a => by simp [Zf]
  have hsubC : ∀ z₀ h, Zf z₀ h ⊆ pairsOf C := fun z₀ h a ha =>
    (hmemC a).2 ((hZf z₀ h a).1 ha).1
  have hmono : ∀ z₀ h h', h ≤ h' → Zf z₀ h ⊆ Zf z₀ h' := by
    intro z₀ h h' hh a ha
    rw [hZf] at ha ⊢
    exact ⟨ha.1, ha.2.1, ha.2.2.trans (by omega)⟩
  have hself : ∀ z₀ ∈ pairsOf C, ∀ h, z₀ ∈ Zf z₀ h := by
    intro z₀ hz₀ h
    rw [hZf]
    exact ⟨(hmemC z₀).1 hz₀, SimpleGraph.Reachable.refl _, by simp⟩
  have hdis : ∀ h ≤ N, ∀ a, a ∈ Zf i h → a ∈ Zf z h → False := by
    intro h hh a h1 h2
    rw [hZf] at h1 h2
    exact MCP24_disj C H i z a h (ρ ^ 2) hfail (by omega) h1 h2
  have hinlU : ∀ a : Fin k, (Sum.inl a : AVert k) ∉ zeroCap cap := by
    intro a ha; obtain ⟨c, hc, _⟩ := ha; cases hc
  have key : ∀ z₀ o, (z₀ = i ∨ z₀ = z) → z₀ ∈ pairsOf C → o ∈ pairsOf C →
      (∀ h ≤ N, o ∉ Zf z₀ h) → 2 * (Zf z₀ N).card ≤ (pairsOf C).card →
      ∃ S, IsSparseCut ρ C i z (zeroCap cap) S := by
    intro z₀ o hz0 hz0C hoC hno hsmall
    obtain ⟨h, hhN, hgrow⟩ := MCP24_growth (fun h => (Zf z₀ h).card) k N (1 + 1 / (ρ : ℝ))
      (by have : (0 : ℝ) ≤ 1 / (ρ : ℝ) := by positivity
          linarith)
      (Finset.card_pos.2 ⟨z₀, hself z₀ hz0C 0⟩)
      (fun n => by simpa using Finset.card_le_univ (Zf z₀ n))
      (MCP24_num k ρ hk hρ)
    have hgrow' : ((Zf z₀ (h + 1)).card : ℝ) ≤ (1 + 1 / (ρ : ℝ)) * (Zf z₀ h).card := hgrow
    have hinl : ∀ a, Sum.inl a ∈ ballS C H z₀ h ↔ a ∈ Zf z₀ h := by
      intro a
      rw [hZf]
      constructor
      · rintro (⟨a', ha', he⟩ | ⟨a', ha', hadj⟩)
        · cases he; exact ha'
        · exfalso
          rcases MCP24_bip lam C hadj.1 with ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩
          · cases h2
          · cases h1
      · intro ha; exact Or.inl ⟨a, ha, rfl⟩
    have hinr : ∀ c, Sum.inr c ∈ ballS C H z₀ h ↔
        ∃ a' ∈ ballZ C H z₀ h, H.Adj (Sum.inl a') (Sum.inr c) := by
      intro c
      constructor
      · rintro (⟨a', ha', he⟩ | h')
        · cases he
        · exact h'
      · intro h'; exact Or.inr h'
    have hpin : pairsIn C (ballS C H z₀ h) = Zf z₀ h := by
      ext a
      simp only [pairsIn, Finset.mem_filter]
      rw [hinl]
      exact ⟨fun h' => h'.2, fun h' => ⟨hsubC _ _ h', h'⟩⟩
    refine ⟨ballS C H z₀ h, ⟨?_, ?_⟩, ?_, ?_, ?_, z₀, hz0, h, hhN, rfl⟩
    · rintro v (⟨a, ha, rfl⟩ | ⟨a, ha, hadj⟩)
      · exact ha.1
      · exact C.edge_vert hadj.1.symm
    · intro hrev
      exact hno h hhN ((hinl o).1 (hrev ((hmemC o).1 hoC)))
    · rw [hpin]; exact Finset.card_pos.2 ⟨z₀, hself z₀ hz0C h⟩
    · rw [hpin]; exact (Nat.mul_le_mul_left 2 (Finset.card_le_card (hmono z₀ h N hhN))).trans hsmall
    · rw [hpin]
      have hterm : ∀ a : Fin k,
          (∑ c : Copy k, if C.Adj (Sum.inl a) (Sum.inr c) ∧
              (Sum.inl a ∈ ballS C H z₀ h ↔ Sum.inr c ∉ ballS C H z₀ h) then wt c else 0)
          ≤ (if a ∈ Zf z₀ h then WU else 0) + (if a ∈ Zf z₀ (h + 1) \ Zf z₀ h then 1 else 0) := by
        intro a
        by_cases ha : a ∈ Zf z₀ h
        · have h2 : (0 : ℝ) ≤ (if a ∈ Zf z₀ (h + 1) \ Zf z₀ h then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          rw [if_pos ha]
          have h1 : (∑ c : Copy k, if C.Adj (Sum.inl a) (Sum.inr c) ∧
              (Sum.inl a ∈ ballS C H z₀ h ↔ Sum.inr c ∉ ballS C H z₀ h) then wt c else 0) ≤ WU := by
            rw [hWUdef]
            apply Finset.sum_le_sum
            intro c _
            by_cases hc0 : cap c = 0
            · rw [if_pos hc0]; split_ifs <;> simp [hwt]
            · rw [if_neg hc0]
              rw [if_neg]
              rintro ⟨hadj, hiff⟩
              have hnot := hiff.1 ((hinl a).2 ha)
              apply hnot
              rw [hinr]
              refine ⟨a, (hZf _ _ _).1 ha, hadj, hinlU a, ?_⟩
              rintro ⟨c', hc', hcap⟩
              cases hc'
              exact hc0 hcap
          linarith
        · rw [if_neg ha, zero_add]
          by_cases ha1 : a ∈ Zf z₀ (h + 1)
          · rw [if_pos (Finset.mem_sdiff.2 ⟨ha1, ha⟩)]
            refine le_trans ?_ (hw a (hsubC _ _ ha1))
            unfold wdeg
            apply Finset.sum_le_sum
            intro c _
            by_cases hadj : C.Adj (Sum.inl a) (Sum.inr c)
            · rw [if_pos hadj]; split_ifs <;> simp [hwt]
            · rw [if_neg hadj, if_neg (fun h' => hadj h'.1)]
          · rw [if_neg (fun h' => ha1 (Finset.mem_sdiff.1 h').1)]
            apply le_of_eq
            apply Finset.sum_eq_zero
            intro c _
            rw [if_neg]
            rintro ⟨hadj, hiff⟩
            have hcS : Sum.inr c ∈ ballS C H z₀ h := by
              by_contra hc
              exact ha ((hinl a).1 (hiff.2 hc))
            obtain ⟨a', ha', hadj'⟩ := (hinr c).1 hcS
            apply ha1
            rw [hZf]
            exact MCP24_step C H z₀ a' a (Sum.inr c) h ha' hadj' ⟨hadj, hinlU a, hadj'.2.2⟩
              (C.edge_vert hadj)
      have e1 : ∑ a : Fin k, (if a ∈ Zf z₀ h then WU else 0) = (Zf z₀ h).card * WU := by
        have h1 : (Finset.univ.filter fun a => a ∈ Zf z₀ h) = Zf z₀ h := by
          ext a; simp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h1]
      have e2 : ∑ a : Fin k, (if a ∈ Zf z₀ (h + 1) \ Zf z₀ h then (1 : ℝ) else 0)
          = ((Zf z₀ (h + 1)).card : ℝ) - (Zf z₀ h).card := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h1 : (Finset.univ.filter fun a => a ∈ Zf z₀ (h + 1) \ Zf z₀ h) = Zf z₀ (h + 1) \ Zf z₀ h := by
          ext a; simp
        rw [h1]
        have h2 := Finset.card_sdiff_add_card_eq_card (hmono z₀ h (h + 1) (Nat.le_succ h))
        have h3 : (((Zf z₀ (h + 1) \ Zf z₀ h).card + (Zf z₀ h).card : ℕ) : ℝ) = ((Zf z₀ (h + 1)).card : ℝ) := by
          exact_mod_cast h2
        push_cast at h3
        linarith
      have hcard0 : (0 : ℝ) ≤ (Zf z₀ h).card := Nat.cast_nonneg _
      calc wCut C (ballS C H z₀ h)
          ≤ ∑ a : Fin k, ((if a ∈ Zf z₀ h then WU else 0)
              + (if a ∈ Zf z₀ (h + 1) \ Zf z₀ h then (1 : ℝ) else 0)) := by
            unfold wCut
            exact Finset.sum_le_sum (fun a _ => hterm a)
        _ = (Zf z₀ h).card * WU + (((Zf z₀ (h + 1)).card : ℝ) - (Zf z₀ h).card) := by
            rw [Finset.sum_add_distrib, e1, e2]
        _ ≤ (Zf z₀ h).card * (1 / (ρ : ℝ)) + ((1 + 1 / (ρ : ℝ)) * (Zf z₀ h).card - (Zf z₀ h).card) := by
            have := mul_le_mul_of_nonneg_left hWU hcard0
            linarith
        _ = 2 / (ρ : ℝ) * ((Zf z₀ h).card : ℝ) := by ring
  have hpair : (Zf i N).card + (Zf z N).card ≤ (pairsOf C).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (hsubC _ _) (hsubC _ _))
    · rw [Finset.disjoint_left]
      intro a h1 h2
      exact hdis N (le_refl N) a h1 h2
  by_cases hcmp : (Zf i N).card ≤ (Zf z N).card
  · exact key i z (Or.inl rfl) hi hz
      (fun h hh hmem => hdis h hh z hmem (hself z hz h)) (by omega)
  · exact key z i (Or.inr rfl) hz hi
      (fun h hh hmem => hdis h hh i (hself i hi h) hmem) (by omega)
