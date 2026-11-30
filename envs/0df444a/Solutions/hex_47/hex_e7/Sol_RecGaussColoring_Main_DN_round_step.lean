-- Prove2me | solution 1 for RecGaussColoring.Main.DN.round_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:39:28.749065+00:00
-- url     : https://prove2.me/submissions/9b39a8d6-6389-4cd7-982a-4d3b67bb36bb

import Theorems.hex_9e.hex_5a.Thm_RecGaussColoring_Main_DN_coc_spec
import Theorems.hex_23.hex_0d.Thm_RecGaussColoring_Main_DN_mc_test_spec
import Theorems.hex_30.hex_e2.Thm_RecGaussColoring_Main_DN_distinct_nbrs
import Theorems.hex_1d.hex_93.Thm_RecGaussColoring_Main_DN_regularize_spec

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN7

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma mem_nbIn {Y : Finset (Fin I.n)} {v y : Fin I.n} :
    y ∈ nbIn I Y v ↔ y ∈ Y ∧ I.G.Adj v y := by
  simp [nbIn]

lemma mem_nbSetIn {Y X : Finset (Fin I.n)} {y : Fin I.n} :
    y ∈ nbSetIn I Y X ↔ y ∈ Y ∧ ∃ x ∈ X, I.G.Adj x y := by
  simp [nbSetIn]

lemma deg_mono {Y Y' : Finset (Fin I.n)} (h : Y ⊆ Y') (v : Fin I.n) : deg I Y v ≤ deg I Y' v := by
  unfold deg nbIn; exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma deg_le_card (Y : Finset (Fin I.n)) (v : Fin I.n) : deg I Y v ≤ Y.card := by
  unfold deg nbIn; exact Finset.card_filter_le _ _

lemma nbSetIn_mono_left {Y T Z : Finset (Fin I.n)} (h : Y ⊆ T) : nbSetIn I Y Z ⊆ nbSetIn I T Z := by
  unfold nbSetIn; exact Finset.filter_subset_filter _ h

lemma edgeCount_comm (S T : Finset (Fin I.n)) : edgeCount I S T = edgeCount I T S := by
  unfold edgeCount deg nbIn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro t _
  simp [I.G.adj_comm]

/-- Context of one outer round. -/
structure Ctx (I : Graph3) (P : Prm) (r0 : Fin I.n) (Sj Tj : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ) :
    Prop where
  rc : RoundCore I r0 Sj Tj δ Δ
  g : GlobalOK P I
  hδ : (2:ℝ) < δ
  hΔ : 24 * (P.psi I.n : ℝ) ≤ Δ

/-- Inner-loop invariant. -/
def Inv (I : Graph3) (P : Prm) (r0 : Fin I.n) (Sj Tj S T : Finset (Fin I.n)) : Prop :=
  S ⊆ Sj ∧ T ⊆ Tj ∧ (∀ s ∈ S, nbIn I Tj s ⊆ T) ∧
  (∀ u ∈ Tj, u ∉ T → (nbSetIn I T (nbIn I (nb I r0) u)).card < P.psi I.n) ∧
  (∀ s ∈ Sj, s ∉ S → deg I T s < P.psi I.n)

def Final (I : Graph3) (P : Prm) (r0 : Fin I.n) (Sj Tj : Finset (Fin I.n)) (δ : ℚ)
    (X Y : Finset (Fin I.n)) : Prop :=
  Inv I P r0 Sj Tj X Y ∧ X.Nonempty ∧ (δ:ℝ) / 4 ≤ (X.card : ℝ) ∧
    (edgeCount I X Y : ℚ) < δ * Y.card / 2

lemma cut_inv {P : Prm} {r0 : Fin I.n} {Sj Tj S T X Y : Finset (Fin I.n)} {t : Fin I.n}
    (hinv : Inv I P r0 Sj Tj S T) (hcut : cutOrColor I P r0 S T t = CCRes.cut X Y) :
    Inv I P r0 Sj Tj X Y ∧ nbIn I S t ⊆ X ∧ X ⊆ S ∧ ¬ S ⊆ X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (coc_spec P I r0 S T t).2.1 X Y hcut
  obtain ⟨i1, i2, i3, i4, i5⟩ := hinv
  refine ⟨⟨h2.trans i1, h4.trans i2, ?_, ?_, ?_⟩, h1, h2, h3⟩
  · intro x hx y hy
    have hyT := i3 x (h2 hx) hy
    rw [mem_nbIn] at hy
    exact h5 (mem_nbSetIn.2 ⟨hyT, x, hx, hy.2⟩)
  · intro u hu huY
    by_cases huT : u ∈ T
    · exact h7 u huT huY
    · exact lt_of_le_of_lt (Finset.card_le_card (nbSetIn_mono_left h4)) (i4 u hu huT)
  · intro s hs hsX
    by_cases hsS : s ∈ S
    · exact h6 s hsS hsX
    · exact lt_of_le_of_lt (deg_mono h4 s) (i5 s hs hsS)

lemma card_ge_Delta {P : Prm} {r0 : Fin I.n} {Sj Tj X Y : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) (hinv : Inv I P r0 Sj Tj X Y) {x : Fin I.n} (hx : x ∈ X) :
    Δ ≤ (Y.card : ℝ) := by
  have h1 := hc.rc.2.2.2.2.1 x (hinv.1 hx)
  have h2 : deg I Tj x ≤ Y.card := Finset.card_le_card (hinv.2.2.1 x hx)
  exact h1.trans (by exact_mod_cast h2)

lemma good_of_cut {P : Prm} {r0 : Fin I.n} {Sj Tj X Y : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) (hinv : Inv I P r0 Sj Tj X Y) (hX : X.Nonempty)
    (he : ¬ (edgeCount I X Y : ℚ) < δ * Y.card / 2) :
    2 ≤ X.card ∧ P.psi I.n ≤ (highDeg I δ X Y).card := by
  obtain ⟨x, hx⟩ := hX
  have hY := card_ge_Delta hc hinv hx
  have hΨ1 : (1:ℝ) ≤ P.psi I.n := by exact_mod_cast hc.g.1
  have hΔ := hc.hΔ
  have hδ := hc.hδ
  have he' : (δ:ℝ) * Y.card / 2 ≤ (edgeCount I X Y : ℝ) := by
    have := le_of_not_gt he
    exact_mod_cast this
  constructor
  · by_contra h
    push Not at h
    have h1 : edgeCount I X Y ≤ Y.card := by
      unfold edgeCount
      calc ∑ t ∈ Y, deg I X t ≤ ∑ t ∈ Y, 1 :=
            Finset.sum_le_sum fun t _ => (deg_le_card X t).trans (by omega)
        _ = Y.card := by simp
    have h1' : (edgeCount I X Y : ℝ) ≤ Y.card := by exact_mod_cast h1
    nlinarith
  · set U := highDeg I δ X Y with hU
    have hUY : U ⊆ Y := Finset.filter_subset _ _
    have hsum : (edgeCount I X Y : ℝ) ≤ 6 * δ * U.card + δ / 4 * Y.card := by
      unfold edgeCount
      push_cast
      rw [← Finset.sum_sdiff hUY]
      have hA : ∑ t ∈ U, (deg I X t : ℝ) ≤ U.card * (6 * δ) := by
        have := Finset.sum_le_card_nsmul U (fun t => (deg I X t : ℝ)) (6 * δ) (by
          intro t ht
          have htT : t ∈ Tj := hinv.2.1 (hUY ht)
          have h1 := (hc.rc.2.2.2.2.2 t htT).2
          have h2 : (deg I X t : ℝ) ≤ deg I Sj t := by exact_mod_cast deg_mono hinv.1 t
          linarith)
        simpa using this
      have hB : ∑ t ∈ Y \ U, (deg I X t : ℝ) ≤ (Y \ U).card * (δ / 4) := by
        have := Finset.sum_le_card_nsmul (Y \ U) (fun t => (deg I X t : ℝ)) (δ / 4) (by
          intro t ht
          rw [Finset.mem_sdiff] at ht
          have : ¬ ((δ / 4 : ℚ) ≤ (deg I X t : ℚ)) := by
            intro h; exact ht.2 (by rw [hU]; unfold highDeg; exact Finset.mem_filter.2 ⟨ht.1, h⟩)
          push Not at this
          have : ((deg I X t : ℚ) : ℝ) < ((δ / 4 : ℚ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith)
        simpa using this
      have hC : ((Y \ U).card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have hδ0 : (0:ℝ) ≤ δ / 4 := by linarith
      nlinarith
    have : (Y.card : ℝ) ≤ 24 * U.card := by nlinarith
    have : (P.psi I.n : ℝ) ≤ U.card := by nlinarith
    exact_mod_cast this

end RecGaussColoring.Main.DN7

namespace RecGaussColoring.Main.DN7

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma scanU_some {P : Prm} {r0 : Fin I.n} {S T : Finset (Fin I.n)} :
    ∀ {l : List (Fin I.n)} {r : CCRes I}, scanU I P r0 S T l = some r →
      ∃ t ∈ l, cutOrColor I P r0 S T t = r ∧ r ≠ CCRes.mono
  | [], r, h => by simp [scanU] at h
  | t :: ts, r, h => by
    unfold scanU at h
    rcases hc : cutOrColor I P r0 S T t with out | _ | ⟨X, Y⟩ | _ <;> rw [hc] at h
    · obtain rfl := Option.some.inj h
      exact ⟨t, by simp, hc, by simp⟩
    · obtain ⟨t', ht', h1, h2⟩ := scanU_some h
      exact ⟨t', List.mem_cons_of_mem _ ht', h1, h2⟩
    · obtain rfl := Option.some.inj h
      exact ⟨t, by simp, hc, by simp⟩
    · obtain rfl := Option.some.inj h
      exact ⟨t, by simp, hc, by simp⟩

lemma innerStep_spec {P : Prm} {r0 : Fin I.n} {Sj Tj S T : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) (hinv : Inv I P r0 Sj Tj S T) (hS2 : 2 ≤ S.card)
    (hU : P.psi I.n ≤ (highDeg I δ S T).card) :
    (∃ out, innerStep I P r0 δ S T = InStep.done (InRes.prog out)) ∨
    (∃ X Y, innerStep I P r0 δ S T = InStep.done (InRes.cut X Y) ∧ Final I P r0 Sj Tj δ X Y) ∨
    (∃ X Y, innerStep I P r0 δ S T = InStep.cont X Y ∧ Inv I P r0 Sj Tj X Y ∧ 2 ≤ X.card ∧
      P.psi I.n ≤ (highDeg I δ X Y).card ∧ X.card < S.card) := by
  unfold innerStep
  rw [if_neg (by omega), if_neg (by omega)]
  have hmcs := mc_test_spec P I (highDeg I δ S T)
  rcases hmc : mcTest I P (highDeg I δ S T) with out | _ | _
  · left; exact ⟨out, rfl⟩
  · rcases hsc : scanU I P r0 S T
        ((List.finRange I.n).filter fun x => decide (x ∈ highDeg I δ S T)) with _ | r
    · left
      refine ⟨monoPair I S, ?_⟩
      simp only []
      rw [if_pos (hinv.1.trans hc.rc.1)]
    · obtain ⟨t, ht, hrt, hrm⟩ := scanU_some hsc
      have htU : t ∈ highDeg I δ S T := by simpa using ht
      rcases r with out | _ | ⟨X, Y⟩ | _
      · left; exact ⟨out, rfl⟩
      · exact absurd rfl hrm
      · obtain ⟨hinv', hsub, hXS, hSX⟩ := cut_inv hinv hrt
        have htd : (δ / 4 : ℚ) ≤ (deg I S t : ℚ) := (Finset.mem_filter.1 htU).2
        have hXc : (δ:ℝ) / 4 ≤ (X.card : ℝ) := by
          have h1 : ((δ / 4 : ℚ) : ℝ) ≤ ((deg I S t : ℚ) : ℝ) := by exact_mod_cast htd
          push_cast at h1
          have h2 : deg I S t ≤ X.card := Finset.card_le_card hsub
          have h2' : (deg I S t : ℝ) ≤ X.card := by exact_mod_cast h2
          linarith
        have hXne : X.Nonempty := by
          rw [← Finset.card_pos]
          have : (0:ℝ) < X.card := by linarith [hc.hδ]
          exact_mod_cast this
        by_cases he : (edgeCount I X Y : ℚ) < δ * Y.card / 2
        · right; left
          exact ⟨X, Y, by simp only []; rw [if_pos he], hinv', hXne, hXc, he⟩
        · right; right
          obtain ⟨h2, hU'⟩ := good_of_cut hc hinv' hXne he
          refine ⟨X, Y, by simp only []; rw [if_neg he], hinv', h2, hU', ?_⟩
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hXS, fun h => hSX (h ▸ le_refl _)⟩)
      · exact absurd hrt ((coc_spec P I r0 S T t).2.2 hc.g.1 hc.g.2.1)
  · exact absurd hmc (hmcs.2.2 hU hc.g.1 hc.g.2.1)

lemma innerLoop_spec {P : Prm} {r0 : Fin I.n} {Sj Tj : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) :
    ∀ (f : ℕ) (S T : Finset (Fin I.n)), Inv I P r0 Sj Tj S T → 2 ≤ S.card →
      P.psi I.n ≤ (highDeg I δ S T).card → S.card < f →
      (∃ out, innerLoop I P r0 δ f S T = InRes.prog out) ∨
      ∃ X Y, innerLoop I P r0 δ f S T = InRes.cut X Y ∧ Final I P r0 Sj Tj δ X Y
  | 0, S, T, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, S, T, hinv, h2, hU, hf => by
    unfold innerLoop
    rcases innerStep_spec hc hinv h2 hU with ⟨out, h⟩ | ⟨X, Y, h, hF⟩ |
        ⟨X, Y, h, hi, h2', hU', hlt⟩
    · rw [h]; left; exact ⟨out, rfl⟩
    · rw [h]; right; exact ⟨X, Y, rfl, hF⟩
    · rw [h]; exact innerLoop_spec hc f X Y hi h2' hU' (by omega)

end RecGaussColoring.Main.DN7

namespace RecGaussColoring.Main.DN7

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma foldl_best (g : Fin I.n → Finset (Fin I.n) × Finset (Fin I.n)) :
    ∀ (l : List (Fin I.n)) (b : Finset (Fin I.n) × Finset (Fin I.n)),
      (l.foldl (fun best u => if (g u).2.card < best.2.card then g u else best) b = b ∨
        ∃ u ∈ l, l.foldl (fun best u => if (g u).2.card < best.2.card then g u else best) b = g u) ∧
      (l.foldl (fun best u => if (g u).2.card < best.2.card then g u else best) b).2.card
        ≤ b.2.card ∧
      ∀ u ∈ l, (l.foldl (fun best u => if (g u).2.card < best.2.card then g u else best) b).2.card
        ≤ (g u).2.card
  | [], b => by simp
  | u :: l, b => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_best g l (if (g u).2.card < b.2.card then g u else b)
    have hb'1 : (if (g u).2.card < b.2.card then g u else b) = b ∨
        (if (g u).2.card < b.2.card then g u else b) = g u := by split_ifs <;> simp
    have hb'2 : (if (g u).2.card < b.2.card then g u else b).2.card ≤ b.2.card := by
      split_ifs <;> omega
    have hb'3 : (if (g u).2.card < b.2.card then g u else b).2.card ≤ (g u).2.card := by
      split_ifs <;> omega
    refine ⟨?_, h2.trans hb'2, ?_⟩
    · rcases h1 with h | ⟨v, hv, h⟩
      · rcases hb'1 with h' | h'
        · left; rw [h, h']
        · right; exact ⟨u, by simp, h.trans h'⟩
      · right; exact ⟨v, List.mem_cons_of_mem _ hv, h⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h2.trans hb'3
      · exact h3 v hv

lemma roundCut_spec (δ : ℚ) (Sj Tj X Y : Finset (Fin I.n)) :
    (roundCut I δ Sj Tj X Y = (X, Y) ∨ ∃ u ∈ Y, δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ) ∧
        roundCut I δ Sj Tj X Y = sideCut I Sj Tj X Y u) ∧
    (roundCut I δ Sj Tj X Y).2.card ≤ Y.card ∧
    ∀ u ∈ Y, δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ) →
      (roundCut I δ Sj Tj X Y).2.card ≤ (sideCut I Sj Tj X Y u).2.card := by
  obtain ⟨h1, h2, h3⟩ := foldl_best (sideCut I Sj Tj X Y)
    ((List.finRange I.n).filter fun u => decide (u ∈ Y ∧ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ)))
    (X, Y)
  refine ⟨?_, h2, ?_⟩
  · rcases h1 with h | ⟨u, hu, h⟩
    · left; exact h
    · right
      simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hu
      exact ⟨u, hu.1, hu.2, h⟩
  · intro u hu hd
    exact h3 u (by simp [hu, hd])

/-- Lemmas 12–14 of KTY24 (constant 6): the chosen cut has `|Y*|² ≤ 36 Ψ |Tj|`. -/
lemma final_sq {P : Prm} {r0 : Fin I.n} {Sj Tj X Y : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) (hF : Final I P r0 Sj Tj δ X Y) :
    ((roundCut I δ Sj Tj X Y).2.card : ℝ) ^ 2 ≤ 36 * (P.psi I.n : ℝ) * Tj.card := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, hXne, hXc, he⟩ := hF
  obtain ⟨_, hC2, hC3⟩ := roundCut_spec δ Sj Tj X Y
  set Yst := (roundCut I δ Sj Tj X Y).2.card with hYst
  set Ypp := Y.filter (fun u => δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ)) with hYpp
  have hδ := hc.hδ
  have hδ0 : (0:ℝ) < δ := by linarith
  -- Step a
  have hsa : (δ:ℝ) * Y.card / 2 ≤ ∑ y ∈ Y, ((nbIn I Sj y \ X).card : ℝ) := by
    have h1 : ∀ y ∈ Y, (δ:ℝ) ≤ ((nbIn I Sj y \ X).card : ℝ) + deg I X y := by
      intro y hy
      have hyT := i2 hy
      have h0 := (hc.rc.2.2.2.2.2 y hyT).1
      have hsub : nbIn I Sj y ⊆ (nbIn I Sj y \ X) ∪ nbIn I X y := by
        intro x hx
        by_cases hxX : x ∈ X
        · apply Finset.mem_union_right; rw [mem_nbIn] at hx ⊢; exact ⟨hxX, hx.2⟩
        · apply Finset.mem_union_left; exact Finset.mem_sdiff.2 ⟨hx, hxX⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h' : (deg I Sj y : ℝ) ≤ ((nbIn I Sj y \ X).card : ℝ) + deg I X y := by
        unfold deg; exact_mod_cast this
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at h2
    simp only [Finset.sum_const, nsmul_eq_mul] at h2
    have he' : (edgeCount I X Y : ℝ) < δ * Y.card / 2 := by exact_mod_cast he
    have hE : (edgeCount I X Y : ℝ) = ∑ y ∈ Y, (deg I X y : ℝ) := by unfold edgeCount; push_cast; rfl
    linarith
  -- Step b
  have hsb : (Y.card : ℝ) ≤ 36 * Ypp.card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Y
      (fun u => δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ)) (fun y => ((nbIn I Sj y \ X).card : ℝ))
    have hA : ∑ y ∈ Ypp, ((nbIn I Sj y \ X).card : ℝ) ≤ Ypp.card * (6 * δ) := by
      have := Finset.sum_le_card_nsmul Ypp (fun y => ((nbIn I Sj y \ X).card : ℝ)) (6 * δ) (by
        intro y hy
        have hyT := i2 (Finset.mem_filter.1 hy).1
        have h1 := (hc.rc.2.2.2.2.2 y hyT).2
        have h2 : ((nbIn I Sj y \ X).card : ℝ) ≤ deg I Sj y := by
          unfold deg; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        linarith)
      simpa using this
    have hB : ∑ y ∈ Y.filter (fun u => ¬ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ)),
        ((nbIn I Sj y \ X).card : ℝ) ≤
        (Y.filter (fun u => ¬ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ))).card * (δ / 3) := by
      have := Finset.sum_le_card_nsmul (Y.filter (fun u => ¬ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ)))
        (fun y => ((nbIn I Sj y \ X).card : ℝ)) (δ / 3) (by
        intro y hy
        have h := (Finset.mem_filter.1 hy).2
        push Not at h
        have : (((nbIn I Sj y \ X).card : ℚ) : ℝ) < ((δ / 3 : ℚ) : ℝ) := by exact_mod_cast h
        push_cast at this
        linarith)
      simpa using this
    have hcardB : ((Y.filter (fun u => ¬ δ / 3 ≤ ((nbIn I Sj u \ X).card : ℚ))).card : ℝ) ≤ Y.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hδ3 : (0:ℝ) ≤ δ / 3 := by linarith
    have : (δ:ℝ) * Y.card / 6 ≤ 6 * δ * Ypp.card := by nlinarith
    nlinarith
  -- Step c
  have hsc : ∑ y ∈ Ypp, (sideCut I Sj Tj X Y y).2.card ≤ (Tj \ Y).card * P.psi I.n := by
    let R : Fin I.n → Fin I.n → Prop := fun y u => ∃ x ∈ Sj, I.G.Adj y x ∧ I.G.Adj x u
    have h1 : ∀ y ∈ Ypp, (sideCut I Sj Tj X Y y).2.card ≤ ((Tj \ Y).filter (R y)).card := by
      intro y _
      apply Finset.card_le_card
      intro u hu
      unfold sideCut at hu
      simp only [Finset.mem_sdiff] at hu
      obtain ⟨hu1, huY⟩ := hu
      rw [mem_nbSetIn] at hu1
      obtain ⟨huT, x, hx, hxu⟩ := hu1
      rw [Finset.mem_sdiff, mem_nbIn] at hx
      exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huT, huY⟩, x, hx.1.1, hx.1.2, hxu⟩
    have h2 : ∑ y ∈ Ypp, ((Tj \ Y).filter (R y)).card ≤ ∑ y ∈ Y, ((Tj \ Y).filter (R y)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : ∑ y ∈ Y, ((Tj \ Y).filter (R y)).card =
        ∑ u ∈ Tj \ Y, (Y.filter (fun y => R y u)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h4 : ∀ u ∈ Tj \ Y, (Y.filter (fun y => R y u)).card ≤ P.psi I.n := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      refine le_of_lt (lt_of_le_of_lt (Finset.card_le_card ?_) (i4 u hu.1 hu.2))
      intro y hy
      obtain ⟨hyY, x, hxS, hyx, hxu⟩ := Finset.mem_filter.1 hy
      rw [mem_nbSetIn]
      refine ⟨hyY, x, ?_, hyx.symm⟩
      rw [mem_nbIn]
      refine ⟨?_, hxu.symm⟩
      have := hc.rc.1 hxS
      unfold nb; rw [mem_nbIn]; exact ⟨Finset.mem_univ _, (mem_nbIn.1 (by unfold nb at this; exact this)).2⟩
    calc ∑ y ∈ Ypp, (sideCut I Sj Tj X Y y).2.card
        ≤ ∑ y ∈ Ypp, ((Tj \ Y).filter (R y)).card := Finset.sum_le_sum h1
      _ ≤ ∑ y ∈ Y, ((Tj \ Y).filter (R y)).card := h2
      _ = ∑ u ∈ Tj \ Y, (Y.filter (fun y => R y u)).card := h3
      _ ≤ ∑ u ∈ Tj \ Y, P.psi I.n := Finset.sum_le_sum h4
      _ = (Tj \ Y).card * P.psi I.n := by simp
  -- Step d
  have hsd : Ypp.card * Yst ≤ ∑ y ∈ Ypp, (sideCut I Sj Tj X Y y).2.card := by
    have := Finset.card_nsmul_le_sum Ypp (fun y => (sideCut I Sj Tj X Y y).2.card) Yst (by
      intro y hy
      obtain ⟨hyY, hyd⟩ := Finset.mem_filter.1 hy
      exact hC3 y hyY hyd)
    simpa using this
  have hTY : (Tj \ Y).card ≤ Tj.card := Finset.card_le_card Finset.sdiff_subset
  have hfin : Ypp.card * Yst ≤ Tj.card * P.psi I.n :=
    hsd.trans (hsc.trans (Nat.mul_le_mul_right _ hTY))
  have hfin' : (Ypp.card : ℝ) * Yst ≤ Tj.card * P.psi I.n := by exact_mod_cast hfin
  have hYY : (Yst : ℝ) ≤ Y.card := by exact_mod_cast hC2
  have hY0 : (0:ℝ) ≤ Yst := by positivity
  nlinarith

end RecGaussColoring.Main.DN7

namespace RecGaussColoring.Main.DN7

open RecGaussColoring.Main RecGaussColoring.Main.DN

variable {I : Graph3}

lemma cut_props {P : Prm} {r0 : Fin I.n} {Sj Tj X Y : Finset (Fin I.n)} {δ : ℚ} {Δ : ℝ}
    (hc : Ctx I P r0 Sj Tj δ Δ) (hF : Final I P r0 Sj Tj δ X Y) :
    (roundCut I δ Sj Tj X Y).1 ⊆ Sj ∧ (roundCut I δ Sj Tj X Y).1.Nonempty ∧
    (δ:ℝ) / 4 ≤ ((roundCut I δ Sj Tj X Y).1.card : ℝ) ∧
    ∀ x ∈ (roundCut I δ Sj Tj X Y).1, Δ / 2 ≤ (deg I (roundCut I δ Sj Tj X Y).2 x : ℝ) := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, hXne, hXc, he⟩ := hF
  obtain ⟨hC1, _, _⟩ := roundCut_spec δ Sj Tj X Y
  have hΔ := hc.hΔ
  have hΨ0 : (0:ℝ) ≤ P.psi I.n := by positivity
  have hδ := hc.hδ
  rcases hC1 with h | ⟨u, hu, hud, h⟩
  · rw [h]
    refine ⟨i1, hXne, hXc, ?_⟩
    intro x hx
    have h1 := hc.rc.2.2.2.2.1 x (i1 hx)
    have h2 : deg I Tj x ≤ deg I Y x := by
      apply Finset.card_le_card; intro y hy
      have := i3 x hx hy
      rw [mem_nbIn] at hy ⊢; exact ⟨this, hy.2⟩
    have h2' : (deg I Tj x : ℝ) ≤ deg I Y x := by exact_mod_cast h2
    linarith
  · rw [h]
    have hud' : (δ:ℝ) / 3 ≤ ((nbIn I Sj u \ X).card : ℝ) := by
      have : ((δ / 3 : ℚ) : ℝ) ≤ (((nbIn I Sj u \ X).card : ℚ) : ℝ) := by exact_mod_cast hud
      push_cast at this; exact this
    unfold sideCut
    refine ⟨fun x hx => (mem_nbIn.1 (Finset.mem_sdiff.1 hx).1).1, ?_, by dsimp only; linarith, ?_⟩
    · dsimp only
      rw [← Finset.card_pos]
      have : (0:ℝ) < ((nbIn I Sj u \ X).card : ℝ) := by linarith
      exact_mod_cast this
    · intro x hx
      dsimp only at hx ⊢
      have hxS : x ∈ Sj := (mem_nbIn.1 (Finset.mem_sdiff.1 hx).1).1
      have hxX : x ∉ X := (Finset.mem_sdiff.1 hx).2
      have h1 := hc.rc.2.2.2.2.1 x hxS
      have h2 := i5 x hxS hxX
      have hsub : nbIn I Tj x ⊆ nbIn I Y x ∪
          nbIn I (nbSetIn I Tj (nbIn I Sj u \ X) \ Y) x := by
        intro w hw
        rw [mem_nbIn] at hw
        by_cases hwY : w ∈ Y
        · apply Finset.mem_union_left; rw [mem_nbIn]; exact ⟨hwY, hw.2⟩
        · apply Finset.mem_union_right; rw [mem_nbIn]
          refine ⟨Finset.mem_sdiff.2 ⟨mem_nbSetIn.2 ⟨hw.1, x, hx, hw.2⟩, hwY⟩, hw.2⟩
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h3' : (deg I Tj x : ℝ) ≤ deg I Y x +
          deg I (nbSetIn I Tj (nbIn I Sj u \ X) \ Y) x := by
        unfold deg; exact_mod_cast h3
      have h2' : (deg I Y x : ℝ) < P.psi I.n := by exact_mod_cast h2
      linarith

lemma asymp (ζ : ℝ) (hζ : 0 < ζ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ n ∧ 384 ≤ (n:ℝ) ^ ζ ∧ 24 * (Real.logb (4/3) n + 2) ≤ (n:ℝ) ^ ζ := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ ζ) Filter.atTop Filter.atTop := tendsto_rpow_atTop hζ
  have hl : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have h2 := (isLittleO_log_rpow_atTop hζ).bound (show 0 < Real.log (4/3) / 48 by positivity)
  have h3 : ∀ᶠ x : ℝ in Filter.atTop,
      1 ≤ x ∧ 384 ≤ x ^ ζ ∧ 24 * (Real.logb (4/3) x + 2) ≤ x ^ ζ := by
    filter_upwards [h2, h1.eventually_ge_atTop 384, Filter.eventually_ge_atTop 1] with
      x hx hx384 hx1
    refine ⟨hx1, hx384, ?_⟩
    have hxz : 0 ≤ x ^ ζ := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg hxz] at hx
    rw [← Real.log_div_log]
    have : Real.log x / Real.log (4/3) ≤ x ^ ζ / 48 := by
      rw [div_le_iff₀ hl]
      calc Real.log x ≤ Real.log (4/3) / 48 * x ^ ζ := hx
        _ = x ^ ζ / 48 * Real.log (4/3) := by ring
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h3)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a, b, c⟩ := hN n hn
  exact ⟨by exact_mod_cast a, b, c⟩

lemma reg_bounds {P : Prm} {r0 : Fin I.n} {Sj Tj X' Y' : Finset (Fin I.n)} {δ : ℚ} {Δ N : ℝ}
    (hg : GlobalOK P I) (hrc : RoundCore I r0 Sj Tj δ Δ) (hn1 : 1 ≤ I.n)
    (hN384 : 384 ≤ N) (hNlog : 24 * (Real.logb (4/3) I.n + 2) ≤ N)
    (hΔpos : 0 < Δ) (hδΨ : 2 * Δ ≤ (δ:ℝ) * P.psi I.n) (hδ2 : (2:ℝ) < δ)
    (hX'S : X' ⊆ Sj) (hX'ne : X'.Nonempty) (hX'c : (δ:ℝ) / 4 ≤ (X'.card : ℝ))
    (hX'deg : ∀ x ∈ X', Δ / 2 ≤ (deg I Y' x : ℝ))
    (hsq : (Y'.card : ℝ) ^ 2 ≤ 36 * (P.psi I.n : ℝ) * Tj.card) :
    RoundCore I r0 (regularize I X' Y').1 (regularize I X' Y').2.1 (regularize I X' Y').2.2
        (Δ * N⁻¹) ∧
      ((regularize I X' Y').2.1.card : ℝ) ≤ 10 * Real.sqrt ((P.psi I.n : ℝ) * Tj.card) ∧
      Δ * (δ : ℝ) * N⁻¹ ≤ ((regularize I X' Y').2.2 : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * Tj.card) ∧
      Δ ^ 2 ≤ 100 * (P.psi I.n : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * Tj.card) := by
  have hΨ1 : (1:ℝ) ≤ P.psi I.n := by exact_mod_cast hg.1
  set Ψ : ℝ := (P.psi I.n : ℝ) with hΨ
  have hNpos : 0 < N := by linarith
  have hXc0 : (0:ℝ) < X'.card := by exact_mod_cast Finset.card_pos.2 hX'ne
  have hsumX : (X'.card : ℝ) * (Δ / 2) ≤ ∑ x ∈ X', (deg I Y' x : ℝ) := by
    have := Finset.card_nsmul_le_sum X' (fun x => (deg I Y' x : ℝ)) (Δ / 2) hX'deg
    simpa using this
  have hE : (X'.card : ℝ) * (Δ / 2) ≤ (edgeCount I X' Y' : ℝ) := by
    rw [edgeCount_comm]; unfold edgeCount; push_cast; exact hsumX
  have hEpos : 0 < edgeCount I X' Y' := by
    have : (0:ℝ) < edgeCount I X' Y' := lt_of_lt_of_le (by positivity) hE
    exact_mod_cast this
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := regularize_spec I X' Y' hEpos
  have hcn : ∀ u v : Fin I.n, u ≠ v → (nb I u ∩ nb I v).card ≤ P.psi I.n :=
    fun u v huv => (hg.2.2 u v huv).le
  have hd := distinct_nbrs I (P.psi I.n) hcn X' Y' hX'ne
  set dd := (∑ z ∈ X', (deg I Y' z : ℝ)) / X'.card with hdd
  have hdl : Δ / 2 ≤ dd := by
    rw [hdd, le_div_iff₀ hXc0]; linarith
  have hΨpos : (0:ℝ) < Ψ := by linarith
  have hm : Δ / 2 / Ψ ≤ min (dd / Ψ) (X'.card : ℝ) := by
    apply le_min
    · exact div_le_div_of_nonneg_right hdl hΨpos.le
    · rw [div_le_iff₀ hΨpos]; nlinarith
  have hNY : ((nbSetIn I Y' X').card : ℝ) ≤ Y'.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hm0 : 0 ≤ Δ / 2 / Ψ := by positivity
  have hprod : Δ / 2 / Ψ * (Δ / 2) ≤ min (dd / Ψ) (X'.card : ℝ) * dd :=
    mul_le_mul hm hdl (by positivity) (hm0.trans hm)
  have hY'lb : Δ / 2 / Ψ * (Δ / 2) / 2 ≤ Y'.card := by
    have := div_le_div_of_nonneg_right hprod (show (0:ℝ) ≤ 2 by norm_num)
    linarith
  have hΔsq : Δ ^ 2 ≤ 8 * Ψ * Y'.card := by
    have : Δ / 2 / Ψ * (Δ / 2) / 2 = Δ ^ 2 / (8 * Ψ) := by field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hY'lb
    linarith
  set Qv := Real.sqrt (Ψ * Tj.card) with hQv
  have hQv0 : 0 ≤ Qv := Real.sqrt_nonneg _
  have hY'Q : (Y'.card : ℝ) ≤ 6 * Qv := by
    have h1 : Real.sqrt ((Y'.card : ℝ) ^ 2) ≤ Real.sqrt (36 * (Ψ * Tj.card)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 36 = 6 by
        rw [show (36:ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hδ'pos : (0:ℝ) < (regularize I X' Y').2.2 := by exact_mod_cast R5
  have hlogb : 0 ≤ Real.logb (4/3) (I.n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  refine ⟨⟨R1.trans (hX'S.trans hrc.1), R3, R4, R5, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs
    have h8 := R8 s hs
    set K := 12 * (Real.logb (4/3) (I.n : ℝ) + 2) with hK
    have hK0 : 0 < K := by positivity
    have h9 : (X'.card : ℝ) * (Δ / 2) / (X'.card * K) ≤
        (edgeCount I X' Y' : ℝ) / (X'.card * K) :=
      div_le_div_of_nonneg_right hE (by positivity)
    have h10 : (X'.card : ℝ) * (Δ / 2) / (X'.card * K) = Δ / (2 * K) := by
      field_simp
    have h11 : Δ * N⁻¹ ≤ Δ / (2 * K) := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hΔpos.le (by positivity) (by linarith)
    linarith
  · intro t ht
    obtain ⟨a, b⟩ := R7 t ht
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · have : ((regularize I X' Y').2.1.card : ℝ) ≤ Y'.card := by
      exact_mod_cast Finset.card_le_card R2
    linarith
  · have h6 : ((avgDeg I X' Y' / 8 : ℚ) : ℝ) ≤ (((regularize I X' Y').2.2 : ℚ) : ℝ) := by
      exact_mod_cast R6
    unfold avgDeg at h6
    push_cast at h6
    have hY'pos : (0:ℝ) < Y'.card := by
      obtain ⟨x, hx⟩ := hX'ne
      have := hX'deg x hx
      have h' : (deg I Y' x : ℝ) ≤ Y'.card := by exact_mod_cast deg_le_card Y' x
      linarith
    rw [div_div, div_le_iff₀ (by positivity)] at h6
    have hEδ : (δ:ℝ) * Δ / 8 ≤ edgeCount I X' Y' := by nlinarith
    have h12 : (δ:ℝ) * Δ / 384 ≤ ((regularize I X' Y').2.2 : ℝ) * Qv := by nlinarith
    have h13 : Δ * δ * N⁻¹ ≤ Δ * δ / 384 := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by nlinarith) (by norm_num) hN384
    linarith
  · nlinarith

theorem round_step' (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, ∀ (P : Prm) (I : Graph3), n₀ ≤ I.n → GlobalOK P I →
      ∀ (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ), RoundCore I r0 S T δ Δ →
        (I.n : ℝ) ^ ζ * (P.psi I.n : ℝ) ≤ Δ → (I.n : ℝ) ^ ζ * Δ ≤ (δ : ℝ) * (P.psi I.n : ℝ) →
        (∃ out, roundStep I P r0 S T δ = RStep.prog out) ∨
        ∃ (S' T' : Finset (Fin I.n)) (δ' : ℚ), roundStep I P r0 S T δ = RStep.next S' T' δ' ∧
          RoundCore I r0 S' T' δ' (Δ * (I.n : ℝ) ^ (-ζ)) ∧
          (T'.card : ℝ) ≤ 10 * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ * (δ : ℝ) * (I.n : ℝ) ^ (-ζ) ≤ (δ' : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ ^ 2 ≤ 100 * (P.psi I.n : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) := by
  obtain ⟨n₀, hn₀⟩ := asymp ζ hζ
  refine ⟨n₀, fun P I hn hg r0 S T δ Δ hrc h4 h5 => ?_⟩
  obtain ⟨hn1, hN384, hNlog⟩ := hn₀ I.n hn
  have hΨ1 : (1:ℝ) ≤ P.psi I.n := by exact_mod_cast hg.1
  have hNneg : (I.n : ℝ) ^ (-ζ) = ((I.n : ℝ) ^ ζ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  rw [hNneg]
  have hΔpos : 0 < Δ := by nlinarith
  have hΔ24 : 24 * (P.psi I.n : ℝ) ≤ Δ := by nlinarith
  have hδΨ : 2 * Δ ≤ (δ:ℝ) * P.psi I.n := by nlinarith
  have hδ2 : (2:ℝ) < δ := by nlinarith
  have hc : Ctx I P r0 S T δ Δ := ⟨hrc, hg, hδ2, hΔ24⟩
  have hinv0 : Inv I P r0 S T S T :=
    ⟨subset_rfl, subset_rfl, fun s _ y hy => (mem_nbIn.1 hy).1, fun u hu hu' => absurd hu hu',
      fun s hs hs' => absurd hs hs'⟩
  obtain ⟨t0, ht0⟩ := hrc.2.2.1
  obtain ⟨s0, hs0⟩ := hrc.2.1
  have h20 : 2 ≤ S.card := by
    have h := (hrc.2.2.2.2.2 t0 ht0).1
    have : (deg I S t0 : ℝ) ≤ S.card := by exact_mod_cast deg_le_card S t0
    have : (2:ℝ) < S.card := by linarith
    have : 2 < S.card := by exact_mod_cast this
    omega
  have hU0 : P.psi I.n ≤ (highDeg I δ S T).card := by
    have hT : highDeg I δ S T = T := by
      unfold highDeg; apply Finset.filter_true_of_mem; intro t ht
      have h := (hrc.2.2.2.2.2 t ht).1
      have : ((δ / 4 : ℚ) : ℝ) ≤ ((deg I S t : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hT]
    have h1 := hrc.2.2.2.2.1 s0 hs0
    have : (deg I T s0 : ℝ) ≤ T.card := by exact_mod_cast deg_le_card T s0
    have : (P.psi I.n : ℝ) ≤ T.card := by linarith
    exact_mod_cast this
  have hSn : S.card < I.n + 1 := by
    have := S.card_le_univ; simp only [Fintype.card_fin] at this; omega
  rcases innerLoop_spec hc (I.n + 1) S T hinv0 h20 hU0 hSn with ⟨out, h⟩ | ⟨X, Y, h, hF⟩
  · left; refine ⟨out, ?_⟩; unfold roundStep; rw [h]
  right
  obtain ⟨hX'S, hX'ne, hX'c, hX'deg⟩ := cut_props hc hF
  have hsq := final_sq hc hF
  have hb := reg_bounds hg hrc hn1 hN384 hNlog hΔpos hδΨ hδ2 hX'S hX'ne hX'c hX'deg hsq
  refine ⟨_, _, _, ?_, hb⟩
  unfold roundStep; rw [h]

end RecGaussColoring.Main.DN7


open RecGaussColoring.Main RecGaussColoring.Main.DN

theorem solution (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ n₀ : ℕ, ∀ (P : Prm) (I : Graph3), n₀ ≤ I.n → GlobalOK P I →
      ∀ (r0 : Fin I.n) (S T : Finset (Fin I.n)) (δ : ℚ) (Δ : ℝ), RoundCore I r0 S T δ Δ →
        (I.n : ℝ) ^ ζ * (P.psi I.n : ℝ) ≤ Δ → (I.n : ℝ) ^ ζ * Δ ≤ (δ : ℝ) * (P.psi I.n : ℝ) →
        (∃ out, roundStep I P r0 S T δ = RStep.prog out) ∨
        ∃ (S' T' : Finset (Fin I.n)) (δ' : ℚ), roundStep I P r0 S T δ = RStep.next S' T' δ' ∧
          RoundCore I r0 S' T' δ' (Δ * (I.n : ℝ) ^ (-ζ)) ∧
          (T'.card : ℝ) ≤ 10 * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ * (δ : ℝ) * (I.n : ℝ) ^ (-ζ) ≤ (δ' : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) ∧
          Δ ^ 2 ≤ 100 * (P.psi I.n : ℝ) * Real.sqrt ((P.psi I.n : ℝ) * T.card) :=
  RecGaussColoring.Main.DN7.round_step' ζ hζ
