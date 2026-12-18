-- Prove2me | solution 1 for IdentifyControl.KR.Cover.cover_no
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:28:41.648066+00:00
-- url     : https://prove2.me/submissions/2eeedbc5-c575-4bab-99d9-433bc7828aba

import Mathlib
import Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
import Definitions.hex_14.hex_86.Def_IdentifyControl_KRCover

set_option autoImplicit false

-- ===== Solutions/IC32A.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3: basic facts about the cover construction -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section construction
variable (G : UGInst)

lemma mem_Hl {u : Fin G.n} {g : Fin (2 * M G)} : g ∈ Hl G u ↔ hsrc G g = u := by
  simp [Hl]

variable (ℓ L : ℕ)

lemma slot_mem (h : Fin (2 * M G)) (s : Fin L → Fin (D G ℓ)) (j : Fin L) :
    hsrc G (slot G ℓ L h s j) = hsrc G h :=
  (mem_Hl G).mp (List.get_mem _ _)

lemma mem_edgesH (e : Fin (nX G ℓ L) × Fin (nX G ℓ L) × Equiv.Perm (Fin G.N)) :
    e ∈ edgesH G ℓ L ↔ ∃ x1 j1 x2 j2, x1 ≠ x2 ∧ htgt G (sl G ℓ L x1 j1) = htgt G (sl G ℓ L x2 j2) ∧
      e = (x1, x2, eperm G ℓ L x1 j1 x2 j2) := by
  simp only [edgesH, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    cnd, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x1, j1, x2, j2, ⟨h1, h2⟩, rfl⟩; exact ⟨x1, j1, x2, j2, h1, h2, rfl⟩
  · rintro ⟨x1, j1, x2, j2, h1, h2, rfl⟩; exact ⟨x1, j1, x2, j2, ⟨h1, h2⟩, rfl⟩

lemma H_loopless : ∀ e ∈ (H G ℓ L).edges, e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨x1, j1, x2, j2, h1, -, rfl⟩ := (mem_edgesH G ℓ L e).mp he
  exact h1

end construction

end IC32

end

-- ===== Solutions/IC32B.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3: completeness of the construction -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

lemma card_coord {L D : ℕ} (j : Fin L) (P : Fin D → Prop) [DecidablePred P] :
    #{s : Fin L → Fin D | P (s j)} = #{i : Fin D | P i} * D ^ (L - 1) := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin L => Fin D)
  have h1 : #{s : Fin L → Fin D | P (s j)} = #{p : Fin D × ({k : Fin L // k ≠ j} → Fin D) | P p.1} := by
    refine card_nbij' (fun s => e s) (fun p => e.symm p) ?_ ?_ ?_ ?_
    · intro s hs; simpa [e, Equiv.piSplitAt] using hs
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
      simpa [e, Equiv.piSplitAt_symm_apply] using hp
    · intro s _; simp
    · intro p _; simp
  rw [h1]
  have h2 : (univ.filter fun p : Fin D × ({k : Fin L // k ≠ j} → Fin D) => P p.1) =
      (univ.filter fun i : Fin D => P i) ×ˢ univ := by ext; simp
  rw [h2, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

lemma card_mod_le {D d : ℕ} (hd : 0 < d) (k : ℕ) : #{i : Fin D | i.val % d = k} ≤ D / d + 1 := by
  have : #{i : Fin D | i.val % d = k} ≤ #(range (D / d + 1)) := by
    refine card_le_card_of_injOn (fun i => i.val / d) ?_ ?_
    · intro i _
      simp only [coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := d) (Nat.le_of_lt i.isLt)
      omega
    · intro i hi i' hi' hii
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
      apply Fin.ext
      have h1 := Nat.div_add_mod i.val d
      have h2 := Nat.div_add_mod i'.val d
      simp only at hii
      rw [hi] at h1; rw [hi'] at h2; rw [hii] at h1; omega
  simpa using this

section yes
variable (G : UGInst) (ℓ L : ℕ) (lab : Fin G.n → Fin G.N)

abbrev bad (g : Fin (2 * M G)) : Prop := hp G g (lab (hsrc G g)) ≠ lab (htgt G g)

abbrev unsat (j : Fin (M G)) : Prop := (G.edges.get j).2.2 (lab (G.edges.get j).1) ≠ lab (G.edges.get j).2.1


lemma bad_iff (g : Fin (2 * M G)) : bad G lab g ↔ unsat G lab (hj G g) := by
  unfold bad unsat hp hsrc htgt
  split_ifs
  · rfl
  · constructor
    · intro h h'; apply h; rw [← h', Equiv.symm_apply_apply]
    · intro h h'; apply h; rw [← h', Equiv.apply_symm_apply]

lemma fiber_hj (j : Fin (M G)) : #{g : Fin (2 * M G) | hj G g = j} = 2 := by
  have : (univ.filter fun g : Fin (2 * M G) => hj G g = j) =
      {⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩} := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hj, Fin.ext_iff]
    omega
  rw [this, card_pair]
  simp [Fin.ext_iff]

lemma card_bad : #{g | bad G lab g} = 2 * #{j | unsat G lab j} := by
  have hfib := card_eq_sum_card_fiberwise (s := univ.filter fun g => bad G lab g) (f := hj G)
    (t := univ.filter fun j => unsat G lab j) (by
      intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      exact (bad_iff G lab g).mp hg)
  rw [hfib, show 2 * #{j | unsat G lab j} = ∑ j ∈ univ.filter (fun j => unsat G lab j), 2 by
    rw [sum_const, smul_eq_mul, Nat.mul_comm]]
  refine sum_congr rfl fun j hj' => ?_
  refine Eq.trans ?_ (fiber_hj G j)
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and] at hj' ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨(bad_iff G lab g).mpr (h ▸ hj'), h⟩

lemma dg_eq (u : Fin G.n) : dg G u = #{g | hsrc G g = u} := by
  unfold dg
  rw [← List.toFinset_card_of_nodup (l := Hl G u) (by unfold Hl; exact (List.nodup_finRange _).filter _)]
  congr 1; ext g; simp [Hl]

lemma card_bad_idx (u : Fin G.n) :
    #{k : Fin (dg G u) | bad G lab ((Hl G u).get k)} ≤ #{g | hsrc G g = u ∧ bad G lab g} := by
  refine card_le_card_of_injOn (fun k => (Hl G u).get k) ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    exact ⟨(mem_Hl G).mp (List.get_mem _ _), hk⟩
  · intro k _ k' _ hkk
    exact (show (Hl G u).Nodup from (List.nodup_finRange _).filter _).get_inj_iff.mp hkk

lemma card_slot_bad (h : Fin (2 * M G)) :
    #{i : Fin (D G ℓ) | bad G lab ((Hl G (hsrc G h)).get ⟨i.val % dg G (hsrc G h),
      Nat.mod_lt _ (dg_pos G h)⟩)} ≤
      #{g | hsrc G g = hsrc G h ∧ bad G lab g} * (D G ℓ / dg G (hsrc G h) + 1) := by
  set u := hsrc G h
  set d := dg G u
  have hd : 0 < d := dg_pos G h
  rw [card_eq_sum_card_fiberwise (f := fun i : Fin (D G ℓ) => (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d))
    (t := univ.filter fun k : Fin d => bad G lab ((Hl G u).get k))]
  · calc _ ≤ ∑ k ∈ univ.filter (fun k : Fin d => bad G lab ((Hl G u).get k)), (D G ℓ / d + 1) := by
          refine sum_le_sum fun k _ => le_trans (card_le_card ?_) (card_mod_le hd k.val)
          intro i hi
          simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hi ⊢
          exact hi.2
      _ = _ := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_bad_idx G lab u)
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    exact hi

end yes

end IC32

end

-- ===== Solutions/IC32C.lean =====
section

set_option autoImplicit false

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section yes
variable (G : UGInst) (ℓ L : ℕ) (lab : Fin G.n → Fin G.N)

lemma card_x_bad (j : Fin L) :
    #{x : Fin (nX G ℓ L) | bad G lab (sl G ℓ L x j)} =
      ∑ h : Fin (2 * M G), #{i : Fin (D G ℓ) | bad G lab ((Hl G (hsrc G h)).get
        ⟨i.val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩)} * D G ℓ ^ (L - 1) := by
  have h1 : #{x : Fin (nX G ℓ L) | bad G lab (sl G ℓ L x j)} =
      #{p : Fin (2 * M G) × (Fin L → Fin (D G ℓ)) | bad G lab (slot G ℓ L p.1 p.2 j)} := by
    refine card_nbij' (fun x => dec G ℓ L x) (fun p => (dec G ℓ L).symm p) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro p hp
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hp).2
      simpa [sl] using this
    · intro x _; simp
    · intro p _; simp
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [← card_filter]
  exact card_coord j (fun i : Fin (D G ℓ) => bad G lab ((Hl G (hsrc G h)).get
        ⟨i.val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩))

lemma sum_bad_le (hℓ : 1 ≤ ℓ) :
    (∑ h : Fin (2 * M G), (#{i : Fin (D G ℓ) | bad G lab ((Hl G (hsrc G h)).get
        ⟨i.val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩)} : ℝ)) ≤
      2 * D G ℓ * #{g | bad G lab g} := by
  set Dr : ℝ := ((D G ℓ : ℕ) : ℝ)
  have step1 : ∀ h : Fin (2 * M G), (#{i : Fin (D G ℓ) | bad G lab ((Hl G (hsrc G h)).get
        ⟨i.val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩)} : ℝ) ≤
      #{g | hsrc G g = hsrc G h ∧ bad G lab g} * (Dr / dg G (hsrc G h) + 1) := by
    intro h
    have := card_slot_bad G ℓ lab h
    calc _ ≤ ((#{g | hsrc G g = hsrc G h ∧ bad G lab g} * (D G ℓ / dg G (hsrc G h) + 1) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ _ := by
          push_cast
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have := Nat.cast_div_le (α := ℝ) (m := D G ℓ) (n := dg G (hsrc G h))
          linarith
  -- group by the source vertex
  set F : Fin G.n → ℝ := fun u => #{g | hsrc G g = u ∧ bad G lab g} * (Dr / dg G u + 1)
  have step2 : ∑ h : Fin (2 * M G), F (hsrc G h) = ∑ u : Fin G.n, (dg G u : ℝ) * F u := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := hsrc G) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_congr rfl (fun h hh => by rw [(mem_filter.mp hh).2]), sum_const, nsmul_eq_mul, dg_eq]
  have hdg : ∀ u, (dg G u : ℝ) ≤ 2 * M G := by
    intro u; rw [dg_eq]
    have := card_le_univ (univ.filter fun g : Fin (2 * M G) => hsrc G g = u)
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hD : (2 * M G : ℝ) ≤ Dr := by
    simp only [Dr, D]; push_cast
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith [(Nat.cast_nonneg (M G) : (0 : ℝ) ≤ M G)]
  have step3 : ∀ u, (dg G u : ℝ) * F u ≤ #{g | hsrc G g = u ∧ bad G lab g} * (2 * Dr) := by
    intro u
    simp only [F]
    rcases Nat.eq_zero_or_pos (dg G u) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
    · have hp : (0 : ℝ) < dg G u := by exact_mod_cast hpos
      have : (dg G u : ℝ) * (Dr / dg G u + 1) = Dr + dg G u := by field_simp
      calc (dg G u : ℝ) * (↑(#{g | hsrc G g = u ∧ bad G lab g}) * (Dr / ↑(dg G u) + 1)) =
          ↑(#{g | hsrc G g = u ∧ bad G lab g}) * ((dg G u : ℝ) * (Dr / dg G u + 1)) := by ring
        _ = ↑(#{g | hsrc G g = u ∧ bad G lab g}) * (Dr + dg G u) := by rw [this]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          linarith [hdg u]
  have step4 : ∑ u : Fin G.n, (#{g | hsrc G g = u ∧ bad G lab g} : ℝ) = #{g | bad G lab g} := by
    have := card_eq_sum_card_fiberwise (s := univ.filter fun g => bad G lab g) (t := univ)
      (f := hsrc G) (fun _ _ => mem_univ _)
    rw [this]; push_cast
    refine sum_congr rfl fun u _ => ?_
    congr 2; ext g; simp [and_comm]
  calc _ ≤ ∑ h : Fin (2 * M G), F (hsrc G h) := sum_le_sum fun h _ => step1 h
    _ = _ := step2
    _ ≤ ∑ u : Fin G.n, (#{g | hsrc G g = u ∧ bad G lab g} : ℝ) * (2 * Dr) := sum_le_sum fun u _ => step3 u
    _ = _ := by rw [← sum_mul, step4]; ring

/-- **Completeness** (Khot–Regev, Lemmas 3.3, 3.4, 3.6, 3.8, first properties). -/
theorem yes_main (hℓ : 1 ≤ ℓ) (hL : 1 ≤ L) (η1 : ℝ)
    (hunsat : (#{j | unsat G lab j} : ℝ) ≤ η1 * M G) :
    ∃ (lab' : Fin (H G ℓ L).n → Fin (H G ℓ L).N) (X' : Finset (Fin (H G ℓ L).n)),
      (1 - 2 * L * η1) * (H G ℓ L).n ≤ X'.card ∧
      ∀ e ∈ (H G ℓ L).edges, e.1 ∈ X' → e.2.1 ∈ X' → e.2.2 (lab' e.1) = lab' e.2.1 := by
  refine ⟨fun x => lab (hsrc G (dec G ℓ L x).1),
    univ.filter fun x => ∀ j, ¬ bad G lab (sl G ℓ L x j), ?_, ?_⟩
  · -- counting
    set X' := univ.filter fun x : Fin (nX G ℓ L) => ∀ j, ¬ bad G lab (sl G ℓ L x j)
    have hsub : univ \ X' ⊆ (univ : Finset (Fin L)).biUnion
        (fun j => univ.filter fun x : Fin (nX G ℓ L) => bad G lab (sl G ℓ L x j)) := by
      intro x hx
      simp only [X', mem_sdiff, mem_univ, mem_filter, true_and, not_forall, not_not] at hx
      obtain ⟨j, hj⟩ := hx
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨j, hj⟩
    have hc1 : ((univ \ X').card : ℝ) ≤ ∑ j : Fin L, (#{x : Fin (nX G ℓ L) | bad G lab (sl G ℓ L x j)} : ℝ) := by
      have := le_trans (card_le_card hsub) card_biUnion_le
      exact_mod_cast this
    have hc2 : ∀ j : Fin L, (#{x : Fin (nX G ℓ L) | bad G lab (sl G ℓ L x j)} : ℝ) ≤
        2 * D G ℓ * #{g | bad G lab g} * (D G ℓ : ℝ) ^ (L - 1) := by
      intro j
      rw [card_x_bad, Nat.cast_sum]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_bad_le G ℓ lab hℓ) (by positivity)
    have hbad : (#{g | bad G lab g} : ℝ) ≤ 2 * η1 * M G := by
      rw [card_bad]; push_cast; linarith
    have hDL : (D G ℓ : ℝ) * (D G ℓ : ℝ) ^ (L - 1) = (D G ℓ : ℝ) ^ L := by
      rw [← pow_succ']; congr 1; omega
    have hcard : (X'.card : ℝ) = nX G ℓ L - (univ \ X').card := by
      have := card_sdiff_add_card_eq_card (subset_univ X')
      rw [card_univ, Fintype.card_fin] at this
      have : ((univ \ X').card : ℝ) + X'.card = nX G ℓ L := by exact_mod_cast this
      linarith
    show (1 - 2 * L * η1) * (nX G ℓ L : ℝ) ≤ X'.card
    rw [hcard]
    have hη1 : 0 ≤ η1 * M G := le_trans (Nat.cast_nonneg _) hunsat
    have hpos : (0 : ℝ) ≤ (D G ℓ : ℝ) ^ (L - 1) := by positivity
    have : ((univ \ X').card : ℝ) ≤ L * (2 * D G ℓ * (2 * η1 * M G) * (D G ℓ : ℝ) ^ (L - 1)) := by
      calc _ ≤ _ := hc1
        _ ≤ ∑ _j : Fin L, 2 * D G ℓ * #{g | bad G lab g} * (D G ℓ : ℝ) ^ (L - 1) := sum_le_sum fun j _ => hc2 j
        _ = L * (2 * D G ℓ * #{g | bad G lab g} * (D G ℓ : ℝ) ^ (L - 1)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply mul_le_mul_of_nonneg_right _ hpos
            apply mul_le_mul_of_nonneg_left hbad (by positivity)
    have hn : (nX G ℓ L : ℝ) = 2 * M G * (D G ℓ : ℝ) ^ L := by simp [nX]
    rw [hn]
    rw [← hDL] at hn ⊢
    nlinarith
  · intro e he h1 h2
    obtain ⟨x1, j1, x2, j2, -, ht, rfl⟩ := (mem_edgesH G ℓ L e).mp he
    have e1 := (Finset.mem_filter.mp h1).2 j1
    have e2 := (Finset.mem_filter.mp h2).2 j2
    simp only [bad, not_not, sl, slot_mem] at e1 e2
    simp only [sl] at ht
    change (hp G (slot G ℓ L (dec G ℓ L x2).1 (dec G ℓ L x2).2 j2)).symm
      ((hp G (slot G ℓ L (dec G ℓ L x1).1 (dec G ℓ L x1).2 j1)) (lab (hsrc G (dec G ℓ L x1).1))) =
        lab (hsrc G (dec G ℓ L x2).1)
    rw [e1, ht, ← e2, Equiv.symm_apply_apply]

end yes

end IC32

end

-- ===== Solutions/IC32D.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 1: labels for the targets (Claim 3.7) -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section no
variable (G : UGInst) (ℓ L : ℕ) (t : ℕ) (Lt : Fin (nX G ℓ L) → Finset (Fin G.N))
  (C : Finset (Fin (nX G ℓ L)))

/-- the labels of the target of slot `j` of `x` that are compatible with `Lt x` -/
def Aset (x : Fin (nX G ℓ L)) (j : Fin L) : Finset (Fin G.N) := (Lt x).image (hp G (sl G ℓ L x j))

/-- the slot occurrences of vertices of `C` that point to `y` -/
def Occ (y : Fin G.n) : Finset (Fin (nX G ℓ L) × Fin L) :=
  (C ×ˢ univ).filter fun p => htgt G (sl G ℓ L p.1 p.2) = y

/-- the hypothesis that all constraints inside `C` are satisfied by `Lt` -/
def AllSat : Prop := ∀ e ∈ (H G ℓ L).edges, e.1 ∈ C → e.2.1 ∈ C → ∃ a ∈ Lt e.1, e.2.2 a ∈ Lt e.2.1

lemma inter_of_allSat (hC : AllSat G ℓ L Lt C) {x1 x2 : Fin (nX G ℓ L)} {j1 j2 : Fin L}
    (h1 : x1 ∈ C) (h2 : x2 ∈ C) (hne : x1 ≠ x2)
    (ht : htgt G (sl G ℓ L x1 j1) = htgt G (sl G ℓ L x2 j2)) :
    (Aset G ℓ L Lt x1 j1 ∩ Aset G ℓ L Lt x2 j2).Nonempty := by
  have he : (x1, x2, eperm G ℓ L x1 j1 x2 j2) ∈ (H G ℓ L).edges :=
    (mem_edgesH G ℓ L _).mpr ⟨x1, j1, x2, j2, hne, ht, rfl⟩
  obtain ⟨a, ha, hb⟩ := hC _ he h1 h2
  refine ⟨hp G (sl G ℓ L x1 j1) a, mem_inter.mpr ⟨mem_image_of_mem _ ha, ?_⟩⟩
  refine mem_image.mpr ⟨_, hb, ?_⟩
  change (hp G (sl G ℓ L x2 j2)) ((hp G (sl G ℓ L x2 j2)).symm ((hp G (sl G ℓ L x1 j1)) a)) = _
  rw [Equiv.apply_symm_apply]

/-- **Claim 3.7**, in the form used for Lemma 3.8. -/
lemma claim37 (hN : 0 < G.N) (ht : ∀ x, (Lt x).card ≤ t) (hC : AllSat G ℓ L Lt C) (y : Fin G.n) :
    ∃ c : Fin G.N, ((Occ G ℓ L C y).card : ℝ) - L ≤
      t * ((Occ G ℓ L C y).filter fun p => c ∈ Aset G ℓ L Lt p.1 p.2).card := by
  by_cases hsmall : (Occ G ℓ L C y).card ≤ L
  · refine ⟨⟨0, hN⟩, ?_⟩
    have : ((Occ G ℓ L C y).card : ℝ) ≤ L := by exact_mod_cast hsmall
    have : (0 : ℝ) ≤ t * ((Occ G ℓ L C y).filter fun p => (⟨0, hN⟩ : Fin G.N) ∈ Aset G ℓ L Lt p.1 p.2).card :=
      by positivity
    linarith
  push_neg at hsmall
  obtain ⟨p1, hp1⟩ : (Occ G ℓ L C y).Nonempty := by
    rw [← card_pos]; omega
  set O' := (Occ G ℓ L C y).filter fun p => ¬ p.1 = p1.1 with hO'def
  have hO' : (Occ G ℓ L C y).card ≤ O'.card + L := by
    have h1 : (Occ G ℓ L C y).filter (fun p => p.1 = p1.1) ⊆ ({p1.1} : Finset _) ×ˢ univ := by
      intro p hp
      simp only [mem_filter] at hp
      simp only [mem_product, mem_singleton, mem_univ, and_true]; exact hp.2
    have h2 := card_le_card h1
    rw [card_product, card_singleton, card_univ, Fintype.card_fin, one_mul] at h2
    have := card_filter_add_card_filter_not (s := Occ G ℓ L C y) (fun p => p.1 = p1.1)
    rw [← hO'def] at this
    omega
  have hp1' := mem_filter.mp hp1
  have hO'ne : O'.Nonempty := by rw [← card_pos]; omega
  -- every element of `O'` meets `A₁`
  set A1 := Aset G ℓ L Lt p1.1 p1.2
  have hmeet : ∀ p ∈ O', (A1 ∩ Aset G ℓ L Lt p.1 p.2).Nonempty := by
    intro p hp
    have hp' := mem_filter.mp hp
    have hpo := mem_filter.mp hp'.1
    exact inter_of_allSat G ℓ L Lt C hC (mem_product.mp hp1'.1).1 (mem_product.mp hpo.1).1
      (Ne.symm hp'.2) (hp1'.2.trans hpo.2.symm)
  have hA1ne : A1.Nonempty := by
    obtain ⟨p, hp⟩ := hO'ne
    obtain ⟨c, hc⟩ := hmeet p hp
    exact ⟨c, (mem_inter.mp hc).1⟩
  set f : Fin G.N → ℕ := fun c => (O'.filter fun p => c ∈ Aset G ℓ L Lt p.1 p.2).card
  obtain ⟨c, hcA, hcmax⟩ := exists_max_image A1 f hA1ne
  have hsum : O'.card ≤ ∑ c' ∈ A1, f c' := by
    simp only [f, card_filter]
    rw [sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨c', hc'⟩ := hmeet p hp
    have hc'' := mem_inter.mp hc'
    calc 1 = (if c' ∈ Aset G ℓ L Lt p.1 p.2 then 1 else 0) := by rw [if_pos hc''.2]
      _ ≤ ∑ c ∈ A1, if c ∈ Aset G ℓ L Lt p.1 p.2 then 1 else 0 :=
        single_le_sum (f := fun c => if c ∈ Aset G ℓ L Lt p.1 p.2 then 1 else 0)
          (fun _ _ => Nat.zero_le _) hc''.1
  have hA1t : A1.card ≤ t := le_trans card_image_le (ht p1.1)
  have hfc : O'.card ≤ t * f c := by
    calc O'.card ≤ ∑ c' ∈ A1, f c' := hsum
      _ ≤ ∑ _c' ∈ A1, f c := sum_le_sum fun c' hc' => hcmax c' hc'
      _ = A1.card * f c := by rw [sum_const, smul_eq_mul]
      _ ≤ t * f c := Nat.mul_le_mul_right _ hA1t
  have hmono : f c ≤ ((Occ G ℓ L C y).filter fun p => c ∈ Aset G ℓ L Lt p.1 p.2).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  refine ⟨c, ?_⟩
  have : (Occ G ℓ L C y).card ≤ t * ((Occ G ℓ L C y).filter fun p => c ∈ Aset G ℓ L Lt p.1 p.2).card + L := by
    have := Nat.mul_le_mul_left t hmono
    omega
  have : ((Occ G ℓ L C y).card : ℝ) ≤ t * ((Occ G ℓ L C y).filter fun p => c ∈ Aset G ℓ L Lt p.1 p.2).card + L := by
    exact_mod_cast this
  linarith

end no

end IC32

end

-- ===== Solutions/IC32E.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 2: from `t`-labelings to labelings (Lemma 3.8) -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section no
variable (G : UGInst) (ℓ L : ℕ) (t : ℕ) (Lt : Fin (nX G ℓ L) → Finset (Fin G.N))
  (C : Finset (Fin (nX G ℓ L)))

/-- number of slots of `x` satisfied by the label `a` against the target labels `c` -/
def satc (c : Fin G.n → Fin G.N) (x : Fin (nX G ℓ L)) (a : Fin G.N) : ℕ :=
  #{j : Fin L | hp G (sl G ℓ L x j) a = c (htgt G (sl G ℓ L x j))}

/-- best number of satisfied slots of `x` -/
def msat (c : Fin G.n → Fin G.N) (x : Fin (nX G ℓ L)) : ℕ := univ.sup (satc G ℓ L c x)

lemma good_le_msat (ht : ∀ x, (Lt x).card ≤ t) (c : Fin G.n → Fin G.N) (x : Fin (nX G ℓ L)) :
    #{j : Fin L | c (htgt G (sl G ℓ L x j)) ∈ Aset G ℓ L Lt x j} ≤ t * msat G ℓ L c x := by
  have hsub : (univ.filter fun j : Fin L => c (htgt G (sl G ℓ L x j)) ∈ Aset G ℓ L Lt x j) ⊆
      (Lt x).biUnion fun a => univ.filter fun j : Fin L =>
        hp G (sl G ℓ L x j) a = c (htgt G (sl G ℓ L x j)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, Aset, mem_image] at hj
    obtain ⟨a, ha, hj⟩ := hj
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨a, ha, hj⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ a ∈ Lt x, satc G ℓ L c x a := card_biUnion_le
    _ ≤ ∑ _a ∈ Lt x, msat G ℓ L c x := sum_le_sum fun a _ => le_sup (f := satc G ℓ L c x) (mem_univ a)
    _ = (Lt x).card * msat G ℓ L c x := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (ht x)

/-- **Soundness, first step** (Lemma 3.8): if all constraints inside `C` are satisfied by a
`t`-labeling, then for suitable target labels the best labels of the left vertices satisfy many
slots. -/
theorem many_sat (hN : 0 < G.N) (ht1 : 1 ≤ t) (ht : ∀ x, (Lt x).card ≤ t) (hC : AllSat G ℓ L Lt C) :
    ∃ c : Fin G.n → Fin G.N,
      (L : ℝ) * C.card - 2 * M G * L ≤ (t : ℝ) ^ 2 * ∑ x, (msat G ℓ L c x : ℝ) := by
  choose c hc using claim37 G ℓ L t Lt C hN ht hC
  refine ⟨c, ?_⟩
  set T := univ.image (htgt G)
  have hT : T.card ≤ 2 * M G := by
    have := card_image_le (s := (univ : Finset (Fin (2 * M G)))) (f := htgt G)
    simpa using this
  have hmaps : ∀ p ∈ C ×ˢ (univ : Finset (Fin L)), htgt G (sl G ℓ L p.1 p.2) ∈ T :=
    fun p _ => mem_image_of_mem _ (mem_univ _)
  -- total number of occurrences
  have hocc : ∑ y ∈ T, (Occ G ℓ L C y).card = C.card * L := by
    have := card_eq_sum_card_fiberwise hmaps
    rw [card_product, card_univ, Fintype.card_fin] at this
    exact this.symm
  -- total number of good occurrences
  obtain ⟨GOOD, hGOOD⟩ : ∃ S, S = (C ×ˢ (univ : Finset (Fin L))).filter fun p =>
    c (htgt G (sl G ℓ L p.1 p.2)) ∈ Aset G ℓ L Lt p.1 p.2 := ⟨_, rfl⟩
  have hgood : ∑ y ∈ T, ((Occ G ℓ L C y).filter fun p => c y ∈ Aset G ℓ L Lt p.1 p.2).card =
      GOOD.card := by
    have hmaps' : ∀ p ∈ (C ×ˢ (univ : Finset (Fin L))).filter (fun p =>
        c (htgt G (sl G ℓ L p.1 p.2)) ∈ Aset G ℓ L Lt p.1 p.2), htgt G (sl G ℓ L p.1 p.2) ∈ T :=
      fun p _ => mem_image_of_mem _ (mem_univ _)
    rw [hGOOD, card_eq_sum_card_fiberwise hmaps']
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext p
    simp only [Occ, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2 ▸ h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h2 ▸ h3⟩
  have hgood2 : GOOD.card = ∑ x ∈ C, #{j : Fin L | c (htgt G (sl G ℓ L x j)) ∈ Aset G ℓ L Lt x j} := by
    rw [hGOOD, card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  -- lower bound
  have h1 : (L : ℝ) * C.card - 2 * M G * L ≤ t * GOOD.card := by
    have : ∑ y ∈ T, (((Occ G ℓ L C y).card : ℝ) - L) ≤
        ∑ y ∈ T, (t : ℝ) * ((Occ G ℓ L C y).filter fun p => c y ∈ Aset G ℓ L Lt p.1 p.2).card :=
      sum_le_sum fun y _ => hc y
    rw [sum_sub_distrib, ← mul_sum] at this
    have e1 : (∑ y ∈ T, ((Occ G ℓ L C y).card : ℝ)) = C.card * L := by exact_mod_cast hocc
    have e2 : (∑ y ∈ T, (((Occ G ℓ L C y).filter fun p => c y ∈ Aset G ℓ L Lt p.1 p.2).card : ℝ)) =
        GOOD.card := by exact_mod_cast hgood
    rw [e1, e2, sum_const, nsmul_eq_mul] at this
    have : (T.card : ℝ) ≤ 2 * M G := by exact_mod_cast hT
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have h2 : (GOOD.card : ℝ) ≤ t * ∑ x, (msat G ℓ L c x : ℝ) := by
    rw [hgood2]; push_cast
    rw [mul_sum]
    calc _ ≤ ∑ x ∈ C, (t : ℝ) * msat G ℓ L c x := sum_le_sum fun x _ => by
          exact_mod_cast good_le_msat G ℓ L t Lt ht c x
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  calc _ ≤ (t : ℝ) * GOOD.card := h1
    _ ≤ t * (t * ∑ x, (msat G ℓ L c x : ℝ)) := mul_le_mul_of_nonneg_left h2 ht0
    _ = _ := by ring

end no

end IC32

end

-- ===== Solutions/IC32F.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 3: the birthday bound (Claim 3.5, Lemma 3.6) -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

lemma card_coord' {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (j : ι) (P : Fin D → Prop)
    [DecidablePred P] :
    #{s : ι → Fin D | P (s j)} = #{i : Fin D | P i} * D ^ (Fintype.card ι - 1) := by
  let e := Equiv.piSplitAt j (fun _ : ι => Fin D)
  have h1 : #{s : ι → Fin D | P (s j)} = #{p : Fin D × ({k : ι // k ≠ j} → Fin D) | P p.1} := by
    refine card_nbij' (fun s => e s) (fun p => e.symm p) ?_ ?_ ?_ ?_
    · intro s hs; simpa [e, Equiv.piSplitAt] using hs
    · intro p hp
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hp).2
      simpa [e, Equiv.piSplitAt_symm_apply] using this
    · intro s _; simp
    · intro p _; simp
  rw [h1]
  have h2 : (univ.filter fun p : Fin D × ({k : ι // k ≠ j} → Fin D) => P p.1) =
      (univ.filter fun i : Fin D => P i) ×ˢ univ := by ext; simp
  rw [h2, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma card_pair {L D : ℕ} {j j' : Fin L} (hjj : j ≠ j') (P : Fin D → Fin D → Prop)
    [∀ a b, Decidable (P a b)] :
    #{s : Fin L → Fin D | P (s j) (s j')} = #{p : Fin D × Fin D | P p.1 p.2} * D ^ (L - 2) := by
  let e := Equiv.piSplitAt j (fun _ : Fin L => Fin D)
  have hj' : j' ≠ j := Ne.symm hjj
  have h1 : #{s : Fin L → Fin D | P (s j) (s j')} =
      #{p : Fin D × ({k : Fin L // k ≠ j} → Fin D) | P p.1 (p.2 ⟨j', hj'⟩)} := by
    refine card_nbij' (fun s => e s) (fun p => e.symm p) ?_ ?_ ?_ ?_
    · intro s hs; simpa [e, Equiv.piSplitAt] using hs
    · intro p hp
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hp).2
      simpa [e, Equiv.piSplitAt_symm_apply, hj'] using this
    · intro s _; simp
    · intro p _; simp
  rw [h1, card_filter, Fintype.sum_prod_type]
  have h2 : ∀ i : Fin D, (∑ r : {k : Fin L // k ≠ j} → Fin D, if P i (r ⟨j', hj'⟩) then 1 else 0) =
      #{i' : Fin D | P i i'} * D ^ (L - 2) := by
    intro i
    rw [← card_filter, card_coord' (⟨j', hj'⟩ : {k : Fin L // k ≠ j}) (fun i' => P i i')]
    congr 2
    simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  rw [sum_congr rfl fun i _ => h2 i, ← sum_mul, card_filter, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter]

/-- the largest multiplicity of a value among `F (s 0), …, F (s (L-1))` is at most one plus the
number of colliding ordered pairs -/
lemma maxmult_le {L D N : ℕ} (hN : 0 < N) (F : Fin D → Fin N) (s : Fin L → Fin D) :
    univ.sup (fun a : Fin N => #{j : Fin L | F (s j) = a}) ≤
      1 + #{p : Fin L × Fin L | p.1 ≠ p.2 ∧ F (s p.1) = F (s p.2)} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup (univ : Finset (Fin N)) univ_nonempty
    (fun a : Fin N => #{j : Fin L | F (s j) = a})
  rw [ha]
  set S := univ.filter fun j : Fin L => F (s j) = a
  have hsub : S.offDiag ⊆ univ.filter fun p : Fin L × Fin L => p.1 ≠ p.2 ∧ F (s p.1) = F (s p.2) := by
    intro p hp
    simp only [mem_offDiag, S, mem_filter, mem_univ, true_and] at hp
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hp.2.2, hp.1.trans hp.2.1.symm⟩
  have := card_le_card hsub
  rw [offDiag_card] at this
  have : S.card ≤ S.card * S.card - S.card + 1 := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · omega
    · have : 2 * S.card ≤ S.card * S.card + 1 := by nlinarith
      omega
  omega

/-- **Birthday bound** (Claim 3.5): summed over all sequences `s`, the best number of slots one
label can satisfy is at most `D^L + L² D^{L-1} m`, where `m` bounds the multiplicities of `F`. -/
lemma sum_maxmult_le {L D N : ℕ} (hN : 0 < N) (hL : 2 ≤ L) (F : Fin D → Fin N) (m : ℕ)
    (hm : ∀ a, #{i : Fin D | F i = a} ≤ m) :
    ∑ s : Fin L → Fin D, univ.sup (fun a : Fin N => #{j : Fin L | F (s j) = a}) ≤
      D ^ L + L * L * (D * m * D ^ (L - 2)) := by
  calc _ ≤ ∑ s : Fin L → Fin D, (1 + #{p : Fin L × Fin L | p.1 ≠ p.2 ∧ F (s p.1) = F (s p.2)}) :=
        sum_le_sum fun s _ => maxmult_le hN F s
    _ = D ^ L + ∑ p : Fin L × Fin L, #{s : Fin L → Fin D | p.1 ≠ p.2 ∧ F (s p.1) = F (s p.2)} := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
          mul_one]
        congr 1
        · simp
        · simp only [card_filter]; exact Finset.sum_comm
    _ ≤ D ^ L + ∑ _p : Fin L × Fin L, D * m * D ^ (L - 2) := by
        apply Nat.add_le_add_left
        refine sum_le_sum fun p _ => ?_
        by_cases hp : p.1 = p.2
        · simp [hp]
        · have : #{s : Fin L → Fin D | p.1 ≠ p.2 ∧ F (s p.1) = F (s p.2)} =
              #{s : Fin L → Fin D | F (s p.1) = F (s p.2)} := by
            congr 1; ext s; simp [hp]
          rw [this, card_pair hp (fun i i' => F i = F i')]
          apply Nat.mul_le_mul_right
          rw [card_filter, Fintype.sum_prod_type]
          calc ∑ i : Fin D, ∑ i' : Fin D, (if F i = F i' then 1 else 0)
              = ∑ i : Fin D, #{i' : Fin D | F i' = F i} := by
                refine sum_congr rfl fun i _ => ?_
                rw [card_filter]; refine sum_congr rfl fun i' _ => ?_
                simp [eq_comm]
            _ ≤ ∑ _i : Fin D, m := sum_le_sum fun i _ => hm _
            _ = D * m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

end IC32

end

-- ===== Solutions/IC32G.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 4: many copies with a heavy label (Lemma 3.6) -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section copies
variable (G : UGInst) (ℓ L : ℕ) (c : Fin G.n → Fin G.N)

/-- the half-edge behind slot index `i` of copy `h` -/
def phi (h : Fin (2 * M G)) (i : Fin (D G ℓ)) : Fin (2 * M G) :=
  (Hl G (hsrc G h)).get ⟨i.val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩

/-- the unique label of copy `h` satisfying slot index `i` -/
def Fh (h : Fin (2 * M G)) (i : Fin (D G ℓ)) : Fin G.N :=
  (hp G (phi G ℓ h i)).symm (c (htgt G (phi G ℓ h i)))

/-- largest number of slot indices of `h` satisfied by one label -/
def mult (h : Fin (2 * M G)) : ℕ := univ.sup fun a => #{i : Fin (D G ℓ) | Fh G ℓ c h i = a}

lemma sl_eq (x : Fin (nX G ℓ L)) (j : Fin L) :
    sl G ℓ L x j = phi G ℓ (dec G ℓ L x).1 ((dec G ℓ L x).2 j) := rfl

lemma satc_eq (x : Fin (nX G ℓ L)) (a : Fin G.N) :
    satc G ℓ L c x a = #{j : Fin L | Fh G ℓ c (dec G ℓ L x).1 ((dec G ℓ L x).2 j) = a} := by
  unfold satc
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [sl_eq, Fh, Equiv.symm_apply_eq, eq_comm]

lemma sum_msat (hN : 0 < G.N) (hL : 2 ≤ L) (r' : ℝ) (hr' : 0 ≤ r') :
    (∑ x, (msat G ℓ L c x : ℝ)) ≤
      #{h | r' * D G ℓ ≤ mult G ℓ c h} * L * (D G ℓ : ℝ) ^ L +
        2 * M G * ((D G ℓ : ℝ) ^ L * (1 + L * L * r')) := by
  have h1 : (∑ x, (msat G ℓ L c x : ℝ)) = ∑ h : Fin (2 * M G), ∑ s : Fin L → Fin (D G ℓ),
      ((univ.sup fun a => #{j : Fin L | Fh G ℓ c h (s j) = a} : ℕ) : ℝ) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (dec G ℓ L) _ _ fun x => ?_
    simp only [msat]
    have : satc G ℓ L c x = fun a => #{j : Fin L | Fh G ℓ c (dec G ℓ L x).1 ((dec G ℓ L x).2 j) = a} :=
      funext fun a => satc_eq G ℓ L c x a
    rw [this]
  rw [h1]
  have hD0 : (0 : ℝ) ≤ D G ℓ := Nat.cast_nonneg _
  have hgood : ∀ h : Fin (2 * M G), (∑ s : Fin L → Fin (D G ℓ),
      ((univ.sup fun a => #{j : Fin L | Fh G ℓ c h (s j) = a} : ℕ) : ℝ)) ≤ L * (D G ℓ : ℝ) ^ L := by
    intro h
    calc _ ≤ ∑ _s : Fin L → Fin (D G ℓ), (L : ℝ) := sum_le_sum fun s _ => by
          have : (univ.sup fun a => #{j : Fin L | Fh G ℓ c h (s j) = a}) ≤ L :=
            Finset.sup_le fun a _ => le_trans (card_le_univ _) (by simp)
          exact_mod_cast this
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hbad : ∀ h : Fin (2 * M G), (mult G ℓ c h : ℝ) < r' * D G ℓ → (∑ s : Fin L → Fin (D G ℓ),
      ((univ.sup fun a => #{j : Fin L | Fh G ℓ c h (s j) = a} : ℕ) : ℝ)) ≤
        (D G ℓ : ℝ) ^ L * (1 + L * L * r') := by
    intro h hh
    have := sum_maxmult_le hN hL (Fh G ℓ c h) (mult G ℓ c h)
      (fun a => le_sup (f := fun a => #{i : Fin (D G ℓ) | Fh G ℓ c h i = a}) (mem_univ a))
    have h2 : (∑ s : Fin L → Fin (D G ℓ),
        ((univ.sup fun a => #{j : Fin L | Fh G ℓ c h (s j) = a} : ℕ) : ℝ)) ≤
        (D G ℓ : ℝ) ^ L + L * L * (D G ℓ * mult G ℓ c h * (D G ℓ : ℝ) ^ (L - 2)) := by
      exact_mod_cast this
    have hDL : (D G ℓ : ℝ) * (D G ℓ : ℝ) * (D G ℓ : ℝ) ^ (L - 2) = (D G ℓ : ℝ) ^ L := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    have h3 : (D G ℓ : ℝ) * mult G ℓ c h * (D G ℓ : ℝ) ^ (L - 2) ≤ r' * (D G ℓ : ℝ) ^ L := by
      rw [← hDL]
      have : (0 : ℝ) ≤ (D G ℓ : ℝ) * (D G ℓ : ℝ) ^ (L - 2) := by positivity
      nlinarith
    calc _ ≤ _ := h2
      _ ≤ (D G ℓ : ℝ) ^ L + L * L * (r' * (D G ℓ : ℝ) ^ L) := by
          have : (0 : ℝ) ≤ L * L := by positivity
          nlinarith
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not univ (fun h => r' * D G ℓ ≤ mult G ℓ c h)]
  apply add_le_add
  · calc _ ≤ ∑ _h ∈ univ.filter (fun h => r' * D G ℓ ≤ mult G ℓ c h), L * (D G ℓ : ℝ) ^ L :=
          sum_le_sum fun h _ => hgood h
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · calc _ ≤ ∑ _h ∈ univ.filter (fun h => ¬ r' * D G ℓ ≤ mult G ℓ c h),
          (D G ℓ : ℝ) ^ L * (1 + L * L * r') := sum_le_sum fun h hh => hbad h (by
            simp only [mem_filter, mem_univ, true_and, not_le] at hh; exact hh)
      _ ≤ ∑ _h : Fin (2 * M G), (D G ℓ : ℝ) ^ L * (1 + L * L * r') := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro h _ _
          positivity
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end copies

end IC32

end

-- ===== Solutions/IC32H.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 5: from heavy copies to heavy vertex labels -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section heavy
variable (G : UGInst) (ℓ : ℕ) (c : Fin G.n → Fin G.N)

lemma card_idx_P (P : Fin (2 * M G) → Bool) (u : Fin G.n) :
    #{k : Fin (dg G u) | P ((Hl G u).get k) = true} ≤ #{g | hsrc G g = u ∧ P g = true} := by
  refine card_le_card_of_injOn (fun k => (Hl G u).get k) ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk ⊢
    exact ⟨(mem_Hl G).mp (List.get_mem _ _), hk⟩
  · intro k _ k' _ hkk
    exact (show (Hl G u).Nodup from (List.nodup_finRange _).filter _).get_inj_iff.mp hkk

lemma card_slot_P (P : Fin (2 * M G) → Bool) (h : Fin (2 * M G)) :
    #{i : Fin (D G ℓ) | P (phi G ℓ h i) = true} ≤
      #{g | hsrc G g = hsrc G h ∧ P g = true} * (D G ℓ / dg G (hsrc G h) + 1) := by
  unfold phi
  set u := hsrc G h
  set d := dg G u
  have hd : 0 < d := dg_pos G h
  rw [card_eq_sum_card_fiberwise (f := fun i : Fin (D G ℓ) => (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d))
    (t := univ.filter fun k : Fin d => P ((Hl G u).get k) = true)]
  · calc _ ≤ ∑ k ∈ univ.filter (fun k : Fin d => P ((Hl G u).get k) = true), (D G ℓ / d + 1) := by
          refine sum_le_sum fun k _ => le_trans (card_le_card ?_) (card_mod_le hd k.val)
          intro i hi
          simp only [mem_filter, mem_univ, true_and, Fin.ext_iff] at hi ⊢
          exact hi.2
      _ = _ := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_idx_P G P u)
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    exact hi

/-- number of half-edges leaving `u` satisfied by giving `u` the label `a` (targets labelled by `c`) -/
def cnt (u : Fin G.n) (a : Fin G.N) : ℕ := #{g | hsrc G g = u ∧ hp G g a = c (htgt G g)}

/-- best such number at `u` -/
def best (u : Fin G.n) : ℕ := univ.sup (cnt G c u)

lemma dg_le_D (hℓ : 1 ≤ ℓ) (u : Fin G.n) : dg G u ≤ D G ℓ := by
  rw [dg_eq]
  calc _ ≤ #(univ : Finset (Fin (2 * M G))) := card_le_univ _
    _ = 2 * M G := by simp
    _ ≤ 2 * ℓ * M G := by nlinarith
    _ = D G ℓ := rfl

lemma heavy_copy (hN : 0 < G.N) (hℓ : 1 ≤ ℓ) (r' : ℝ) (h : Fin (2 * M G))
    (hh : r' * D G ℓ ≤ mult G ℓ c h) : r' * dg G (hsrc G h) / 2 ≤ best G c (hsrc G h) := by
  haveI : Nonempty (Fin G.N) := ⟨⟨0, hN⟩⟩
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup (univ : Finset (Fin G.N)) univ_nonempty
    (fun a => #{i : Fin (D G ℓ) | Fh G ℓ c h i = a})
  have h1 : mult G ℓ c h = #{i : Fin (D G ℓ) | Fh G ℓ c h i = a} := ha
  have h2 : #{i : Fin (D G ℓ) | Fh G ℓ c h i = a} =
      #{i : Fin (D G ℓ) | (fun g => decide (hp G g a = c (htgt G g))) (phi G ℓ h i) = true} := by
    congr 1; apply Finset.filter_congr; intro i _
    simp only [Fh, decide_eq_true_eq]; rw [Equiv.symm_apply_eq, eq_comm]
  have h3 := card_slot_P G ℓ (fun g => decide (hp G g a = c (htgt G g))) h
  have h3' : #{g | hsrc G g = hsrc G h ∧ (fun g => decide (hp G g a = c (htgt G g))) g = true} =
      cnt G c (hsrc G h) a := by
    unfold cnt; congr 1; apply Finset.filter_congr; intro g _; simp only [decide_eq_true_eq]
  have h4 : cnt G c (hsrc G h) a ≤ best G c (hsrc G h) :=
    le_sup (f := cnt G c (hsrc G h)) (mem_univ a)
  set d := dg G (hsrc G h) with hd_def
  have hd : 0 < d := dg_pos G h
  have hdD : d ≤ D G ℓ := dg_le_D G ℓ hℓ _
  have h5 : (mult G ℓ c h : ℝ) ≤ best G c (hsrc G h) * ((D G ℓ / d : ℕ) + 1 : ℝ) := by
    rw [h1, h2]
    have : #{i : Fin (D G ℓ) | (fun g => decide (hp G g a = c (htgt G g))) (phi G ℓ h i) = true} ≤
        best G c (hsrc G h) * (D G ℓ / d + 1) := le_trans h3 (h3' ▸ Nat.mul_le_mul_right _ h4)
    exact_mod_cast this
  have h6 : ((D G ℓ / d : ℕ) : ℝ) * d ≤ D G ℓ := by
    exact_mod_cast Nat.div_mul_le_self _ _
  have h7 : (d : ℝ) ≤ D G ℓ := by exact_mod_cast hdD
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : (0 : ℝ) ≤ best G c (hsrc G h) := Nat.cast_nonneg _
  -- r' D ≤ best (D/d + 1) ⇒ r' D d ≤ best (D + d) ≤ 2 best D
  have h8 : r' * D G ℓ * d ≤ 2 * best G c (hsrc G h) * D G ℓ := by
    have := mul_le_mul_of_nonneg_right (le_trans hh h5) hdpos.le
    nlinarith
  have hDpos : (0 : ℝ) < D G ℓ := lt_of_lt_of_le hdpos h7
  have h9 : r' * d ≤ 2 * best G c (hsrc G h) := by
    by_contra hc; push_neg at hc; nlinarith
  linarith

lemma sum_best (hN : 0 < G.N) (hℓ : 1 ≤ ℓ) (r' : ℝ) (hr' : 0 ≤ r') :
    r' / 2 * #{h | r' * D G ℓ ≤ mult G ℓ c h} ≤ ∑ u, (best G c u : ℝ) := by
  classical
  set Gd := univ.filter (fun h : Fin (2 * M G) => r' * D G ℓ ≤ mult G ℓ c h)
  have hc : (#Gd : ℝ) = ∑ u, (#{h ∈ Gd | hsrc G h = u} : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := hsrc G) (t := univ) (fun _ _ => mem_univ _)]
    push_cast; rfl
  rw [hc, mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : ∃ h ∈ Gd, hsrc G h = u
  · obtain ⟨h, hG, rfl⟩ := hu
    have hb := heavy_copy G ℓ c hN hℓ r' h (by simpa [Gd] using hG)
    have : #{h' ∈ Gd | hsrc G h' = hsrc G h} ≤ dg G (hsrc G h) := by
      rw [dg_eq]; exact card_le_card fun g hg => by simp only [mem_filter] at hg ⊢; exact ⟨mem_univ _, hg.2⟩
    have : (#{h' ∈ Gd | hsrc G h' = hsrc G h} : ℝ) ≤ dg G (hsrc G h) := by exact_mod_cast this
    nlinarith
  · push_neg at hu
    have : #{h ∈ Gd | hsrc G h = u} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact hu
    rw [this]; simp

end heavy

end IC32

end

-- ===== Solutions/IC32I.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness, part 6: a random cut turns heavy labels into a good labeling -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

lemma countP_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun e => if p e = true then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.countP_cons, ih]; simp [add_comm]

section mix
variable (G : UGInst)

lemma len_filter_eq (p : Fin G.n × Fin G.n × Equiv.Perm (Fin G.N) → Bool) :
    (G.edges.filter p).length = #{j : Fin (M G) | p (G.edges.get j) = true} := by
  rw [← List.countP_eq_length_filter, card_filter]
  have := Fin.sum_univ_fun_getElem G.edges (fun e => if p e = true then 1 else 0)
  simp only [List.get_eq_getElem]
  rw [this, countP_sum]

variable (lab : Fin G.n → Fin G.N)

lemma satFrac_eq : G.satFrac lab = (#{j | ¬ unsat G lab j} : ℝ) / M G := by
  unfold UGInst.satFrac
  rw [len_filter_eq]
  congr 3
  apply Finset.filter_congr; intro j _
  simp only [decide_eq_true_eq, ne_eq, not_not]

lemma satFrac_le_val : G.satFrac lab ≤ G.val :=
  le_ciSup (Set.finite_range _).bddAbove lab

lemma notbad_card : #{g | ¬ bad G lab g} = 2 * #{j | ¬ unsat G lab j} := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * M G)))) (fun g => bad G lab g)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (M G)))) (fun j => unsat G lab j)
  have h3 := card_bad G lab
  simp only [card_univ, Fintype.card_fin] at h1 h2
  omega

lemma yes_lab (hN : 0 < G.N) (hM : 0 < M G) (η : ℝ) (hv : 1 - η ≤ G.val) :
    ∃ lab : Fin G.n → Fin G.N, (#{j | unsat G lab j} : ℝ) ≤ η * M G := by
  haveI : Nonempty (Fin G.n → Fin G.N) := ⟨fun _ => ⟨0, hN⟩⟩
  obtain ⟨lab, hlab⟩ := exists_eq_ciSup_of_finite (f := fun lab : Fin G.n → Fin G.N => G.satFrac lab)
  refine ⟨lab, ?_⟩
  have h1 : 1 - η ≤ (#{j | ¬ unsat G lab j} : ℝ) / M G := by
    rw [← satFrac_eq]; exact hv.trans (le_of_eq hlab.symm)
  have hMr : (0 : ℝ) < M G := by exact_mod_cast hM
  rw [le_div_iff₀ hMr] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (M G)))) (fun j => unsat G lab j)
  simp only [card_univ, Fintype.card_fin] at h2
  have h3 : (#{j | unsat G lab j} : ℝ) + #{j | ¬ unsat G lab j} = M G := by exact_mod_cast h2
  linarith

lemma src_ne_tgt (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1) (g : Fin (2 * M G)) : hsrc G g ≠ htgt G g := by
  have := hloop _ (List.get_mem G.edges (hj G g))
  unfold hsrc htgt
  split_ifs
  · exact this
  · exact this.symm

lemma mixing (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1) (c aa : Fin G.n → Fin G.N) :
    ∃ lab : Fin G.n → Fin G.N,
      #{g | hp G g (aa (hsrc G g)) = c (htgt G g)} ≤ 4 * #{g | ¬ bad G lab g} := by
  set W := univ.filter fun g : Fin (2 * M G) => hp G g (aa (hsrc G g)) = c (htgt G g) with hW
  by_cases hW0 : W = ∅
  · exact ⟨c, by rw [hW0]; simp⟩
  obtain ⟨g0, hg0⟩ := nonempty_iff_ne_empty.mpr hW0
  have hn : 2 ≤ G.n := by
    have := src_ne_tgt G hloop g0
    have h1 := (hsrc G g0).isLt
    have h2 := (htgt G g0).isLt
    by_contra hc
    exact this (Fin.ext (by omega))
  let labS : (Fin G.n → Fin 2) → Fin G.n → Fin G.N := fun S u => if S u = 1 then aa u else c u
  have key : ∀ S : Fin G.n → Fin 2, ∀ g, g ∈ W → S (hsrc G g) = 1 → S (htgt G g) = 0 →
      ¬ bad G (labS S) g := by
    intro S g hg h1 h0
    simp only [hW, mem_filter, mem_univ, true_and] at hg
    simp only [bad, labS, h1, h0, if_true, ne_eq, not_not]
    simpa using hg
  have hcount : ∀ g, g ∈ W →
      #{S : Fin G.n → Fin 2 | S (hsrc G g) = 1 ∧ S (htgt G g) = 0} = 2 ^ (G.n - 2) := by
    intro g _
    rw [card_pair (src_ne_tgt G hloop g) (fun a b : Fin 2 => a = 1 ∧ b = 0)]
    have : #{p : Fin 2 × Fin 2 | p.1 = 1 ∧ p.2 = 0} = 1 := by decide
    rw [this, one_mul]
  have hsum : #W * 2 ^ (G.n - 2) ≤ ∑ S : Fin G.n → Fin 2, #{g | ¬ bad G (labS S) g} := by
    calc #W * 2 ^ (G.n - 2) = ∑ g ∈ W, #{S : Fin G.n → Fin 2 | S (hsrc G g) = 1 ∧ S (htgt G g) = 0} := by
          rw [sum_congr rfl hcount, sum_const, smul_eq_mul]
      _ ≤ ∑ g ∈ W, #{S : Fin G.n → Fin 2 | ¬ bad G (labS S) g} := by
          refine sum_le_sum fun g hg => card_le_card fun S hS => ?_
          simp only [mem_filter, mem_univ, true_and] at hS ⊢
          exact key S g hg hS.1 hS.2
      _ ≤ ∑ g, #{S : Fin G.n → Fin 2 | ¬ bad G (labS S) g} :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = ∑ S : Fin G.n → Fin 2, #{g | ¬ bad G (labS S) g} := by
          simp only [card_filter]; exact Finset.sum_comm
  have hpow : (2 : ℕ) ^ G.n = 4 * 2 ^ (G.n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hle : ∑ _S : Fin G.n → Fin 2, #W ≤ ∑ S : Fin G.n → Fin 2, 4 * #{g | ¬ bad G (labS S) g} := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
      ← mul_sum, hpow]
    nlinarith
  obtain ⟨S, -, hS⟩ := exists_le_of_sum_le univ_nonempty hle
  exact ⟨labS S, hS⟩

end mix

end IC32

end

-- ===== Solutions/IC32J.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev §3 soundness: the NO case of Theorem 3.2 -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

section nomain
variable (G : UGInst) (ℓ L : ℕ)

lemma card_W (c aa : Fin G.n → Fin G.N) :
    #{g | hp G g (aa (hsrc G g)) = c (htgt G g)} = ∑ u, cnt G c u (aa u) := by
  rw [card_eq_sum_card_fiberwise (f := hsrc G) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun u _ => ?_
  unfold cnt
  congr 1; ext g
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩

theorem no_main (hN : 0 < G.N) (hM : 0 < M G) (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1)
    (hℓ : 1 ≤ ℓ) (hL : 2 ≤ L) (t : ℕ) (ht1 : 1 ≤ t) (r : ℝ) (hr : 0 < r)
    (hℓr : 4 ≤ r * (2 * ℓ)) (hLr : 8 * (t : ℝ) ^ 2 ≤ r * L)
    (hval : G.val < r * (r / (8 * (t : ℝ) ^ 2 * L)) / (16 * (t : ℝ) ^ 2))
    (Lt : Fin (nX G ℓ L) → Finset (Fin G.N)) (ht : ∀ x, (Lt x).card ≤ t)
    (C : Finset (Fin (nX G ℓ L))) (hCsize : r * (nX G ℓ L) ≤ C.card) :
    ¬ AllSat G ℓ L Lt C := by
  intro hC
  obtain ⟨c, hc⟩ := many_sat G ℓ L t Lt C hN ht1 ht hC
  set T : ℝ := (t : ℝ) ^ 2 with hT
  have hT1 : 1 ≤ T := by rw [hT]; have : (1 : ℝ) ≤ t := by exact_mod_cast ht1
                         nlinarith
  have hLpos : (0 : ℝ) < L := by have : (2 : ℝ) ≤ L := by exact_mod_cast hL
                                 linarith
  set r' : ℝ := r / (8 * T * L) with hr'
  have hr'0 : 0 ≤ r' := by positivity
  have hs := sum_msat G ℓ L c hN hL r' hr'0
  set g : ℝ := ((#{h | r' * D G ℓ ≤ mult G ℓ c h} : ℕ) : ℝ) with hg
  set P : ℝ := (D G ℓ : ℝ) ^ L with hP
  have hMr : (1 : ℝ) ≤ M G := by exact_mod_cast hM
  have hDge : (2 * ℓ : ℝ) ≤ D G ℓ := by
    have : 2 * ℓ * 1 ≤ D G ℓ := by unfold D; exact Nat.mul_le_mul_left _ hM
    exact_mod_cast (by simpa using this)
  have hD1 : (1 : ℝ) ≤ D G ℓ := by
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hPD : (D G ℓ : ℝ) ≤ P := by
    rw [hP]; calc (D G ℓ : ℝ) = (D G ℓ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hD1 (by omega)
  have hrP : 4 ≤ r * P := by nlinarith
  have hPpos : 0 < P := by linarith
  have hnX : ((nX G ℓ L : ℕ) : ℝ) = 2 * M G * P := by rw [hP]; push_cast; ring
  rw [hnX] at hCsize
  -- combine
  have h1 : (L : ℝ) * (r * (2 * M G * P)) - 2 * M G * L ≤
      T * (g * L * P + 2 * M G * (P * (1 + L * L * r'))) := by
    have hCL : (L : ℝ) * (r * (2 * M G * P)) ≤ L * C.card := mul_le_mul_of_nonneg_left hCsize hLpos.le
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ T)
    linarith
  have h2 : 2 * (M G : ℝ) * L * 4 ≤ 2 * M G * L * (r * P) :=
    mul_le_mul_of_nonneg_left hrP (by positivity)
  have h3 : 2 * T * M G * P * 4 ≤ r * L * M G * P := by
    have := mul_le_mul_of_nonneg_right hLr (by positivity : (0 : ℝ) ≤ M G * P)
    nlinarith
  have h4 : 2 * T * M G * P * L * L * r' = M G * P * L * r / 4 := by
    rw [hr']; field_simp; ring
  have h5 : r * M G * (L * P) ≤ T * g * (L * P) := by nlinarith
  have hgood : r * M G ≤ T * g := le_of_mul_le_mul_right h5 (by positivity)
  -- heavy vertex labels
  have hb := sum_best G ℓ c hN hℓ r' hr'0
  haveI : Nonempty (Fin G.N) := ⟨⟨0, hN⟩⟩
  have hex : ∀ u, ∃ a, cnt G c u a = best G c u := fun u => by
    obtain ⟨a, -, ha⟩ := exists_mem_eq_sup (univ : Finset (Fin G.N)) univ_nonempty (cnt G c u)
    exact ⟨a, ha.symm⟩
  choose aa haa using hex
  obtain ⟨lab, hlab⟩ := mixing G hloop c aa
  rw [card_W, notbad_card] at hlab
  have hW : (∑ u, (best G c u : ℝ)) ≤ 8 * #{j | ¬ unsat G lab j} := by
    have : ∑ u, best G c u ≤ 8 * #{j | ¬ unsat G lab j} := by
      simp only [haa] at hlab; omega
    exact_mod_cast this
  have hv := satFrac_le_val G lab
  rw [satFrac_eq] at hv
  have hMpos : (0 : ℝ) < M G := by linarith
  have hsat : r' / 2 * g ≤ 8 * M G * G.val := by
    have : (#{j | ¬ unsat G lab j} : ℝ) ≤ M G * G.val := by
      rw [div_le_iff₀ hMpos] at hv; linarith
    linarith
  -- r' r M / (2T) ≤ r'/2 g ≤ 8 M val
  have h6 : r' * (r * M G) ≤ r' * (T * g) := mul_le_mul_of_nonneg_left hgood hr'0
  have h7 : r * r' / (16 * T) ≤ G.val := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have : r * (r / (8 * (t : ℝ) ^ 2 * L)) / (16 * (t : ℝ) ^ 2) = r * r' / (16 * T) := by rw [hr', hT]
  linarith

end nomain

end IC32

end

-- ===== Solutions/IC32K.lean =====
section

set_option autoImplicit false

/-! # Khot–Regev Theorem 3.2: the gap of the cover construction -/

namespace IC32

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover Finset

theorem cover_yes_main (G : UGInst) (ℓ L : ℕ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ L) (hN : 0 < G.N)
    (hM : 0 < G.edges.length) (η : ℝ) (hv : 1 - η ≤ G.val) :
    ∃ (lab : Fin (H G ℓ L).n → Fin (H G ℓ L).N) (X' : Finset (Fin (H G ℓ L).n)),
      (1 - 2 * L * η) * (H G ℓ L).n ≤ X'.card ∧
      ∀ e ∈ (H G ℓ L).edges, e.1 ∈ X' → e.2.1 ∈ X' → e.2.2 (lab e.1) = lab e.2.1 := by
  obtain ⟨lab, hlab⟩ := yes_lab G hN hM η hv
  exact yes_main G ℓ L lab hℓ hL η hlab

theorem cover_no_main (G : UGInst) (ℓ L t : ℕ) (r : ℝ) (hN : 0 < G.N) (hM : 0 < G.edges.length)
    (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1) (hℓ : 1 ≤ ℓ) (hL : 2 ≤ L) (ht : 1 ≤ t) (hr : 0 < r)
    (hℓr : 2 ≤ r * ℓ) (hLr : 8 * (t : ℝ) ^ 2 ≤ r * L)
    (hv : G.val < r ^ 2 / (128 * (t : ℝ) ^ 4 * L)) :
    ∀ Lt : Fin (H G ℓ L).n → Finset (Fin (H G ℓ L).N), (∀ y, (Lt y).card ≤ t) →
      ∀ X' : Finset (Fin (H G ℓ L).n), r * (H G ℓ L).n ≤ X'.card →
        ∃ e ∈ (H G ℓ L).edges, e.1 ∈ X' ∧ e.2.1 ∈ X' ∧ ∀ a ∈ Lt e.1, e.2.2 a ∉ Lt e.2.1 := by
  intro Lt hLt X' hX'
  by_contra hcon
  push_neg at hcon
  have hval : G.val < r * (r / (8 * (t : ℝ) ^ 2 * L)) / (16 * (t : ℝ) ^ 2) := by
    have : r * (r / (8 * (t : ℝ) ^ 2 * L)) / (16 * (t : ℝ) ^ 2) = r ^ 2 / (128 * (t : ℝ) ^ 4 * L) := by
      field_simp; ring
    rw [this]; exact hv
  exact no_main G ℓ L hN hM hloop hℓ hL t ht r hr (by linarith) hLr hval Lt hLt X' hX'
    (fun e he h1 h2 => hcon e he h1 h2)

end IC32

end

open IdentifyControl IdentifyControl.KR.Cover

theorem solution (G : UGInst) (ℓ L t : ℕ) (r : ℝ) (hN : 0 < G.N) (hM : 0 < G.edges.length)
    (hloop : ∀ e ∈ G.edges, e.1 ≠ e.2.1) (hℓ : 1 ≤ ℓ) (hL : 2 ≤ L) (ht : 1 ≤ t) (hr : 0 < r)
    (hℓr : 2 ≤ r * ℓ) (hLr : 8 * (t : ℝ) ^ 2 ≤ r * L)
    (hv : G.val < r ^ 2 / (128 * (t : ℝ) ^ 4 * L)) :
    ∀ Lt : Fin (H G ℓ L).n → Finset (Fin (H G ℓ L).N), (∀ y, (Lt y).card ≤ t) →
      ∀ X' : Finset (Fin (H G ℓ L).n), r * (H G ℓ L).n ≤ X'.card →
        ∃ e ∈ (H G ℓ L).edges, e.1 ∈ X' ∧ e.2.1 ∈ X' ∧ ∀ a ∈ Lt e.1, e.2.2 a ∉ Lt e.2.1 :=
  IC32.cover_no_main G ℓ L t r hN hM hloop hℓ hL ht hr hℓr hLr hv
