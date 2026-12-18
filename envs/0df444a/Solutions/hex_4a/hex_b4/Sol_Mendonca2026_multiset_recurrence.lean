-- Prove2me | solution 1 for Mendonca2026.multiset_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:49:57.550488+00:00
-- url     : https://prove2.me/submissions/ff81b3b1-1521-42e7-a71b-0d0ac0c3180d

import Theorems.hex_4e.hex_fb.Thm_Mendonca2026_root_plus
import Theorems.hex_01.hex_25.Thm_Mendonca2026_defect_zero
import Theorems.hex_89.hex_7e.Thm_Mendonca2026_val_modEq
import Theorems.hex_ed.hex_52.Thm_Mendonca2026_val_bounds
import Mathlib

open Mendonca2026
open Finset hiding slice val

private def mass {α : Type} (d : α → ℕ) : Multiset α →+ ℕ where
  toFun s := (s.map d).sum
  map_zero' := by simp
  map_add' := by simp

private def slice {α : Type} (d : α → ℕ) (k : ℕ) : Multiset α →+ Multiset α where
  toFun s := s.filter (fun x => d x = k)
  map_zero' := by simp
  map_add' := by simp [Multiset.filter_add]

private lemma slice_apply {α : Type} (d : α → ℕ) (k : ℕ) (s : Multiset α) :
    slice d k s = s.filter (fun x => d x = k) := rfl

private lemma partition_mass {α : Type} (d : α → ℕ) (j : ℕ) (s : Multiset α)
    (hs : mass d s = j) :
    (∑ i : Fin (j+1), slice d i.val s) = s := by
  classical
  ext x
  rw [Multiset.count_sum']
  have off (i : Fin (j+1)) (hi : d x ≠ i.val) : (slice d i.val s).count x = 0 := by
    simp [slice_apply, hi]
  by_cases hx : x ∈ s
  · have hle : d x ≤ j := hs ▸ (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem d hx))
    let i : Fin (j+1) := ⟨d x, by omega⟩
    rw [sum_eq_single_of_mem i (mem_univ _) (fun b _ hb => off b (fun e => hb (Fin.ext e.symm)))]
    simp [slice_apply, i]
  · rw [Multiset.count_eq_zero_of_notMem hx]
    exact sum_eq_zero fun i _ => by simp [slice_apply, hx]

private lemma mass_slice {α : Type} (d : α → ℕ) (i : ℕ) (s : Multiset α)
    (hs : ∀ x ∈ s, d x = i) : mass d s = i * s.card := by
  change (s.map d).sum = _
  rw [Multiset.map_congr (g := fun _ => i) rfl hs]
  simp [mul_comm]

private lemma count_multisets {α : Type} [Fintype α] [DecidableEq α]
    (q j : ℕ) (d : α → ℕ) (h0 : Fintype.card {x // d x = 0} = 1) :
    #{s : Sym α q | mass d s.1 = j} =
      ∑ m ∈ univ.filter (fun m : Fin j → Fin (j+1) =>
        ∑ a, (a.val + 1) * (m a).val = j ∧ ∑ a, (m a).val ≤ q),
        ∏ a, Nat.multichoose (Fintype.card {x // d x = a.val+1}) (m a).val := by
  let profile (s : Sym α q) (a : Fin j) : Fin (j+1) :=
    ⟨min (slice d (a.val+1) s.1).card j, by omega⟩
  have stats (s : Sym α q) (hs : mass d s.1 = j) :
      (∑ a : Fin j, (a.val+1) * (slice d (a.val+1) s.1).card) = j ∧
      (slice d 0 s.1).card + (∑ a : Fin j, (slice d (a.val+1) s.1).card) = q ∧
      ∀ a : Fin j, (profile s a).val = (slice d (a.val+1) s.1).card := by
    have h := partition_mass d j s.1 hs
    have he := congrArg (mass d) h
    rw [map_sum, hs, Fin.sum_univ_succ] at he
    have H (i : ℕ) : mass d (slice d i s.1) = i * (slice d i s.1).card :=
      mass_slice d i _ (fun _ hx => (Multiset.mem_filter.mp hx).2)
    simp only [H, Fin.val_zero, Fin.val_succ, zero_mul, zero_add] at he
    have hc := congrArg Multiset.card h
    rw [Multiset.card_sum, Fin.sum_univ_succ, s.2] at hc
    refine ⟨he, hc, fun a => min_eq_left ?_⟩
    apply le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos a.val))
    exact le_trans (single_le_sum (f := fun b : Fin j => (b.val+1) * (slice d (b.val+1) s.1).card)
      (fun _ _ => Nat.zero_le _) (mem_univ a)) he.le
  rw [card_eq_sum_card_fiberwise (s := {s : Sym α q | mass d s.1 = j}) (f := profile) (t := univ.filter (fun m : Fin j → Fin (j+1) =>
        ∑ a, (a.val + 1) * (m a).val = j ∧ ∑ a, (m a).val ≤ q)) (by
    intro s hs
    obtain ⟨he, hc, hp⟩ := stats s (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, by simp_rw [hp]; exact ⟨he, by omega⟩⟩)]
  apply sum_congr rfl
  intro m hm
  obtain ⟨he, hq⟩ := (mem_filter.mp hm).2
  let n : Fin (j+1) → ℕ := Fin.cases (q - ∑ a, (m a).val) (fun a => (m a).val)
  have hn : ∑ i, n i = q := by simp [Fin.sum_univ_succ, n, Nat.sub_add_cancel hq]
  have hw : ∑ i, i.val * n i = j := by simpa [Fin.sum_univ_succ, n] using he
  let B (i : Fin (j+1)) := Sym {x // d x = i.val} (n i)
  have hB : Fintype.card (∀ i, B i) = ∏ a, Nat.multichoose (Fintype.card {x // d x = a.val+1}) (m a).val := by
    have cb (i : Fin (j+1)) : Fintype.card (B i) =
        (Fintype.card {x // d x = i.val}).multichoose (n i) :=
      Sym.card_sym_eq_multichoose _ _
    rw [Fintype.card_pi, Fin.prod_univ_succ]
    simp only [cb, n, Fin.val_zero, Fin.val_succ, Fin.cases_zero, Fin.cases_succ]
    exact (congrArg (· * _) ((congrArg (fun k => Nat.multichoose k (q - ∑ a, (m a).val)) h0).trans
      (Nat.multichoose_one _))).trans (one_mul _)
  rw [← hB, ← card_univ]
  let part (b : ∀ i, B i) (i : Fin (j+1)) := (b i).1.map Subtype.val
  have pc (b : ∀ i, B i) (i : Fin (j+1)) : (part b i).card = n i := by
    rw [show part b i = _ from rfl, Multiset.card_map, (b i).2]
  have pv (b : ∀ i, B i) (i : Fin (j+1)) : ∀ x ∈ part b i, d x = i.val := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact y.2
  let join (b : ∀ i, B i) : Sym α q := ⟨∑ i, part b i, by rw [Multiset.card_sum]; simp_rw [pc]; exact hn⟩
  have jm (b : ∀ i, B i) : mass d (join b).1 = j := by
    change mass d (∑ i, part b i) = j
    rw [map_sum]
    refine Eq.trans ?_ hw
    apply sum_congr rfl
    intro i _
    rw [mass_slice d i.val _ (pv b i), pc]
  have js (b : ∀ i, B i) (i : Fin (j+1)) : slice d i.val (join b).1 = part b i := by
    change slice d i.val (∑ k, part b k) = _
    rw [map_sum, sum_eq_single_of_mem i (mem_univ _)]
    · exact Multiset.filter_eq_self.mpr (pv b i)
    · intro k _ hki
      exact Multiset.filter_eq_nil.mpr (fun x hx e => hki (Fin.ext ((pv b k x hx).symm.trans e)))
  symm
  refine card_bij (fun b _ => join b) ?_ ?_ ?_
  · intro b _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, jm b⟩, ?_⟩
    funext a
    apply Fin.ext
    rw [(stats _ (jm b)).2.2]
    change (slice d a.succ.val (join b).1).card = _
    rw [js, pc]
    simp [n]
  · intro b _ c _ h
    funext i
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    change part b i = part c i
    rw [← js, ← js, h]
  · intro s hs
    obtain ⟨hs, hp⟩ := mem_filter.mp hs
    have hs' := (mem_filter.mp hs).2
    obtain ⟨_, hc, hprof⟩ := stats s hs'
    rw [hp] at hprof
    have sz (i : Fin (j+1)) : (slice d i.val s.1).card = n i := by
      cases i using Fin.cases with
      | zero =>
        simp only [n, Fin.cases_zero, Fin.val_zero, hprof]
        omega
      | succ a => simpa [n] using (hprof a).symm
    let b (i : Fin (j+1)) : B i :=
      ⟨(slice d i.val s.1).attach.map (fun x => ⟨x.val, by
        have hx : x.val ∈ s.1.filter (fun y => d y = i.val) := x.property
        exact (Multiset.mem_filter.mp hx).2⟩),
        by rw [Multiset.card_map, Multiset.card_attach, sz]⟩
    refine ⟨b, mem_univ _, Sym.ext ?_⟩
    change (∑ i, part b i) = s.1
    exact (sum_congr rfl (g := fun i : Fin (j+1) => slice d i.val s.1) (fun i _ => by
      simp [part, b])).trans (partition_mass d j _ hs')

theorem solution (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) :
    A q (N + 1) j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin j → Fin (j + 1) =>
          ∑ a, (a.val + 1) * (m a).val = j ∧ ∑ a, (m a).val ≤ q),
        ∏ a, Nat.multichoose (A q N (a.val + 1)) (m a).val := by
  have hq' : 1 ≤ q := by omega
  have hp : 0 < q - 1 := by omega
  let d (x : Cls q N) := (q ^ N - val q N x) / (q - 1)
  have hd (x : Cls q N) : val q N x + (q-1) * d x = q ^ N := by
    have hmod : q ≡ 1 [MOD q - 1] := Nat.modEq_iff_dvd.mpr (by
      rw [Nat.cast_one, show (1 : ℤ) - (q : ℤ) = -((q-1 : ℕ) : ℤ) by omega]; simp)
    have hh : q ^ N ≡ 1 [MOD q - 1] := by simpa using hmod.pow N
    have hv := ((val_modEq q N hq' x).trans hh.symm).dvd'
    exact (congrArg (val q N x + ·) (Nat.mul_div_cancel' hv)).trans (Nat.add_sub_of_le (val_bounds q N hq' x).2)
  have hc (k : ℕ) : Fintype.card {x // d x = k} = A q N k := by
    rw [Fintype.card_subtype, A]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, ← hd x, Nat.add_left_cancel_iff,
      Nat.mul_right_inj hp.ne', eq_comm]
  have hs (s : Multiset (Cls q N)) :
      (s.map (val q N)).sum + (q-1) * mass d s = s.card * q ^ N := by
    induction s using Multiset.induction_on with
    | empty => simp [mass]
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]
      rw [show mass d (a ::ₘ s) = d a + mass d s by
        change ((a ::ₘ s).map d).sum = _
        rw [Multiset.map_cons, Multiset.sum_cons]; rfl, mul_add]
      have := hd a
      omega
  have eq (s : Sym (Cls q N) q) : val q (N+1) (Op.plus, s) + (q-1) * j = q ^ (N+1) ↔ mass d s.1 = j := by
    have H := hs s.1
    rw [s.2] at H
    rw [val, pow_succ', ← H, Nat.add_left_cancel_iff, Nat.mul_right_inj hp.ne', eq_comm]
  trans #{s : Sym (Cls q N) q | mass d s.1 = j}
  · symm
    refine card_bij (fun s _ => (Op.plus, s)) ?_ ?_ ?_
    · exact fun s h => mem_filter.mpr ⟨mem_univ _, (eq s).mpr (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h => (Prod.mk.inj h).2
    · rintro ⟨op,s⟩ h
      have H := (mem_filter.mp h).2
      obtain rfl := root_plus q N j hq hj hjN op s H
      exact ⟨s, mem_filter.mpr ⟨mem_univ _, (eq s).mp H⟩, rfl⟩
  · simpa only [hc] using count_multisets q j d ((hc 0).trans (defect_zero q N hq))
