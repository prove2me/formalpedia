-- Prove2me | solution 1 for CatalanHashing.Dynamic.scan_interval_stacks
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T06:04:59.250152+00:00
-- url     : https://prove2.me/submissions/33f26a5f-b434-4741-819c-4d3898af1050

import Definitions.hex_fe.hex_9b.Def_CatalanHashing_Dynamic_Static

open CatalanHashing.Dynamic
open scoped Classical

private theorem distance_lt {m : ℕ} (a b : Fin m) : cdist a b < m :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

private theorem distance_shift {m : ℕ} (a : Fin m) (j : ℕ) (hj : j < m) :
    cdist a (shift a j) = j := by
  change (((a.val + j) % m) + m - a.val) % m = j
  by_cases h : a.val + j < m
  · rw [Nat.mod_eq_of_lt h]
    have hsum : a.val + j + m - a.val = j + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have hmod : (a.val + j) % m = a.val + j - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    rw [hmod]
    have hsum : a.val + j - m + m - a.val = j := by omega
    rw [hsum, Nat.mod_eq_of_lt hj]

private theorem shift_distance {m : ℕ} (a b : Fin m) : shift a (cdist a b) = b := by
  apply Fin.ext
  change (a.val + ((b.val + m - a.val) % m)) % m = b.val
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.val ≤ b.val
  · have hmod : (b.val + m - a.val) % m = b.val - a.val := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : b.val + m - a.val - m = b.val - a.val := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b.val + m - a.val < m)]
    rw [show a.val + (b.val + m - a.val) = b.val + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem shift_shift {m : ℕ} (t : Fin m) (i j : ℕ) :
    shift (shift t i) j = shift t (i + j) := by
  apply Fin.ext
  change (((t.val + i) % m) + j) % m = (t.val + (i + j)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Express a cyclic distance in the coordinates of a cut at `t`. -/
private theorem distance_from_cut {m : ℕ} (t a b : Fin m) :
    cdist a b =
      if cdist t a ≤ cdist t b then cdist t b - cdist t a
      else m + cdist t b - cdist t a := by
  let i := cdist t a
  let j := cdist t b
  have hi : i < m := distance_lt _ _
  have hj : j < m := distance_lt _ _
  change cdist a b = if i ≤ j then j - i else m + j - i
  by_cases h : i ≤ j
  · simp only [if_pos h]
    have he : shift a (j - i) = b := by
      calc
        shift a (j - i) = shift (shift t i) (j - i) := by rw [show shift t i = a from shift_distance _ _]
        _ = shift t j := by rw [shift_shift, show i + (j - i) = j by omega]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]
  · simp only [if_neg h]
    have he : shift a (m + j - i) = b := by
      calc
        shift a (m + j - i) = shift (shift t i) (m + j - i) := by
          rw [show shift t i = a from shift_distance _ _]
        _ = shift t (j + m) := by rw [shift_shift, show i + (m + j - i) = j + m by omega]
        _ = shift t j := by
          apply Fin.ext
          change (t.val + (j + m)) % m = (t.val + j) % m
          rw [← Nat.add_assoc, Nat.add_mod_right]
        _ = b := shift_distance _ _
    rw [← he, distance_shift _ _ (by omega)]

private theorem distance_self {m : ℕ} (t : Fin m) : cdist t t = 0 := by
  have ht := t.isLt
  simp [cdist, show t.val + m - t.val = m by omega]

private theorem distance_eq_zero {m : ℕ} {t d : Fin m} (h : cdist t d = 0) : d = t := by
  rw [← shift_distance t d, h]
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt t.isLt]

private theorem interval_ranks {m : ℕ} (t a e d : Fin m)
    (ht : ¬ cdist a t ≤ cdist a e) :
    cdist a d ≤ cdist a e ↔ cdist t a ≤ cdist t d ∧ cdist t d ≤ cdist t e := by
  have hta : 0 < cdist t a := by
    by_contra! h
    have ha := distance_eq_zero (Nat.eq_zero_of_le_zero h)
    subst a
    simp [distance_self] at ht
  have hae : cdist t a ≤ cdist t e := by
    by_contra! h
    rw [distance_from_cut t a t, distance_self, if_neg (by omega),
      distance_from_cut t a e, if_neg (by omega)] at ht
    omega
  rw [distance_from_cut t a e, if_pos hae, distance_from_cut t a d]
  split <;> have := distance_lt t e <;> omega

private theorem ordered_ext {ι : Type*} (lo : ι → ℕ) {u v : List ι}
    (hu : u.Pairwise (fun x y => lo y < lo x)) (hv : v.Pairwise (fun x y => lo y < lo x))
    (he : ∀ x, x ∈ u ↔ x ∈ v) : u = v :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b)) hu hv
    ((List.perm_ext_iff_of_nodup (hu.imp (S := fun a b => a ≠ b) (fun h e => Nat.lt_irrefl _ (e ▸ h)))
      (hv.imp (S := fun a b => a ≠ b) (fun h e => Nat.lt_irrefl _ (e ▸ h)))).mpr he)

private theorem max_head {ι : Type*} {lo : ι → ℕ} {l : List ι} {x : ι}
    (hs : l.Pairwise (fun a b => lo b < lo a)) (hx : x ∈ l)
    (hmax : ∀ y ∈ l, lo y ≤ lo x) : l.head? = some x := by
  cases l with
  | nil => cases hx
  | cons a l =>
    rcases List.mem_cons.mp hx with he | hm
    · simp [he]
    · exact ((not_lt_of_ge (hmax a (by simp))) ((List.pairwise_cons.mp hs).1 x hm)).elim

private theorem tail_iff {ι : Type*} {l : List ι} {x : ι} (hn : l.Nodup)
    (hh : l.head? = some x) (y : ι) : y ∈ l.tail ↔ y ∈ l ∧ y ≠ x := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hh
  have := (List.nodup_cons.mp hn).1
  simp only [List.tail_cons, List.mem_cons]
  by_cases h : y = x <;> simp_all

/-- Linearize at a free cell. At each scan boundary, order enclosing items from the
innermost interval to the outermost, keeping separate the items opened before the scan. -/
theorem solution {m : ℕ} {ι : Type*} (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x)
    (occ : Occupancy m ι) (hpl : IsPlacement len occ) (hnest : CatalanNesting len occ)
    (hempty : ∃ d, occ d = none) (t : Fin m) :
    ∃ V H : ℕ → List ι, V 0 = [] ∧
      ∀ n, (∀ d < n, occ (shift t d) ≠ none) →
        (V n ++ H n).Nodup ∧
        (∀ x, x ∈ V n ↔ ∃ a e, occ a = some (x, 0) ∧ occ e = some (x, len x - 1) ∧
          cdist t a < n ∧ n ≤ cdist t e) ∧
        (∀ w, (H n).head? = some w →
          (∃ a, occ a = some (w, 0) ∧ a ≠ t ∧ InInterval len occ w t) ∧
          (∃ e, occ e = some (w, len w - 1) ∧ n ≤ cdist t e) ∧
          ∀ w', w' ≠ w → (∃ a, occ a = some (w', 0) ∧ a ≠ t ∧ InInterval len occ w' t) →
            (∃ e, occ e = some (w', len w' - 1) ∧ n ≤ cdist t e) →
              StrictSubInterval len occ w w') ∧
        ∀ x j, occ (shift t n) = some (x, j) →
          (j = 0 → x ∉ V n ++ H n ∧ ∀ k < n, ∀ i, occ (shift t k) ≠ some (x, i)) ∧
          (0 < j → (V n ++ H n).head? = some x) ∧
          V (n+1) = (if len x = 1 then V n else if j = 0 then x :: V n
            else if j + 1 = len x then (V n).tail else V n) ∧
          H (n+1) = (if 0 < j ∧ j + 1 = len x ∧ V n = [] then (H n).tail else H n) := by
  classical
  obtain ⟨q,hq⟩ := hempty
  let pos := cdist q
  have pinj : Function.Injective pos := fun a b he => by
    simpa only [pos,shift_distance] using congrArg (shift q) he
  have first (x : ι) := hpl.2.1 x 0 (by have := hlen x; omega)
  have last (x : ι) := hpl.2.1 x (len x - 1) (by have := hlen x; omega)
  let a := fun x => (first x).choose
  let e := fun x => (last x).choose
  have ha (x : ι) : occ (a x) = some (x,0) := (first x).choose_spec.1
  have he (x : ι) : occ (e x) = some (x,len x - 1) := (last x).choose_spec.1
  have ua (x : ι) (d : Fin m) (hd : occ d = some (x,0)) : d = a x := (first x).choose_spec.2 d hd
  have ue (x : ι) (d : Fin m) (hd : occ d = some (x,len x-1)) : d = e x := (last x).choose_spec.2 d hd
  let lo := fun x => pos (a x)
  let hi := fun x => pos (e x)
  have ainj : Function.Injective a := by
    intro x y h
    have g := (ha x).symm.trans ((congrArg occ h).trans (ha y))
    exact (Prod.mk.inj (Option.some.inj g)).1
  have linj : Function.Injective lo := pinj.comp ainj
  have interval (x : ι) (d : Fin m) : InInterval len occ x d ↔ lo x ≤ pos d ∧ pos d ≤ hi x := by
    have hcut : ¬ cdist (a x) q ≤ cdist (a x) (e x) := fun h =>
      hnest.1 x q ⟨_,_,ha x,he x,h⟩ hq
    rw [← show (cdist (a x) d ≤ cdist (a x) (e x)) ↔ _ from interval_ranks q (a x) (e x) d hcut]
    constructor
    · rintro ⟨a',e',ha',he',h⟩
      rwa [ua _ _ ha', ue _ _ he'] at h
    · exact fun h => ⟨_,_,ha x,he x,h⟩
  have ordered (x : ι) : lo x ≤ hi x := ((interval x (e x)).mp ⟨_,_,ha x,he x,le_rfl⟩).1
  have part (x : ι) (i : ℕ) (d : Fin m) (hd : occ d = some (x,i)) : InInterval len occ x d := by
    refine ⟨_,_,ha x,he x,?_⟩
    have hb := hpl.1 _ _ _ hd
    by_cases hl : i = len x - 1
    · subst i
      rw [ue _ _ hd]
    · exact (hpl.2.2 x i _ _ _ _ (ha x) hd (he x) (by omega)).le
  have inner {x y : ι} (hxy : x ≠ y) (common : ∃ d, InInterval len occ x d ∧ InInterval len occ y d)
      (hlo : lo y ≤ lo x) : StrictSubInterval len occ x y := by
    rcases hnest.2.1 x y hxy with hd | h | h
    · obtain ⟨d,hx,hy⟩ := common
      exact (hd d ⟨hx,hy⟩).elim
    · have hle : lo x ≤ lo y := ((interval x (a y)).mp (h.1 _ (part _ _ _ (ha y)))).1
      exact (hxy (linj (le_antisymm hle hlo))).elim
    · exact h
  have owner_max {x y : ι} {i : ℕ} {d : Fin m} (hd : occ d = some (x,i))
      (hy : InInterval len occ y d) : lo y ≤ lo x := by
    by_contra! h
    have hne : y ≠ x := fun heq => Nat.lt_irrefl _ (heq ▸ h)
    have sub := inner hne ⟨d,hy,part x i d hd⟩ h.le
    exact hnest.2.2 x y (Ne.symm hne) sub d hy i hd
  let : Finite ι := Finite.of_injective a ainj
  let : Fintype ι := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' lo linj
  let all := (Finset.univ : Finset ι).sort (· ≥ ·)
  let desc := fun x y => lo y < lo x
  have sorted : all.Pairwise desc := by
    have pair := (Finset.univ : Finset ι).pairwise_sort (· ≥ ·)
    have nd := (Finset.univ : Finset ι).sort_nodup (· ≥ ·)
    exact (pair.and (show all.Pairwise (· ≠ ·) from nd)).imp (fun {x y} h =>
      lt_of_le_of_ne (show lo y ≤ lo x from h.1) (fun he => h.2 (linj he.symm)))
  -- In coordinates from the empty cell, the current boundary is s + n.
  let s := pos t
  let V := fun n => all.filter (fun x => decide (s ≤ lo x ∧ lo x < s+n ∧ s+n ≤ hi x))
  let H := fun n => all.filter (fun x => decide (lo x < s ∧ s+n ≤ hi x))
  have vmem (n : ℕ) (x : ι) : x ∈ V n ↔ s ≤ lo x ∧ lo x < s+n ∧ s+n ≤ hi x := by simp [V,all]
  have hmem (n : ℕ) (x : ι) : x ∈ H n ↔ lo x < s ∧ s+n ≤ hi x := by simp [H,all]
  have vs (n : ℕ) : (V n).Pairwise desc := sorted.filter _
  have hs (n : ℕ) : (H n).Pairwise desc := sorted.filter _
  have both (n : ℕ) : (V n ++ H n).Pairwise desc := by
    refine List.pairwise_append.mpr ⟨vs n,hs n,?_⟩
    intro x hx y hy
    exact lt_of_lt_of_le ((hmem n y).mp hy).1 ((vmem n x).mp hx).1
  have nd {l : List ι} (hp : l.Pairwise desc) : l.Nodup :=
    hp.imp (S := fun a b => a ≠ b) (fun h he => Nat.lt_irrefl _ (he ▸ h))
  refine ⟨V,H,List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by have := (vmem 0 x).mp hx; omega),?_⟩
  intro n live
  have bound : s+n ≤ m := by
    have hm := distance_lt q t
    have havoid : n ≤ cdist t q := by
      by_contra! h
      exact live _ h (by rw [shift_distance,hq])
    rw [distance_from_cut q t q, distance_self] at havoid
    change cdist q t + n ≤ m
    split at havoid <;> omega
  have viff (x : ι) : x ∈ V n ↔ ∃ d f, occ d = some (x,0) ∧ occ f = some (x,len x-1) ∧
      cdist t d < n ∧ n ≤ cdist t f := by
    have hequiv : x ∈ V n ↔ cdist t (a x) < n ∧ n ≤ cdist t (e x) := by
      rw [vmem, distance_from_cut q t (a x), distance_from_cut q t (e x)]
      change _ ↔ (if s ≤ lo x then lo x - s else m + lo x - s) < n ∧
        n ≤ (if s ≤ hi x then hi x - s else m + hi x - s)
      have := ordered x
      split <;> split <;> omega
    constructor
    · intro h
      exact ⟨_,_,ha x,he x,(hequiv.mp h).1,(hequiv.mp h).2⟩
    · rintro ⟨d,f,ho,hc,hl,hr⟩
      exact hequiv.mpr ⟨ua x d ho ▸ hl,ue x f hc ▸ hr⟩
  have hidden_iff (w : ι) : w ∈ H n ↔
      (∃ d, occ d = some (w,0) ∧ d ≠ t ∧ InInterval len occ w t) ∧
      ∃ f, occ f = some (w,len w-1) ∧ n ≤ cdist t f := by
    rw [hmem]
    have eqdist := distance_from_cut q t (e w)
    change cdist t (e w) = if s ≤ hi w then hi w - s else m + hi w - s at eqdist
    constructor
    · rintro ⟨hlo,hhi⟩
      have hne : a w ≠ t := fun heq => (Nat.ne_of_lt hlo) (congrArg pos heq)
      exact ⟨⟨_,ha w,hne,(interval w t).mpr ⟨hlo.le,by change s ≤ hi w; omega⟩⟩,
        _,he w,by rw [eqdist,if_pos (by omega)]; omega⟩
    · rintro ⟨⟨d,ho,hne,hit⟩,f,hc,hr⟩
      rw [ua _ _ ho] at hne
      rw [ue _ _ hc,eqdist] at hr
      have hcoord := (interval w t).mp hit
      change lo w ≤ s ∧ s ≤ hi w at hcoord
      have hne' : lo w ≠ s := fun eq => hne (pinj eq)
      rw [if_pos hcoord.2] at hr
      omega
  refine ⟨nd (both n), viff, ?_, ?_⟩
  · intro w hh
    obtain ⟨rs,heq⟩ := List.head?_eq_some_iff.mp hh
    have hm : w ∈ H n := by simp [heq]
    obtain ⟨hop,hcl⟩ := (hidden_iff w).mp hm
    refine ⟨hop,hcl,?_⟩
    intro z hne hzo hzc
    have hzm := (hidden_iff z).mpr ⟨hzo,hzc⟩
    have hv := hs n
    rw [heq] at hzm hv
    have hp := (List.pairwise_cons.mp hv).1 z ((List.mem_cons.mp hzm).resolve_left hne)
    exact inner (Ne.symm hne) ⟨t,hop.choose_spec.2.2,hzo.choose_spec.2.2⟩ (Nat.le_of_lt hp)
  · intro x j hc
    let k := s+n
    have earlier (d : ℕ) (hd : d ≤ n) (occupied : occ (shift t d) ≠ none) :
        pos (shift t d) = s+d := by
      have ht := shift_distance q t
      have hsum : s+d ≤ m := by omega
      have hroll : s+d ≠ m := by
        intro heq
        have hz : shift t d = q := by
          calc
            shift t d = shift (shift q s) d := by rw [show shift q s = t from ht]
            _ = shift q m := by rw [shift_shift,heq]
            _ = q := by apply Fin.ext; simp [shift,Nat.mod_eq_of_lt q.isLt]
        exact occupied (by rw [hz,hq])
      change cdist q (shift t d) = s+d
      conv_lhs => rw [← ht,shift_shift]
      exact distance_shift _ _ (lt_of_le_of_ne hsum hroll)
    let cell := shift t n
    have rk : pos cell = k := earlier n le_rfl (by rw [hc]; simp)
    have eqcell (d : Fin m) : pos d = k ↔ d = cell := ⟨fun h => pinj (h.trans rk.symm),fun h => h ▸ rk⟩
    have roots (y : ι) : lo y = k ↔ y = x ∧ j = 0 := by
      constructor
      · intro h
        have h' := (eqcell _).mp h
        have g := Option.some.inj ((ha y).symm.trans ((congrArg occ h').trans hc))
        exact ⟨(Prod.mk.inj g).1,(Prod.mk.inj g).2.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact (eqcell _).mpr (ua _ _ hc).symm
    have ends (y : ι) : hi y = k ↔ y = x ∧ j+1 = len x := by
      constructor
      · intro h
        have h' := (eqcell _).mp h
        have g := Prod.mk.inj (Option.some.inj ((he y).symm.trans ((congrArg occ h').trans hc)))
        obtain ⟨rfl,hj⟩ := g
        exact ⟨rfl,by have := hlen y; omega⟩
      · rintro ⟨rfl,hj⟩
        exact (eqcell _).mpr (ue _ _ (by simpa [← hj] using hc)).symm
    have inside := (interval x cell).mp (part x j cell hc)
    rw [rk] at inside
    -- A word cannot belong to an outer item while it is inside a strictly nested item.
    have vmax (y : ι) (hy : y ∈ V n ++ H n) : lo y ≤ lo x := by
      apply owner_max hc
      apply (interval y cell).mpr
      rw [rk]
      rcases List.mem_append.mp hy with hv | hh
      · have := (vmem n y).mp hv; dsimp [k]; omega
      · have := (hmem n y).mp hh; dsimp [k]; omega
    have head (hj : 0 < j) : (V n ++ H n).head? = some x := by
      have hne : lo x ≠ k := fun eq => (Nat.ne_of_gt hj) ((roots x).mp eq).2
      apply max_head (both n) _ vmax
      rw [List.mem_append, vmem, hmem]
      dsimp [k] at inside hne
      omega
    have vk (n' : ℕ) (y : ι) : y ∈ V (n+n') ↔
        s ≤ lo y ∧ lo y < k+n' ∧ k+n' ≤ hi y := by simpa [k,Nat.add_assoc] using vmem (n+n') y
    have hk (n' : ℕ) (y : ι) : y ∈ H (n+n') ↔ lo y < s ∧ k+n' ≤ hi y := by
      simpa [k,Nat.add_assoc] using hmem (n+n') y
    have vo (y : ι) : y ∈ V n ↔ s ≤ lo y ∧ lo y < k ∧ k ≤ hi y := vmem n y
    have ho (y : ι) : y ∈ H n ↔ lo y < s ∧ k ≤ hi y := hmem n y
    have stableV (y : ι) (hy : y ≠ x) : y ∈ V (n+1) ↔ y ∈ V n := by
      rw [vk,vo]; have hnlo := mt (fun h => ((roots y).mp h).1) hy
      have hnhi := mt (fun h => ((ends y).mp h).1) hy
      omega
    have stableH (y : ι) (hy : y ≠ x) : y ∈ H (n+1) ↔ y ∈ H n := by
      rw [hk,ho]; have hnhi := mt (fun h => ((ends y).mp h).1) hy
      omega
    have keepV (hx : x ∈ V (n+1) ↔ x ∈ V n) : V (n+1) = V n :=
      ordered_ext lo (vs _) (vs _) (fun y => by by_cases heq : y = x; exact heq ▸ hx; exact stableV y heq)
    have keepH (hx : x ∈ H (n+1) ↔ x ∈ H n) : H (n+1) = H n :=
      ordered_ext lo (hs _) (hs _) (fun y => by by_cases heq : y = x; exact heq ▸ hx; exact stableH y heq)
    have visible_head (hj : 0 < j) (hv : V n ≠ []) : (V n).head? = some x := by
      have hh := head hj
      cases heq : V n with
      | nil => contradiction
      | cons z zs => simpa [heq] using hh
    have sk : s ≤ k := Nat.le_add_right _ _
    have jlt := hpl.1 _ _ _ hc
    refine ⟨?_,head,?_,?_⟩
    · intro hj
      have hstart := (roots x).mpr ⟨rfl,hj⟩
      constructor
      · rw [List.mem_append,vmem,hmem]
        dsimp [k] at hstart
        omega
      · intro d hd i hdi
        have hp := ((interval x _).mp (part x i _ hdi)).1
        rw [earlier d hd.le (live d hd)] at hp
        dsimp [k] at hstart
        omega
    · by_cases h1 : len x = 1
      · rw [if_pos h1]
        apply keepV
        have h0 := (roots x).mpr ⟨rfl,by omega⟩
        have h1' := (ends x).mpr ⟨rfl,by omega⟩
        rw [vk,vo]; omega
      · rw [if_neg h1]
        by_cases hj : j = 0
        · rw [if_pos hj]
          have h0 := (roots x).mpr ⟨rfl,hj⟩
          have h1' : hi x ≠ k := fun eq => h1 (by have := ((ends x).mp eq).2; omega)
          apply ordered_ext lo (vs _)
          · exact List.pairwise_cons.mpr ⟨fun y hy => by
              rw [h0]; exact ((vo y).mp hy).2.1, vs n⟩
          · intro y
            by_cases hy : y = x
            · subst y
              rw [vk]; simp only [List.mem_cons, true_or, iff_true]
              omega
            · simpa [hy] using stableV y hy
        · rw [if_neg hj]
          by_cases hlast : j+1 = len x
          · rw [if_pos hlast]
            have h1' := (ends x).mpr ⟨rfl,hlast⟩
            have removed : x ∉ V (n+1) := by rw [vk]; omega
            by_cases hv : V n = []
            · rw [show (V n).tail = V n by simp [hv]]
              exact keepV (by simp [removed,hv])
            · have hh := visible_head (by omega) hv
              apply ordered_ext lo (vs _) (vs n).tail
              intro y
              rw [tail_iff (nd (vs n)) hh]
              by_cases hy : y = x
              · simp [hy,removed]
              · simp [hy,stableV y hy]
          · rw [if_neg hlast]
            apply keepV
            have hnlo : lo x ≠ k := fun eq => hj ((roots x).mp eq).2
            have hnhi : hi x ≠ k := fun eq => hlast ((ends x).mp eq).2
            rw [vk,vo]; omega
    · by_cases hcnd : 0 < j ∧ j+1 = len x ∧ V n = []
      · rw [if_pos hcnd]
        have hh : (H n).head? = some x := by simpa [hcnd.2.2] using head hcnd.1
        have h1' := (ends x).mpr ⟨rfl,hcnd.2.1⟩
        have removed : x ∉ H (n+1) := by rw [hk]; omega
        apply ordered_ext lo (hs _) (hs n).tail
        intro y
        rw [tail_iff (nd (hs n)) hh]
        by_cases hy : y = x
        · simp [hy,removed]
        · simp [hy,stableH y hy]
      · rw [if_neg hcnd]
        apply keepH
        by_cases hlast : j+1 = len x
        · by_cases hj : j = 0
          · have h0 := (roots x).mpr ⟨rfl,hj⟩
            rw [hk,ho]; omega
          · have hv : V n ≠ [] := fun heq => hcnd ⟨by omega,hlast,heq⟩
            obtain ⟨rs,heq⟩ := List.head?_eq_some_iff.mp (visible_head (by omega) hv)
            have hm : x ∈ V n := by simp [heq]
            have hlo := ((vo x).mp hm).1
            rw [hk,ho]; omega
        · have hnhi : hi x ≠ k := fun eq => hlast ((ends x).mp eq).2
          rw [hk,ho]; omega
