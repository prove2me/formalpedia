-- Prove2me | solution 1 for XYSort.RAM.Endpt.main_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:53:00.323716+00:00
-- url     : https://prove2.me/submissions/7a0916f3-52b0-44f7-9444-f92421a5d3f0

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_ef.hex_ab.Thm_XYSort_RAM_Endpt_main_of_indexed
import Theorems.hex_e4.hex_22.Thm_XYSort_RAM_Endpt_Build_constructor_correct

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.RealOrder
section
namespace XYSort
open Finset Filter
variable {n : ℕ}
theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

end XYSort
end

-- Solutions.Coloring
section
namespace XYSort
open Finset
variable {s b : ℕ}
@[simp] theorem mem_queryEdges (x : Fin s → Query b) (p : Fin s × Fin s) :
    p ∈ queryEdges x ↔ destination p.1 (x p.1) = p.2.val := by simp [queryEdges]

theorem queryEdges_inj (x : Fin s → Query b) :
    Set.InjOn Prod.fst (↑(queryEdges x) : Set (Fin s × Fin s)) := by
  intro p hp q hq eq
  have h := (mem_queryEdges x p).mp hp
  rw [show p.1 = q.1 from eq] at h
  exact Prod.ext eq (Fin.ext (h.symm.trans ((mem_queryEdges x q).mp hq)))

theorem misses_eq_count {V : Type} (r : V → ℕ) (e : Fin s → V) (x : Fin s → Query b) :
    misses r e x = ((queryEdges x).filter fun p => r (e p.2) < r (e p.1)).card := by
  let P := (queryEdges x).filter fun p => r (e p.2) < r (e p.1)
  have eq : univ.filter (fun i => violation (r ∘ e) i (x i)) = P.image Prod.fst := by
    ext i
    constructor
    · intro h
      have hv := (mem_filter.mp h).2
      unfold violation at hv
      split at hv
      next lt =>
        let j : Fin s := ⟨destination i (x i),lt⟩
        exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨(mem_queryEdges _ _).mpr rfl, of_decide_eq_true hv⟩,rfl⟩
      next => simp at hv
    · intro h
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have h3 : destination u (x u) = v.val := (mem_queryEdges _ _).mp h1
      exact mem_filter.mpr ⟨mem_univ _, by simpa [violation,h3] using h2⟩
  unfold misses
  rw [eq]
  exact card_image_iff.mpr ((queryEdges_inj x).mono (show (↑P : Set (Fin s × Fin s)) ⊆
    ↑(queryEdges x) from fun _ h => (mem_filter.mp h).1))

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.Structured
section
namespace XYSort.RAM
def initial (n : ℕ) : Data := ⟨(start n).reg,(start n).mem⟩

namespace Cmd
end Cmd
namespace Segment
end Segment
end XYSort.RAM
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.PrefixScale
section
namespace XYSort
theorem prefixBits_mono (D t : ℕ) : Monotone (prefixBits D t) :=
  fun _ _ h => Nat.div_le_div_right h

theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

end XYSort
end

-- Solutions.DyadicSplit
section
namespace XYSort
open Finset
variable {j k l m x : ℕ}
/-- Intersecting dyadic intervals are nested, with the smaller exponent
determining the contained interval. -/
theorem dyadic_nested (h : j ≤ l) (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m := by
  have he (a : ℕ) : a * 2^l = (a * 2^(l-j)) * 2^j := by
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hy
  rw [he] at hl' hr'
  have low : m * 2^(l-j) ≤ k := by
    by_contra! hk
    exact hr.not_ge ((Nat.mul_le_mul_right _ hk).trans hl')
  have high : k+1 ≤ (m+1) * 2^(l-j) := by
    by_contra! hk
    exact hr'.not_ge ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)).trans hl)
  intro y hy
  obtain ⟨h1,h2⟩ := mem_Ico.mp hy
  rw [dyadicI, mem_Ico, he m, he (m+1)]
  exact ⟨(Nat.mul_le_mul_right _ low).trans h1,h2.trans_le (Nat.mul_le_mul_right _ high)⟩

theorem dyadic_nested_or (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m ∨ dyadicI l m ⊆ dyadicI j k := by
  rcases le_total j l with h | h
  · exact Or.inl (dyadic_nested h hx hy)
  · exact Or.inr (dyadic_nested h hy hx)

end XYSort
end

-- Solutions.TriePieces
section
namespace XYSort.Trie
open Finset
def Starts (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ k*2^j = x

def Ends (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ (k+1)*2^j = x+1

/-- Pieces partitioning the depths of one path. -/
structure Partition (D : ℕ) (T : Pieces) : Prop where
  bounded : ∀ j k, (j,k) ∈ T → (k+1)*2^j ≤ D+1
  cover : ∀ x ≤ D, ∃ j k, (j,k) ∈ T ∧ x ∈ dyadicI j k
  unique : ∀ j k l m, (j,k) ∈ T → (l,m) ∈ T →
    ∀ x ∈ dyadicI j k, x ∈ dyadicI l m → (j,k) = (l,m)

variable {D j k l m x : ℕ} {T : Pieces}
theorem left_mem (j k : ℕ) : k*2^j ∈ dyadicI j k := by
  exact mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)⟩

theorem mem_iff_div : x ∈ dyadicI j k ↔ x / 2^j = k := by
  constructor
  · intro h
    exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)⟩

/-- If the start of any stored piece belongs to I, I's first depth is
also stored. A lookup failure there therefore rules out the whole of I. -/
theorem Partition.start_of_start (p : Partition D T) (hx : x ∈ dyadicI j k)
    (hs : Starts T x) : Starts T (k*2^j) := by
  obtain ⟨r,s,hr,rfl⟩ := hs
  have hu : k*2^j ≤ s*2^r := (mem_Ico.mp hx).1
  have hd := p.bounded r s hr
  have hlt := (mem_Ico.mp (left_mem r s)).2
  obtain ⟨l,m,hl,ha⟩ := p.cover _ (show k*2^j ≤ D by omega)
  refine ⟨l,m,hl,?_⟩
  apply le_antisymm (mem_Ico.mp ha).1
  rcases dyadic_nested_or ha (left_mem j k) with h|h
  · exact (mem_Ico.mp (h (left_mem l m))).1
  · have eq := p.unique l m r s hl hr _ (h hx) (left_mem r s)
    cases eq
    exact hu

/-- If a node ends inside I, a continuing path must start a fresh piece
at the depth just beyond I. A piece crossing the boundary would contain
the node's own depth, contradicting uniqueness. -/
theorem Partition.start_after_end (p : Partition D T) (hx : x ∈ dyadicI j k)
    (he : Ends T x) (hle : (k+1)*2^j ≤ D) : Starts T ((k+1)*2^j) := by
  obtain ⟨r,s,hr,hend⟩ := he
  obtain ⟨l,m,hl,hb⟩ := p.cover _ hle
  refine ⟨l,m,hl,?_⟩
  obtain ⟨low,high⟩ := mem_Ico.mp hb
  apply le_antisymm low
  by_contra! hlt
  have hy : m*2^l ∈ dyadicI j k ∨ k*2^j ∈ dyadicI l m := by
    simp only [dyadicI,mem_Ico]
    have := (mem_Ico.mp (left_mem j k)).2
    omega
  have nested : dyadicI l m ⊆ dyadicI j k ∨ dyadicI j k ⊆ dyadicI l m := by
    rcases hy with h|h
    · exact dyadic_nested_or (left_mem l m) h
    · exact dyadic_nested_or h (left_mem j k)
  rcases nested with h|h
  · exact lt_irrefl _ (mem_Ico.mp (h hb)).2
  · have hnode : x ∈ dyadicI r s := by
      have := (mem_Ico.mp (left_mem r s)).2
      rw [dyadicI,mem_Ico]
      omega
    have eq := p.unique l m r s hl hr _ (h hx) hnode
    cases eq
    have := (mem_Ico.mp hx).2
    omega

theorem candidates_card (D : ℕ) (depths : Finset ℕ) :
    (candidates D depths).card ≤ depths.card * (height D + 1) := by
  apply card_image_le.trans
  rw [card_product,card_range]

variable {depths : Finset ℕ}
theorem height_bound (h : (k+1)*2^j ≤ D+1) : j ≤ height D := by
  have he : 2^j ≤ (k+1)*2^j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans (h.trans (Nat.le_pow_clog (by decide) _)))

end XYSort.Trie
end

-- Solutions.TrieEdges
section
namespace XYSort.Trie
open Finset
variable {lo hi x j k l m : ℕ}
theorem edge_cover (ha : lo ≤ x) (hb : x ≤ hi) :
    ∃ j k, (j,k) ∈ edge lo hi ∧ x ∈ dyadicI j k := by
  refine ⟨largest lo hi x, x / 2^(largest lo hi x),?_,mem_iff_div.mpr rfl⟩
  exact mem_image.mpr ⟨x,mem_Icc.mpr ⟨ha,hb⟩,rfl⟩

theorem edge_bounds (hp : (j,k) ∈ edge lo hi) :
    lo ≤ k*2^j ∧ (k+1)*2^j ≤ hi+1 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  have h0 : Fits lo hi x 0 := by simp [Fits,hl,hr]
  exact Nat.findGreatest_spec (Nat.zero_le (height hi)) h0

/-- A strictly larger dyadic interval containing this piece cannot fit. -/
theorem edge_maximal (hp : (j,k) ∈ edge lo hi)
    (sub : dyadicI j k ⊆ dyadicI l m)
    (hl : lo ≤ m*2^l) (hr : (m+1)*2^l ≤ hi+1) : l ≤ j := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hm := mem_iff_div.mp (sub (mem_iff_div.mpr (rfl : x / 2^(largest lo hi x) = _)))
  have hf : Fits lo hi x l := by unfold Fits; rw [hm]; exact ⟨hl,hr⟩
  exact Nat.le_findGreatest (height_bound hr) hf

theorem edge_unique (hp : (j,k) ∈ edge lo hi) (hq : (l,m) ∈ edge lo hi)
    (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) : (j,k) = (l,m) := by
  have eq : j = l := by
    rcases le_total j l with h|h
    · exact le_antisymm h (edge_maximal hp (dyadic_nested h hx hy)
        (edge_bounds hq).1 (edge_bounds hq).2)
    · exact le_antisymm (edge_maximal hq (dyadic_nested h hy hx)
        (edge_bounds hp).1 (edge_bounds hp).2) h
  subst l
  exact Prod.ext rfl ((mem_iff_div.mp hx).symm.trans (mem_iff_div.mp hy))

end XYSort.Trie
end

-- Solutions.Depths
section
namespace XYSort
open Finset
theorem depths_card (D : ℕ) (H : Finset ℕ) : (depths D H).card ≤ 3*H.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => 3) (fun _ _ => card_le_three)).trans
  simp [mul_comm]

end XYSort
end

-- Solutions.TriePaths
section
namespace XYSort.Trie
open Finset
variable {x j k : ℕ}
/-- Three depths are generated per possible scale, each with one left
endpoint per tree height. -/
theorem scale_candidates_card (D : ℕ) (H : Finset ℕ) :
    (candidates D (depths D H)).card ≤ 3 * H.card * (height D + 1) :=
  (candidates_card _ _).trans (Nat.mul_le_mul_right _ (depths_card D H))

end XYSort.Trie
end

-- Solutions.TrieSearch
section
namespace XYSort.Trie
open Finset
/-- Properties used by the search control. A successful answer names the
depth at the end of the edge, not necessarily the queried depth. -/
structure LookupLaws (f : ℕ → Option ℕ) : Prop where
  above : ∀ x y, f x = some y → x ≤ y
  covers : ∀ u y v z, f u = some y → f v = some z → v ≤ y → z ≤ y
  start : ∀ j k x y, x ∈ dyadicI j k → f x = some y → ∃ z, f (k*2^j) = some z
  after : ∀ j k x y z, f (k*2^j) = some y → y < (k+1)*2^j →
    (k+1)*2^j ≤ x → f x = some z → ∃ w, f ((k+1)*2^j) = some w

theorem balanced (Q : Finset ℕ) (hq : 1 < Q.card) :
    let m := (Q ∩ dyadicI (splitLevel Q hq) (splitIndex Q hq)).card
    Q.card ≤ 3*m ∧ 3*m ≤ 2*Q.card :=
  (mem_filter.mp ((anchors Q (splitLevel Q hq)).min'_mem (splitLevel_ok Q hq))).2

end XYSort.Trie
end

-- Solutions.TrieOracle
section
namespace XYSort.Trie
open Finset
open scoped Classical
noncomputable def lookup (S : Finset ℕ) (T : Pieces) (u t : ℕ) : Option ℕ :=
  let R := S.filter (t ≤ ·)
  if h : t ≤ u ∧ Starts T t ∧ R.Nonempty then some (R.min' h.2.2) else none

variable {D u t y : ℕ} {S : Finset ℕ} {T : Pieces}
theorem lookup_eq_some : lookup S T u t = some y ↔
    t ≤ u ∧ Starts T t ∧ y ∈ S ∧ t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  unfold lookup
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq,min'_eq_iff]
    simp only [mem_filter,h.1,h.2.1,true_and,and_assoc, and_imp]
  · rename_i h
    refine ⟨(fun eq => nomatch eq),?_⟩
    rintro ⟨ht,hs,hy,le,_⟩
    exact (h ⟨ht,hs,y,mem_filter.mpr ⟨hy,le⟩⟩).elim

theorem lookup_spec (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z) (hu : u ≤ D) :
    ∀ t ≤ u, Starts T t → ∃ y, lookup S T u t = some y ∧ Ends T y ∧ t ≤ y := by
  intro t ht hs
  let R := S.filter (t ≤ ·)
  have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,ht.trans hu⟩⟩
  obtain ⟨hmem,hle⟩ := mem_filter.mp (R.min'_mem hR)
  exact ⟨R.min' hR,lookup_eq_some.mpr ⟨ht,hs,hmem,hle,fun z hz hz' =>
    R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩)⟩,he _ hmem,hle⟩

/-- Both non-monotone search rules follow from dyadic partitioning. -/
theorem lookup_laws (p : Partition D T) (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z)
    (hu : u ≤ D) : LookupLaws (lookup S T u) where
  above := fun _ _ h => (lookup_eq_some.mp h).2.2.2.1
  covers := fun _ _ _ _ hy hz le =>
    (lookup_eq_some.mp hz).2.2.2.2 _ (lookup_eq_some.mp hy).2.2.1 le
  start := by
    intro j k x y hx h
    obtain ⟨hxu,hs,_⟩ := lookup_eq_some.mp h
    obtain ⟨z,hz,_⟩ := lookup_spec hd he hu _ ((mem_Ico.mp hx).1.trans hxu)
      (p.start_of_start hx hs)
    exact ⟨z,hz⟩
  after := by
    intro j k x y z ha hy hx hz
    obtain ⟨_,_,hyS,hlo,_⟩ := lookup_eq_some.mp ha
    have bound := hx.trans (lookup_eq_some.mp hz).1
    have start := p.start_after_end (j := j) (k := k) (mem_Ico.mpr ⟨hlo,hy⟩)
      (he y hyS) (bound.trans hu)
    obtain ⟨w,hw,_⟩ := lookup_spec hd he hu _ bound start
    exact ⟨w,hw⟩

end XYSort.Trie
end

-- Solutions.TrieNodes
section
namespace XYSort.Trie
open Finset
theorem lcp_symm (D x y : ℕ) : lcp D x y = lcp D y x := by
  simp only [lcp,eq_comm]

variable {D x y z : ℕ} {S : Finset ℕ}
theorem lcp_chain_le (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D) :
    min (lcp D x y) (lcp D y z) ≤ lcp D x z := by
  apply le_lcp ((min_le_left _ _).trans (lcp_le _ _ _))
  exact (prefixBits_shorten (min_le_left _ _) (lcp_le _ _ _) (lcp_eq hx hy)).trans
    (prefixBits_shorten (min_le_right _ _) (lcp_le _ _ _) (lcp_eq hy hz))

/-- Replacing x by a closer key preserves the first mismatch with y. -/
theorem lcp_of_lt (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D)
    (h : lcp D x y < lcp D x z) : lcp D z y = lcp D x y := by
  have lo := lcp_chain_le hz hx hy
  rw [lcp_symm D z x] at lo
  have hi := lcp_chain_le hx hz hy
  omega

end XYSort.Trie
end

-- Solutions.TrieCanonical
section
namespace XYSort.Trie
open Finset
def path (S : Finset ℕ) : Pieces := S.biUnion fun y => edge (low S y) y

variable {S : Finset ℕ} {D t y z j k : ℕ}
theorem low_le (S : Finset ℕ) (y : ℕ) : low S y ≤ y := by
  by_cases hz : y = 0
  · simp [low,hz]
  rw [low,if_neg hz]
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < y from Nat.pos_of_ne_zero hz)).mpr
    (fun _ hx => (mem_filter.mp hx).2)

/-- All nodes before y are strictly shallower than its incoming edge. -/
theorem before_low (hz : z ∈ S) (hzy : z < y) : z < low S y := by
  rw [low,if_neg (by omega : y ≠ 0)]
  exact Nat.lt_succ_of_le (le_sup (f := id) (mem_filter.mpr ⟨hz,hzy⟩))

theorem low_le_iff (h0 : 0 ∈ S) :
    low S y ≤ t ↔ ∀ z ∈ S, t ≤ z → y ≤ z := by
  constructor
  · intro ht z hz htz
    exact le_of_not_gt fun hzy => (before_low hz hzy).not_ge (ht.trans htz)
  · intro hmin
    by_cases hy : y = 0
    · simp [low,hy]
    have ht : 0 < t := lt_of_not_ge (fun hz => hy (Nat.eq_zero_of_le_zero (hmin 0 h0 hz)))
    rw [low,if_neg hy]
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < t from ht)).mpr
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    exact lt_of_not_ge (fun htz => hl.not_ge (hmin z hs htz))

/-- A piece belongs to the edge of the first node at or beyond each
of its depths, including its start. -/
theorem edge_owner (h0 : 0 ∈ S) (hp : (j,k) ∈ edge (low S y) y)
    (hx : t ∈ dyadicI j k) : t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  obtain ⟨a,b⟩ := edge_bounds hp
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  exact ⟨Nat.le_of_lt_succ (hr.trans_le b),(low_le_iff h0).mp (a.trans hl)⟩

theorem starts_path (hy : y ∈ S) : Starts (edge (low S y) y) t → Starts (path S) t := by
  rintro ⟨j,k,hp,e⟩
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,e⟩

theorem starts_edge_iff (h0 : 0 ∈ S) (hy : y ∈ S) (ht : t ≤ y)
    (hmin : ∀ z ∈ S, t ≤ z → y ≤ z) :
    Starts (edge (low S y) y) t ↔ Starts (path S) t := by
  refine ⟨starts_path hy,?_⟩
  rintro ⟨j,k,hp,rfl⟩
  obtain ⟨z,hz,he⟩ := mem_biUnion.mp hp
  obtain ⟨hl,hm⟩ := edge_owner h0 he (left_mem j k)
  have eq := le_antisymm (hmin z hz hl) (hm y hy ht)
  subst z
  exact ⟨j,k,he,rfl⟩

theorem path_ends (hy : y ∈ S) : Ends (path S) y := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S y) le_rfl
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,le_antisymm (edge_bounds hp).2 (mem_Ico.mp hx).2⟩

theorem path_root (h0 : 0 ∈ S) : (0,0) ∈ path S := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S 0) le_rfl
  have hj := height_bound (edge_bounds hp).2
  have hk := mem_iff_div.mp hx
  simp [height] at hj hk
  subst j k
  exact mem_biUnion.mpr ⟨0,h0,hp⟩

theorem path_spec (S : Finset ℕ) (h0 : 0 ∈ S) (hd : D ∈ S) (hb : ∀ x ∈ S, x ≤ D) :
    Partition D (path S) ∧ (0,0) ∈ path S ∧ (∀ x ∈ S, Ends (path S) x) := by
  refine ⟨⟨?_,?_,?_⟩,path_root h0,fun _ h => path_ends h⟩
  · intro j k hp
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    exact (edge_bounds he).2.trans (Nat.succ_le_succ (hb _ hy))
  · intro x hx
    let R := S.filter (x ≤ ·)
    have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,hx⟩⟩
    obtain ⟨hy,hle⟩ := mem_filter.mp (R.min'_mem hR)
    have hlo : low S (R.min' hR) ≤ x := (low_le_iff h0).mpr
      (fun z hz hz' => R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩))
    obtain ⟨j,k,hp,hx⟩ := edge_cover hlo hle
    exact ⟨j,k,mem_biUnion.mpr ⟨_,hy,hp⟩,hx⟩
  · intro j k l m hp hq x hx hx'
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hq
    obtain ⟨a,b⟩ := edge_owner h0 he hx
    obtain ⟨c,d⟩ := edge_owner h0 hf hx'
    have eq := le_antisymm (b z hz c) (d y hy a)
    subst z
    exact edge_unique he hf hx hx'

end XYSort.Trie
end

-- Solutions.TrieDictionary
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
theorem read_eq {T : Finset Record} {k : ℕ × ℕ} (r : Option ℕ)
    (h : ∀ y, (k,y) ∈ T ↔ r = some y) : read T k = r := by
  unfold read
  dsimp only
  split
  next yes =>
    let R := T.filter (fun e => e.1 = k)
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (yes.image _))
    obtain ⟨he,hk⟩ := mem_filter.mp hp
    change a = k at hk
    subst a
    exact (congrArg some eq.symm).trans ((h b).mp he).symm
  next no =>
    cases r with
    | none => rfl
    | some y => exact (no ⟨(k,y),mem_filter.mpr ⟨(h y).mpr rfl,rfl⟩⟩).elim

theorem edge_mem {key : ℕ} {b : ℕ} :
    ((t,key),b) ∈ edgeRecords S D y r ↔
      b = r ∧ key = prefixBits D t y ∧ Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,hp,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact ⟨rfl,rfl,j,k,hp,rfl⟩
  · rintro ⟨rfl,rfl,j,k,hp,rfl⟩
    exact mem_image.mpr ⟨(j,k),hp,rfl⟩

theorem mem_dictionary {key : ℕ} :
    ((t,key),r) ∈ dictionary S D ↔
    ∃ y ∈ S, r ∈ nodes S D y ∧ key = prefixBits D t y ∧
      Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
    obtain ⟨rfl,eq,hp⟩ := edge_mem.mp h
    exact ⟨y,hy,hs,eq,hp⟩
  · rintro ⟨y,hy,hr,eq,hp⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨r,hr,edge_mem.mpr ⟨rfl,eq,hp⟩⟩⟩

theorem node_bound (h : r ∈ nodes S D y) : r ≤ D := by
  simp only [nodes,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨x,_,rfl⟩
  · exact Nat.zero_le _
  · rfl
  · exact lcp_le _ _ _

theorem edge_least {N : Finset ℕ} (h : Starts (edge (low N r) r) t) :
    t ≤ r ∧ ∀ s ∈ N, t ≤ s → r ≤ s := by
  obtain ⟨j,k,hp,rfl⟩ := h
  obtain ⟨lo,hi⟩ := edge_bounds hp
  have := (mem_Ico.mp (left_mem j k)).2
  refine ⟨by omega,?_⟩
  intro s hs hts
  by_contra! lt
  rw [low,if_neg (by omega)] at lo
  have up : s ≤ (N.filter (· < r)).sup id := le_sup (f := id) (mem_filter.mpr ⟨hs,lt⟩)
  omega

end XYSort.Trie
end

-- Solutions.TrieConsistent
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z t r s : ℕ}
private theorem nodes_transfer (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) (hr : r ∈ nodes S D y) : r ∈ nodes S D z := by
  simp only [nodes,mem_insert,mem_image] at hr ⊢
  rcases h.eq_or_lt with h|h
  · exact .inr (.inr ⟨y,hy,(lcp_symm D z y).trans h.symm⟩)
  rcases hr with hr | hr | ⟨x,hx,rfl⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨x,hx,lcp_of_lt (bound y hy) (bound x hx) (bound z hz) h⟩)

/-- The two paths have exactly the same retained nodes through their LCP. -/
theorem nodes_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : r ∈ nodes S D y ↔ r ∈ nodes S D z :=
  ⟨nodes_transfer bound hy hz h, nodes_transfer bound hz hy (h.trans_eq (lcp_symm D y z))⟩

theorem low_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : low (nodes S D y) r = low (nodes S D z) r := by
  have same : (nodes S D y).filter (· < r) = (nodes S D z).filter (· < r) := by
    ext i
    by_cases hi : i < r
    · simp only [mem_filter,hi,and_true,nodes_common bound hy hz (hi.le.trans h)]
    · simp [hi]
  rw [low,low,same]

end XYSort.Trie
end

-- Solutions.TrieRead
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
/-- All the lookups on x can be analyzed on a single path. The choice
of path is used only in the proof, and need not itself be computed. -/
theorem ask_eq (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D)
    (hz : z ∈ S) (best : ∀ y ∈ S, lcp D x y ≤ lcp D x z) :
    ask S D x = lookup (nodes S D z) (path (nodes S D z)) (lcp D x z) := by
  funext t
  apply read_eq
  intro r
  rw [mem_dictionary,lookup_eq_some]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  constructor
  · rintro ⟨y,hy,hr,eq,hs⟩
    obtain ⟨le,first⟩ := edge_least hs
    have ht := le.trans (node_bound hr)
    have upper := (le_lcp ht eq).trans (best y hy)
    have he := eq.symm.trans (prefixBits_shorten upper (lcp_le _ _ _) (lcp_eq hx (bound _ hz)))
    have limit := first _ (show lcp D y z ∈ nodes S D y from mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))) (le_lcp ht he)
    have mem := (nodes_common bound hy hz limit).mp hr
    have first' : ∀ i ∈ nodes S D z, t ≤ i → r ≤ i := by
      intro i hi hti
      rcases le_total i (lcp D y z) with h|h
      · exact first _ ((nodes_common bound hy hz h).mpr hi) hti
      · exact limit.trans h
    rw [low_common bound hy hz limit] at hs
    exact ⟨upper,starts_path mem hs,mem,le,first'⟩
  · rintro ⟨le,start,hr,htr,hmin⟩
    exact ⟨z,hz,hr,prefixBits_shorten le (lcp_le _ _ _) (lcp_eq hx (bound _ hz)),
      (starts_edge_iff h0 hr htr hmin).mpr start⟩

theorem ask_laws (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) : LookupLaws (ask S D x) := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have empty (t : ℕ) : ask ∅ D x t = none := by simp [ask,read,dictionary]
    constructor <;> intros <;> simp_all only [reduceCtorEq]
  obtain ⟨z,hz,best⟩ := exists_max_image S (lcp D x) h
  rw [ask_eq bound hx hz best]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  have hd : D ∈ nodes S D z := by simp [nodes]
  obtain ⟨p,_,he⟩ := path_spec _ h0 hd (fun _ h => node_bound h)
  exact lookup_laws p hd he (lcp_le _ _ _)

end XYSort.Trie
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
variable {P : ℕ → Bool} {s r lo hi : ℕ}
variable {n d : ℕ} [NeZero d]
theorem sampleEntry_spec (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) :
    x (sampleEntry x a ha i) = 0 ∧ sampleRank x a (sampleEntry x a ha i) = i.val :=
  Classical.choose_spec (sampleRank_existsUnique ha i.isLt).exists

end XYSort.Bucket
end

-- Solutions.BucketOutput
section
namespace XYSort.Bucket
open Finset
variable {n d s : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
    {E : Fin s → Cell n}
theorem enum_size (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) :
    s = sampleSize x := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : univ.image E = univ.filter fun v => x v = 0 := by
    ext v
    simp [all]
  unfold sampleSize
  rw [← he,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem enum_rank (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (i : Fin s) : sampleRank x a (E i) = i.val := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : (univ.filter fun v => x v = 0 ∧ a v < a (E i)) = (Iio i).image E := by
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hv,lt⟩
      obtain ⟨j,rfl⟩ := (all v).mp hv
      exact ⟨j,mem_Iio.mpr (mono.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨mem_univ _,(all _).mpr ⟨j,rfl⟩,mono (mem_Iio.mp hj)⟩
  rw [sampleRank,he,card_image_of_injective _ inj,Fin.card_Iio]

end XYSort.Bucket
end

-- Solutions.ChargedFallback
section
namespace XYSort.Charged
variable {n : ℕ}
theorem sumCmp_eq (X Y : Fin n → ℝ) :
    sumCmp X Y = fun p q => decide (trueRank X Y p ≤ trueRank X Y q) := by
  funext p q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← not_lt,trueRank_lt_iff]
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']
  · simp [sumCmp,sumCode,h]
    omega
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']

end XYSort.Charged
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

end XYSort.RAM
end

-- Solutions.GuardedOutput
section
namespace XYSort.RAM
open Finset
variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a b : Data}
/-- The big-step derivation depends only on the words consumed during it. -/
theorem Exec.replay (h : Exec P X Y tape body s t a) (other : ℕ → Fin (radix P n))
    (he : ∀ i < t, tape i = other i) : Exec P X Y other body s t a := by
  induction h generalizing other with
  | skip => exact .skip
  | prim p => rw [he 0 (by decide)]; exact .prim p
  | seq _ _ first second =>
    exact .seq (first other (fun _ h => he _ (by omega)))
      (second _ (fun i h => he _ (by omega)))
  | ifTrue h _ ih =>
    exact .ifTrue h (ih _ (fun i hi => he _ (by omega)))
  | ifFalse h _ ih =>
    exact .ifFalse h (ih _ (fun i hi => he _ (by omega)))
  | whileFalse h => exact .whileFalse h
  | whileTrue h _ _ ih loop =>
    exact .whileTrue h (ih _ (fun i hi => he _ (by omega))) (loop _ (fun i hi => he _ (by omega)))

/-- Two derivations at the same state and tape agree on runtime and result. -/
theorem Exec.unique (h : Exec P X Y tape body s t a) (h' : Exec P X Y tape body s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | skip => cases h'; exact ⟨rfl,rfl⟩
  | prim => cases h'; exact ⟨rfl,rfl⟩
  | seq _ _ first second =>
    cases h' with
    | seq x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩
  | ifTrue h _ ih =>
    cases h' with
    | ifTrue _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifFalse he _ => exact (he h).elim
  | ifFalse h _ ih =>
    cases h' with
    | ifFalse _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifTrue he _ => exact (h he).elim
  | whileFalse h =>
    cases h' with
    | whileFalse => exact ⟨rfl,rfl⟩
    | whileTrue he _ _ => exact (h he).elim
  | whileTrue h _ _ first second =>
    cases h' with
    | whileFalse he => exact (he h).elim
    | whileTrue _ x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Arr (s : Data) (u : ℕ) (xs : List (Cell n)) : Prop :=
  ∀ i (h : i < xs.length), s.mem (u+i) = (indexCell n xs[i]).val

def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

def MergeRegs (s : Data) (a b d k l : ℕ) : Prop :=
  s.reg 2 = a ∧ s.reg 3 = b ∧ s.reg 4 = k ∧ s.reg 5 = l ∧ s.reg 6 = d ∧ s.reg 8 = k+l

def PassRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 18 = a ∧ s.reg 19 = d ∧ s.reg 20 = l ∧ s.reg 21 = w

def Sorted (X Y : Fin n → ℝ) (xs : List (Cell n)) :=
  xs.Pairwise (fun a b => trueRank X Y a ≤ trueRank X Y b)

def Runs (X Y : Fin n → ℝ) (w : ℕ) (xs : List (Cell n)) :=
  ∀ i : ℕ, Sorted X Y ((xs.drop (i*w)).take w)

def SetupSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d m w : ℕ), 0 < m →
    a+m < radix P n → d+m < radix P n → 0 < w → w < radix P n →
    Base n s → PassRegs s a d m w →
    let k := min w m
    let l := min w (m-k)
    ∃ t ≤ 30, ∃ z, Exec P X Y tape cmd s t z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ MergeRegs z a (a+k) d k l ∧
      PassRegs z (a+(k+l)) (d+(k+l)) (m-(k+l)) w

end XYSort.RAM.MS
end

-- Solutions.MergeStepCopy
section
namespace XYSort.RAM.MS
namespace MergeStep
variable {n a b d k l : ℕ}
def Moved (s z : Data) (d : ℕ) (p : Cell n) (a b k l : ℕ) : Prop :=
  Stable s z 17 ∧ (∀ i, z.mem i = if i = d then (indexCell n p).val else s.mem i) ∧
    MergeRegs z a b (d+1) k l

private theorem dec {B x : ℕ} (h : 0 < x) (hb : x < B) : (x+B-1) % B = x-1 := by
  rw [show x+B-1 = B+(x-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem copy_left (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : a+1 < radix P n) (out : d+(k+1+l) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d (k+1) l)
    (head : s.mem a = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 2 4)) s 6 z ∧ Moved s z d x (a+1) b k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (k+1+radix P n-1) % radix P n = k :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+1+l+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 2 4) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 2 by omega,show j ≠ 4 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,ra,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

theorem copy_right (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : b+1 < radix P n) (out : d+(k+(l+1)) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d k (l+1))
    (head : s.mem b = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 3 5)) s 6 z ∧ Moved s z d x a (b+1) k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (l+1+radix P n-1) % radix P n = l :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+(l+1)+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 3 5) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 3 by omega,show j ≠ 5 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,rb,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

end MergeStep
end XYSort.RAM.MS
end

-- Solutions.MergeSetup
section
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem takeChunk_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (d w len : ℕ) (hd : d ≠ 20) (space : len < radix P n)
    (zero : s.reg 9 = 0) (width : s.reg 21 = w) (rem : s.reg 20 = len) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape (takeChunk d) s t z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ d → j ≠ 20 → z.reg j = s.reg j) ∧
      z.reg d = min w len ∧ z.reg 20 = len - min w len := by
  have left : ∃ t ≤ 3, ∃ r, Exec P X Y tape
      (.ifLE 21 20 (.bin d .add 21 9) (.bin d .add 20 9)) s t r ∧
      r.mem = s.mem ∧ (∀ j, j ≠ d → r.reg j = s.reg j) ∧ r.reg d = min w len := by
    by_cases h : s.reg 21 ≤ s.reg 20
    · refine ⟨2,by decide,s.write (radix P n) d (s.reg 21 + s.reg 9),
        .ifTrue h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,Nat.mod_eq_of_lt (by omega),width,min_eq_left (by omega)]
    · refine ⟨3,le_rfl,s.write (radix P n) d (s.reg 20 + s.reg 9),
        .ifFalse h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,rem,Nat.mod_eq_of_lt space,min_eq_right (by omega)]
  obtain ⟨t,ht,r,he,hm,keep,val⟩ := left
  let z := r.write (radix P n) 20 (r.reg 20 + radix P n - r.reg d)
  have last : Exec P X Y (dropTape tape t) (.bin 20 .sub 20 d) r 1 z := .prim _
  refine ⟨t+1,by omega,z,.seq he last,hm,?_,?_,?_⟩
  · intro j hj h20
    exact (show z.reg j = r.reg j from if_neg h20).trans (keep j hj)
  · exact (show z.reg d = r.reg d from if_neg hd).trans val
  · change (r.reg 20 + radix P n - r.reg d) % radix P n = _
    rw [keep 20 hd.symm,rem,val,show len + radix P n - min w len =
      radix P n + (len - min w len) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem advance_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (a d k l : ℕ) (ha : a+(k+l) < radix P n) (hd : d+(k+l) < radix P n)
    (h9 : s.reg 9 = 0) (h18 : s.reg 18 = a) (h19 : s.reg 19 = d)
    (h4 : s.reg 4 = k) (h5 : s.reg 5 = l) :
    ∃ z, Exec P X Y tape (straight advanceCode) s 6 z ∧ z.mem = s.mem ∧
      Stable s z 19 ∧ MergeRegs z a (a+k) d k l ∧ z.reg 18 = a+(k+l) ∧
      z.reg 19 = d+(k+l) := by
  have fa : a < radix P n := by omega
  have fb : a+k < radix P n := by omega
  have fd : d < radix P n := by omega
  have fk : k+l < radix P n := by omega
  refine ⟨_,straight_exec P X Y advanceCode tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [advanceCode,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 6 by omega,show j ≠ 8 by omega,
      show j ≠ 18 by omega,show j ≠ 19 by omega,if_false]
  · simp (config := {decide := true}) only [MergeRegs,advanceCode,calculate,Prim.eval,
      Op.eval,Data.write,if_false,if_true,h9,h18,h19,h4,h5,add_zero,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fd,
      Nat.mod_eq_of_lt fk,and_self]

theorem setup_correct : SetupSpec setupCmd := by
  intro n P X Y tape s a d m w _ ha hd _ _ base pass k l
  obtain ⟨h18,h19,h20,h21⟩ := pass
  obtain ⟨t,ht,r,first,rm,rkeep,r4,r20⟩ :=
    takeChunk_exec P X Y tape s 4 w m (by decide) (by omega) base.2.2 h21 h20
  obtain ⟨u,hu,b,second,bm,bkeep,b5,b20⟩ :=
    takeChunk_exec P X Y (dropTape tape t) r 5 w (m-k) (by decide) (by omega)
      ((rkeep 9 (by decide) (by decide)).trans base.2.2)
      ((rkeep 21 (by decide) (by decide)).trans h21) r20
  have keep (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) (h20 : j ≠ 20) : b.reg j = s.reg j :=
    (bkeep j h5 h20).trans (rkeep j h4 h20)
  have short : k+l ≤ m := by unfold l k; omega
  obtain ⟨z,last,zm,zkeep,regs,z18,z19⟩ := advance_exec P X Y
    (dropTape (dropTape tape t) u) b a d k l (by omega) (by omega)
    ((keep 9 (by decide) (by decide) (by decide)).trans base.2.2)
    ((keep 18 (by decide) (by decide) (by decide)).trans h18)
    ((keep 19 (by decide) (by decide) (by decide)).trans h19)
    ((bkeep 4 (by decide) (by decide)).trans r4) b5
  refine ⟨t+(u+6),by omega,z,.seq first (.seq second last),zm.trans (bm.trans rm),?_,
    regs,z18,z19,?_,?_⟩
  · intro j hj
    exact (zkeep j (by omega)).trans (keep j (by omega) (by omega) (by omega))
  · rw [zkeep 20 (by decide),b20,Nat.sub_sub]
  · rw [zkeep 21 (by decide),keep 21 (by decide) (by decide) (by decide),h21]

end XYSort.RAM.MS
end

-- Solutions.MergeRuns
section
namespace XYSort.RAM.MS
variable {n : ℕ} {X Y : Fin n → ℝ} {w : ℕ} {xs ys : List (Cell n)}
theorem Runs.one (X Y : Fin n → ℝ) (xs : List (Cell n)) : Runs X Y 1 xs := by
  intro i
  cases xs.drop (i*1) <;> simp [Sorted]

theorem Runs.sorted (h : Runs X Y w xs) (hw : xs.length ≤ w) : Sorted X Y xs := by
  simpa only [Nat.zero_mul,List.drop_zero,List.take_of_length_le hw] using h 0

theorem Runs.tail (h : Runs X Y w xs) : Runs X Y w ((xs.drop w).drop w) := by
  intro i
  simpa only [List.drop_drop,Nat.add_mul,two_mul,add_comm (i*w)] using h (i+2)

theorem Sorted.merge (h : Sorted X Y xs) (h' : Sorted X Y ys) :
    Sorted X Y (xs.merge ys (Charged.sumCmp X Y)) := by
  have ht : ∀ a b c, Charged.sumCmp X Y a b → Charged.sumCmp X Y b c →
      Charged.sumCmp X Y a c := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hf : ∀ a b, Charged.sumCmp X Y a b || Charged.sumCmp X Y b a := by
    simp only [Charged.sumCmp_eq,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have eq (l : List (Cell n)) :
      l.Pairwise (fun a b => Charged.sumCmp X Y a b = true) ↔ Sorted X Y l := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq,Sorted]
  exact (eq _).mp (List.pairwise_merge ht hf _ _ ((eq xs).mpr h) ((eq ys).mpr h'))

/-- Prepend the merged first two runs to the processed suffix. A short
merge is possible only when the suffix is empty. -/
theorem Runs.cons_merge (h : Runs X Y w xs) (hw : 0 < w)
    (perm : ys.Perm ((xs.drop w).drop w)) (hs : Runs X Y (2*w) ys) :
    let zs := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y) ++ ys
    zs.Perm xs ∧ Runs X Y (2*w) zs := by
  let z := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y)
  have h₁ : Sorted X Y (xs.take w) := by simpa using h 0
  have h₂ : Sorted X Y ((xs.drop w).take w) := by simpa using h 1
  have hz : Sorted X Y z := h₁.merge h₂
  have hzperm : z.Perm (xs.take w ++ (xs.drop w).take w) := List.merge_perm_append _
  have all : (z ++ ys).Perm xs := by
    simpa only [List.append_assoc,List.take_append_drop] using hzperm.append perm
  have cut : (z ++ ys).take (2*w) = z ∧ (z ++ ys).drop (2*w) = ys := by
    have len : z.length = min (2*w) xs.length := by
      rw [hzperm.length_eq,List.length_append,List.length_take,List.length_take,List.length_drop]
      omega
    by_cases long : 2*w ≤ xs.length
    · rw [← (len.trans (min_eq_left long)),List.take_append_length,List.drop_append_length]
      exact ⟨rfl,rfl⟩
    · have hy : ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [perm.length_eq,List.length_drop,List.length_drop]
        omega
      have hh : z.length ≤ 2*w := by omega
      rw [hy,List.append_nil,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]
      exact ⟨rfl,rfl⟩
  refine ⟨all,?_⟩
  change Runs X Y (2*w) (z ++ ys)
  rintro (_|i)
  · rw [Nat.zero_mul,List.drop_zero,cut.1]
    exact hz
  · rw [Nat.succ_mul i (2*w),Nat.add_comm (i*(2*w)),← List.drop_drop,cut.2]
    exact hs i

end XYSort.RAM.MS
end

-- Solutions.MergeRound
section
namespace XYSort.RAM.MS
variable {n : ℕ} {pass : Cmd} (P : Program) (X Y : Fin n → ℝ)
def RoundRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 22 = a ∧ s.reg 23 = d ∧ s.reg 24 = l ∧ s.reg 25 = w

def Outside (s z : Data) (a d l : ℕ) : Prop :=
  ∀ j, (j < a ∨ a+l ≤ j) → (j < d ∨ d+l ≤ j) → z.mem j = s.mem j

end XYSort.RAM.MS
end

-- Solutions.Perturb
section
namespace XYSort
open Finset Filter Topology
variable {n : ℕ}
namespace Perturbation
variable {X Y : Fin n → ℝ} {C : ℕ} {ε : ℝ}
theorem gap_pos (h : Perturbation X Y C ε) (p q : Cell n)
    (lt : trueRank X Y p < trueRank X Y q) :
    0 < (perturbX X ε q.1 + perturbY Y ε q.2) - (perturbX X ε p.1 + perturbY Y ε p.2) :=
  sub_pos.mpr ((h.rank p q).mp lt)

end Perturbation
end XYSort
end

-- Solutions.Clocked
section
namespace XYSort.RAM
def clockCost (cmd : Cmd) : ℕ := (clock cmd).size

private theorem clock_chain {a b c U V t u : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (ht : t ≤ U*(a-b+1)) (hu : u ≤ V*(b-c+1)) :
    t+u ≤ (U+V)*(a-c+1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ (by omega)))
    (hu.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem clock_add {a b U V t : ℕ} (hs : U+2 ≤ V) (ht : t ≤ U*(a-b+1)) :
    t+2 ≤ V*(a-b+1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  rw [Nat.add_mul]
  omega

private theorem clock_step {a b c K t u : ℕ} (hab : b < a) (hbc : c ≤ b)
    (ht : t ≤ K*(a-1-b+1)) (hu : u ≤ (K+7)*(b-c+1)) :
    1+(1+(1+t))+1+u ≤ (K+7)*(a-c+1) := by
  rw [show a-c+1 = (a-b)+(b-c+1) by omega, Nat.mul_add, Nat.add_mul]
  rw [show a-1-b+1 = a-b by omega] at ht
  omega

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private def CoreBound (cmd : Cmd) : Prop :=
  ∀ (s : Data) (w : ℕ → Fin (radix P n)), s.reg 42 = 1 → s.reg 41 + 1 < radix P n →
    ∃ t z, Exec P X Y w cmd s t z ∧ z.reg 40 = s.reg 40 ∧ z.reg 41 ≤ s.reg 41 ∧
      z.reg 42 = 1 ∧ t ≤ cmd.size * (s.reg 41 - z.reg 41 + 1)

private theorem clock_prim (p : Prim) (hp : p.clockSafe = true) :
    CoreBound P X Y (.prim p) := by
  intro s w h1 _
  have keep (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
      (p.eval P X Y s (w 0)).reg j = s.reg j := by
    cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at hp ⊢ <;>
      omega
  refine ⟨1,_,.prim p,keep 40 (by decide),(keep 41 (by decide)).le,
    (keep 42 (by decide)).trans h1,?_⟩
  simp [Cmd.size,keep 41 (by decide)]

private theorem clock_loop (x y : ℕ) (body : Cmd) (hb : CoreBound P X Y body)
    (s : Data) (w : ℕ → Fin (radix P n)) (h1 : s.reg 42 = 1)
    (space : s.reg 41+1 < radix P n) :
    ∃ t z, Exec P X Y w (clockLoop x y body) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ t ≤ (body.size+7) * (s.reg 41 - z.reg 41 + 1) := by
  generalize hd : s.reg 41 = d
  induction d using Nat.strong_induction_on generalizing s w with
  | h d ih =>
    subst d
    by_cases hg : s.reg 42 ≤ s.reg 41
    · by_cases orig : s.reg x ≤ s.reg y
      · let a := s.write (radix P n) 41 (s.reg 41+radix P n-s.reg 42)
        have spend : a.reg 41 = s.reg 41 - 1 := by
          change (s.reg 41+radix P n-s.reg 42) % radix P n = _
          rw [show s.reg 41+radix P n-s.reg 42 = radix P n+(s.reg 41-1) by omega,
            Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        have dec : Exec P X Y (dropTape (dropTape w 1) 1) (.bin 41 .sub 41 42) s 1 a := .prim _
        obtain ⟨t,b,he,b40,b41,b42,ht⟩ :=
          hb a (dropTape (dropTape (dropTape w 1) 1) 1) h1 (by omega)
        have less : b.reg 41 < s.reg 41 := by omega
        obtain ⟨u,z,loop,z40,z41,hu⟩ := ih _ less b
          (dropTape w (1+(1+(1+t))+1)) b42 (by omega) rfl
        rw [spend] at ht
        exact ⟨_,z,.whileTrue hg (.ifTrue orig (.seq dec he)) loop,
          z40.trans b40, z41.trans less.le, clock_step less z41 ht hu⟩
      · let a := s.write (radix P n) 42 (s.reg 41+s.reg 42)
        have exit : ¬ a.reg 42 ≤ a.reg 41 := by
          change ¬ (s.reg 41+s.reg 42) % radix P n ≤ s.reg 41
          rw [h1,Nat.mod_eq_of_lt space]
          omega
        refine ⟨7,a,.whileTrue hg (.ifFalse orig (.prim (.bin 42 .add 41 42))) (.whileFalse exit),
          rfl,le_rfl,?_⟩
        change 7 ≤ (body.size+7)*(s.reg 41-s.reg 41+1)
        simp
    · exact ⟨2,s,.whileFalse hg,rfl,le_rfl,by simp⟩

private theorem clock_core (cmd : Cmd) (safe : ClockSafe cmd) :
    CoreBound P X Y (clockCore cmd) := by
  induction cmd with
  | skip =>
    intro s w h1 _
    exact ⟨_,s,.skip,rfl,le_rfl,h1,Nat.zero_le _⟩
  | prim p => exact clock_prim P X Y p safe
  | seq a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    obtain ⟨t,b',hb,b40,b41,b42,ht⟩ := ia safe.1 s w h1 space
    obtain ⟨u,z,hz,z40,z41,z42,hu⟩ := ib safe.2 b' (dropTape w t) b42 (by omega)
    exact ⟨_,z,.seq hb hz,z40.trans b40,z41.trans b41,z42,clock_chain b41 z41 ht hu⟩
  | ifLE x y a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    by_cases hg : s.reg x ≤ s.reg y
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ia safe.1 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifTrue hg hz,z40,z41,z42,le_trans (by omega : 1+t ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ib safe.2 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifFalse hg hz,z40,z41,z42,le_trans (by omega : 1+t+1 ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
  | whileLE x y a ih =>
    intro s w h1 space
    obtain ⟨t,z,hz,z40,z41,ht⟩ := clock_loop P X Y x y (clockCore a) (ih safe) s w h1 space
    let r := z.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape w t) (.const 42 1) z 1 r := .prim _
    refine ⟨_,r,.seq hz reset,z40,z41,Nat.mod_eq_of_lt (by omega),?_⟩
    have he : (clockCore (.whileLE x y a)).size = (clockCore a).size + 7 + 1 := by
      simp only [clockCore,clockLoop,Cmd.size,Cmd.const,Cmd.bin]
      omega
    rw [he]
    exact clock_chain z41 (le_refl (z.reg 41)) ht (by simp)

theorem exec_clock_full (tape : ℕ → Fin (radix P n)) (s : Data) (cmd : Cmd)
    (safe : ClockSafe cmd) (space : s.reg 41 + 1 < radix P n) :
    ∃ t z, Exec P X Y tape (clock cmd) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ z.reg 42 = 1 ∧ t ≤ clockCost cmd * (s.reg 41 - z.reg 41 + 1) := by
  let a := s.write (radix P n) 42 1
  have init : Exec P X Y tape (.const 42 1) s 1 a := .prim _
  obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := clock_core P X Y cmd safe a (dropTape tape 1)
    (Nat.mod_eq_of_lt (by omega)) space
  refine ⟨_,z,.seq init hz,z40,z41,z42,?_⟩
  exact clock_chain (le_refl (s.reg 41)) z41 (by simp : 1 ≤ 1*(s.reg 41-s.reg 41+1)) ht

end XYSort.RAM
end

-- Solutions.ClockSim
section
namespace XYSort.RAM
/-- The source and instrumented states agree on ordinary registers and memory. -/
structure ClockAgree (s a : Data) : Prop where
  mem : a.mem = s.mem
  reg : ∀ j, clockOrdinary j = true → a.reg j = s.reg j

variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ} {s a b z : Data}
  {tape : ℕ → Fin (radix P n)} {cmd : Cmd}
theorem ClockAgree.refl (s : Data) : ClockAgree s s := ⟨rfl,fun _ _ => rfl⟩

theorem ClockAgree.protected_write (h : ClockAgree s a) {j : ℕ}
    (hj : clockOrdinary j = false) (B v : ℕ) : ClockAgree s (a.write B j v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  have ne : i ≠ j := by rintro rfl; simp [hi] at hj
  exact (show (a.write B j v).reg i = a.reg i from if_neg ne).trans (h.reg i hi)

theorem ClockAgree.write (h : ClockAgree s a) (B d v : ℕ) :
    ClockAgree (s.write B d v) (a.write B d v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  simp [Data.write,h.reg i hi]

private theorem ClockAgree.readSum_eq (h : ClockAgree s a) (X Y : Fin n → ℝ)
    {l : List (Bool × ℕ)} (hl : l.all (fun p => clockOrdinary p.2) = true) :
    readSum X Y (a.atPC 0) l = readSum X Y (s.atPC 0) l := by
  unfold readSum
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨side,j⟩ hj
  simp only [Data.atPC,h.reg j (List.all_eq_true.mp hl (side,j) hj)]
  rfl

private theorem ClockAgree.eval (h : ClockAgree s a) (X Y : Fin n → ℝ)
    (p : Prim) (det : p.clockDeterministic = true) (v w : Fin (radix P n)) :
    ClockAgree (p.eval P X Y s v) (p.eval P X Y a w) := by
  cases p with
  | const d i => exact h.write _ _ _
  | bin d op i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.reg i hi,h.reg j hj]
    exact h.write _ _ _
  | load d i =>
    simp only [Prim.eval,h.mem,h.reg i det]
    exact h.write _ _ _
  | store i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    exact ⟨by simp only [Prim.eval,Data.store,h.mem,h.reg i hi,h.reg j hj],h.reg⟩
  | random d => cases det
  | query d l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.readSum_eq X Y hl,h.readSum_eq X Y hr]
    exact h.write _ _ _

private theorem clock_preserves (p : Prim) (safe : p.clockSafe = true)
    (X Y : Fin n → ℝ) (a : Data) (w : Fin (radix P n))
    (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
    (p.eval P X Y a w).reg j = a.reg j := by
  cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at safe ⊢ <;> omega

private theorem prepend_loop {x y : ℕ} {body post : Cmd}
    (guard : s.reg x ≤ s.reg y)
    (step : Exec P X Y (dropTape tape 1) body s t b)
    (tail : Exec P X Y (dropTape tape (1+t+1)) (.seq (.whileLE x y body) post) b u z) :
    ∃ v, Exec P X Y tape (.seq (.whileLE x y body) post) s v z := by
  have drops (i j : ℕ) : dropTape (dropTape tape i) j = dropTape tape (i+j) := by
    funext k
    simp only [dropTape,Nat.add_assoc]
  cases tail with
  | seq loop reset =>
    rw [drops] at reset
    exact ⟨_,.seq (.whileTrue guard step loop) reset⟩

/-- Simulation invariant. At most the original runtime in fuel can be
spent, so each suffix in the source derivation still has sufficient fuel. -/
theorem Exec.clock_core_sim (e : Exec P X Y tape cmd s t z)
    (safe : ClockSafe cmd) (det : ClockDeterministic cmd)
    (h : ClockAgree s a) (one : a.reg 42 = 1) (fuel : t ≤ a.reg 41)
    (space : a.reg 41 + 1 < radix P n) (other : ℕ → Fin (radix P n)) :
    ∃ u y, Exec P X Y other (clockCore cmd) a u y ∧ ClockAgree z y ∧
      y.reg 40 = a.reg 40 ∧ y.reg 42 = 1 ∧ y.reg 41 ≤ a.reg 41 ∧
      a.reg 41 ≤ y.reg 41+t := by
  induction e generalizing a other with
  | skip => exact ⟨_,a,.skip,h,rfl,one,le_rfl,le_rfl⟩
  | @prim tape s p =>
    have keep := clock_preserves p safe X Y a (other 0)
    exact ⟨_,_,.prim p,h.eval X Y p det (tape 0) (other 0),keep 40 (by decide),
      (keep 42 (by decide)).trans one,(keep 41 (by decide)).le,
      (keep 41 (by decide)).symm.le.trans (Nat.le_add_right _ _)⟩
  | seq _ _ ia ib =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    obtain ⟨da,db⟩ := Bool.and_eq_true _ _ |>.mp det
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ := ia sa da h one (by omega) space other
    obtain ⟨u,y,hy,out,y40,y42,y41,ylo⟩ :=
      ib sb db agree b42 (by omega) (by omega) (dropTape other t)
    exact ⟨_,y,.seq hb hy,out,y40.trans b40,y42,y41.trans b41,by omega⟩
  | @ifTrue _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨sa,_⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,da,_⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sa da h one (by omega) space (dropTape other 1)
    have g : a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifTrue g hb,out,b40,b42,b41,by omega⟩
  | @ifFalse _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨_,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,_,db⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sb db h one (by omega) space (dropTape other 1)
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifFalse g hb,out,b40,b42,b41,by omega⟩
  | @whileFalse _ x y _ body guard =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x det.1.1,h.reg y det.1.2]; exact guard
    let b := a.write (radix P n) 42 (a.reg 41+a.reg 42)
    have exit : ¬ b.reg 42 ≤ b.reg 41 := by
      change ¬ (a.reg 41+a.reg 42) % radix P n ≤ a.reg 41
      rw [one,Nat.mod_eq_of_lt space]
      omega
    have loop : Exec P X Y other (clockLoop x y (clockCore body)) a 7 b :=
      .whileTrue (by omega) (.ifFalse g (.prim (.bin 42 .add 41 42))) (.whileFalse exit)
    have agree : ClockAgree _ b := h.protected_write (j := 42) rfl _ _
    let r := b.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape other 7) (.const 42 1) b 1 r := .prim _
    exact ⟨_,r,.seq loop reset,agree.protected_write (j := 42) rfl _ _,rfl,
      Nat.mod_eq_of_lt (by omega),le_rfl,Nat.le_add_right _ _⟩
  | @whileTrue _ x y body _ _ _ _ _ guard _ _ first rest =>
    have parts := det
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at parts
    have g : a.reg x ≤ a.reg y := by rw [h.reg x parts.1.1,h.reg y parts.1.2]; exact guard
    let d := a.write (radix P n) 41 (a.reg 41+radix P n-a.reg 42)
    have spend : d.reg 41 = a.reg 41-1 := by
      change (a.reg 41+radix P n-a.reg 42) % radix P n = _
      rw [show a.reg 41+radix P n-a.reg 42 = radix P n+(a.reg 41-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    have hd : ClockAgree _ d := h.protected_write (j := 41) rfl _ _
    have dec : Exec P X Y (dropTape (dropTape other 1) 1) (.bin 41 .sub 41 42) a 1 d := .prim _
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ :=
      first safe parts.2 hd one (by omega) (by omega) (dropTape (dropTape (dropTape other 1) 1) 1)
    obtain ⟨u,r,hr,out,r40,r42,r41,rlo⟩ := rest safe det agree b42 (by omega) (by omega)
      (dropTape other (1+(1+(1+t))+1))
    obtain ⟨v,hv⟩ := prepend_loop (x := 42) (y := 41) (tape := other) (s := a)
      (body := .ifLE x y (.seq (.bin 41 .sub 41 42) (clockCore body)) (.bin 42 .add 41 42))
      (post := .const 42 1) (by omega) (.ifTrue g (.seq dec hb)) hr
    exact ⟨v,r,hv,out,r40.trans b40,r42,by omega,by omega⟩

end XYSort.RAM
end

-- Solutions.GapCompare
section
namespace XYSort.RAM.Gap
open MS
variable {n m b C : ℕ} {ε : ℝ} {X Y : Fin n → ℝ} {E : Fin m → Cell n}
    {y : Fin m → Query b} {s z : Data} {P : Program}
abbrev Src (y : Fin m → Query b) := {i : Fin m // destination i (y i)<m}

def target (i : Src y) : Fin m := ⟨_,i.property⟩

noncomputable def value (X Y : Fin n → ℝ) (ε : ℝ) (E : Fin m → Cell n) (i : Src y) : ℝ :=
  (perturbX X ε (E (target i)).1 + perturbY Y ε (E (target i)).2) -
  (perturbX X ε (E i.val).1 + perturbY Y ε (E i.val).2)

theorem value_pos (pert : Perturbation X Y C ε) (mono : StrictMono (trueRank X Y ∘ E))
    (i : Src y) : 0 < value X Y ε E i := by
  apply pert.gap_pos
  apply mono
  change i.val.val < destination i.val (y i.val)
  unfold destination
  omega

structure Input (s : Data) (E : Fin m → Cell n) (y : Fin m → Query b) : Prop where
  dest : ∀ i, s.mem (1+2*n^2+i.val) = destination i (y i)
  cells : ∀ i, s.mem (1+4*n^2+i.val) = (indexCell n (E i)).val

structure Cfg (P : Program) (X Y : Fin n → ℝ) (ε : ℝ) (C m : ℕ) : Prop where
  pert : Perturbation X Y C ε
  arity : 4 ≤ C
  size : m ≤ n^2
  space : 1+5*n^2 < radix P n
  large : 2 ≤ n

def keepReg (j : ℕ) := j ≤ 9 ∨ 18≤j ∧ j≤25 ∨ j=32 ∨ j=33 ∨ 38≤j

def StableRegs (s z : Data) := ∀ j, keepReg j → z.reg j=s.reg j

theorem StableRegs.trans {d : Data} (h : StableRegs s d) (g : StableRegs d z) : StableRegs s z :=
  fun j hj => (g j hj).trans (h j hj)

def lhs : List (Bool × ℕ) := [(false,26),(true,27),(false,28),(true,29)]

def rhs : List (Bool × ℕ) := [(false,30),(true,31),(false,34),(true,35)]

def Decoded (s : Data) (a b c d : Cell n) :=
  s.reg 26=a.1.val ∧ s.reg 27=a.2.val ∧ s.reg 28=b.1.val ∧ s.reg 29=b.2.val ∧
  s.reg 30=c.1.val ∧ s.reg 31=c.2.val ∧ s.reg 34=d.1.val ∧ s.reg 35=d.2.val ∧
  s.reg 36=(indexCell n a).val+(indexCell n b).val ∧
  s.reg 37=(indexCell n c).val+(indexCell n d).val

private theorem perturb_lt (cfg : Cfg P X Y ε C m) (i j : Src y)
    (vals : Decoded s (E (target i)) (E j.val) (E (target j)) (E i.val)) :
    let u := readSum X Y (s.atPC 0) lhs
    let v := readSum X Y (s.atPC 0) rhs
    value X Y ε E i < value X Y ε E j ↔ u<v ∨ u=v ∧ s.reg 36<s.reg 37 := by
  intro u v
  have key := (cfg.pert.compare (s.atPC 0) lhs rhs cfg.arity cfg.arity).1
  obtain ⟨a,b,c,d,e,f,g,h,hl,hr⟩ := vals
  have tie : readTie n (s.atPC 0) lhs < readTie n (s.atPC 0) rhs ↔ s.reg 36 < s.reg 37 := by
    simp [readTie,lhs,rhs,Data.atPC,a,b,c,d,e,f,g,h,hl,hr,indexCell_val]
    omega
  rw [tie] at key
  rw [← key]
  simp [readSum,lhs,rhs,Data.atPC,a,b,c,d,e,f,g,h,value]
  constructor <;> intro lt <;> linarith

def loadEndpoints : List Prim :=
  [.bin 10 .mul 0 0,.bin 10 .add 10 10,.bin 26 .add 1 10,.bin 27 .add 26 10,
   .bin 13 .add 26 11,.load 13 13,.bin 13 .add 27 13,.load 13 13,
   .bin 14 .add 27 12,.load 14 14,
   .bin 15 .add 26 12,.load 15 15,.bin 15 .add 27 15,.load 15 15,
   .bin 16 .add 27 11,.load 16 16]

def decode : List Prim :=
  [.bin 26 .div 13 0,.bin 27 .rem 13 0,.bin 28 .div 14 0,.bin 29 .rem 14 0,
   .bin 30 .div 15 0,.bin 31 .rem 15 0,.bin 34 .div 16 0,.bin 35 .rem 16 0,
   .bin 36 .add 13 14,.bin 37 .add 15 16,.const 10 2]

def query : Cmd :=
  .seq (.query 17 lhs rhs)
    (.seq (.ifLE 37 36 (.bin 17 .add 17 1) .skip) (.bin 17 .div 17 10))

def compareGaps : Cmd := .seq (straight loadEndpoints) (.seq (straight decode) query)

def cmpCmd : Cmd := .seq (straight [.load 11 3,.load 12 2]) compareGaps

theorem cmp_safe : ClockSafe cmpCmd := by rfl

theorem cmp_det : ClockDeterministic cmpCmd := by rfl

variable (P : Program) (X Y : Fin n → ℝ)
private theorem load_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (cfg : Cfg P X Y ε C m) (base : Base n s) (input : Input s E y) (i j : Src y)
    (hi : s.reg 11=i.val.val) (hj : s.reg 12=j.val.val) :
    ∃ z, Exec P X Y tape (straight loadEndpoints) s 16 z ∧ z.mem=s.mem ∧ StableRegs s z ∧
      z.reg 13=(indexCell n (E (target i))).val ∧ z.reg 14=(indexCell n (E j.val)).val ∧
      z.reg 15=(indexCell n (E (target j))).val ∧ z.reg 16=(indexCell n (E i.val)).val := by
  have sz := cfg.size
  have sp := cfg.space
  have n2 : n^2 < radix P n := by omega
  have a2 : 1+2*n^2<radix P n := by omega
  have a4 : 1+4*n^2<radix P n := by omega
  have d (r : Fin m) : (1+2*n^2+r.val)%radix P n=1+2*n^2+r.val := Nat.mod_eq_of_lt (by omega)
  have e (r : Fin m) : (1+4*n^2+r.val)%radix P n=1+4*n^2+r.val := Nat.mod_eq_of_lt (by omega)
  have f (r : Src y) : s.mem (1+2*n^2+r.val.val)%radix P n = (target r).val := by
    rw [input.dest]
    exact Nat.mod_eq_of_lt ((target r).isLt.trans_le (by omega))
  have g (r : Fin m) : s.mem (1+4*n^2+r.val)%radix P n = (indexCell n (E r)).val := by
    rw [input.cells]
    exact Nat.mod_eq_of_lt ((indexCell n (E r)).isLt.trans n2)
  refine ⟨_,straight_exec P X Y loadEndpoints tape s,rfl,?_,?_⟩
  · intro r hr
    unfold keepReg at hr
    simp only [loadEndpoints,calculate,Prim.eval,Data.write,show r≠10 by omega,
      show r≠13 by omega,show r≠14 by omega,show r≠15 by omega,show r≠16 by omega,
      show r≠26 by omega,show r≠27 by omega,if_false]
  · simp (config := {decide := true}) only [loadEndpoints,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,hi,hj,← sq,Nat.mod_eq_of_lt n2,
      show n^2+n^2=2*n^2 by omega,
      Nat.mod_eq_of_lt (show 2*n^2<radix P n by omega),Nat.mod_eq_of_lt a2,
      show 1+2*n^2+2*n^2=1+4*n^2 by omega,Nat.mod_eq_of_lt a4,
      d i.val,d j.val,e (target i),e (target j),e i.val,e j.val,
      f i,f j,g i.val,g j.val,g (target i),g (target j),and_self]

private theorem decode_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (space : 1+5*n^2<radix P n) (base : Base n s) (a b c d : Cell n)
    (h13 : s.reg 13=(indexCell n a).val) (h14 : s.reg 14=(indexCell n b).val)
    (h15 : s.reg 15=(indexCell n c).val) (h16 : s.reg 16=(indexCell n d).val) :
    ∃ z, Exec P X Y tape (straight decode) s 11 z ∧ z.mem=s.mem ∧ StableRegs s z ∧
      z.reg 10=2 ∧ Decoded z a b c d := by
  have m1 := (indexCell n a).isLt
  have m2 := (indexCell n b).isLt
  have m3 := (indexCell n c).isLt
  have m4 := (indexCell n d).isLt
  have row (u : Fin n) := Nat.mod_eq_of_lt (u.isLt.trans (input_fits P))
  have left : (indexCell n a).val+(indexCell n b).val < radix P n := by omega
  have right : (indexCell n c).val+(indexCell n d).val < radix P n := by omega
  refine ⟨_,straight_exec P X Y decode tape s,rfl,?_,?_⟩
  · intro j hj
    unfold keepReg at hj
    simp only [decode,calculate,Prim.eval,Data.write,show j≠10 by omega,show j≠26 by omega,
      show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,
      show j≠31 by omega,show j≠34 by omega,show j≠35 by omega,show j≠36 by omega,
      show j≠37 by omega,if_false]
  · simp (config := {decide := true}) only [Decoded,decode,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,h13,h14,h15,h16,(indexCell_decode a).1,(indexCell_decode a).2,
      (indexCell_decode b).1,(indexCell_decode b).2,(indexCell_decode c).1,(indexCell_decode c).2,
      (indexCell_decode d).1,(indexCell_decode d).2,row,Nat.mod_eq_of_lt left,
      Nat.mod_eq_of_lt right,Nat.mod_eq_of_lt (show 2<radix P n by omega),and_self]

private theorem query_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (cfg : Cfg P X Y ε C m) (base : Base n s) (two : s.reg 10=2)
    (i j : Src y) (vals : Decoded s (E (target i)) (E j.val) (E (target j)) (E i.val)) :
    ∃ z, Exec P X Y tape query s 4 z ∧ z.mem=s.mem ∧ StableRegs s z ∧
      (z.reg 17=0 ↔ value X Y ε E i < value X Y ε E j) := by
  let a := readSum X Y (s.atPC 0) lhs
  let b := readSum X Y (s.atPC 0) rhs
  let code := if a<b then 0 else if a=b then 1 else 2
  have cmp : value X Y ε E i < value X Y ε E j ↔ a<b ∨ a=b ∧ s.reg 36<s.reg 37 :=
    perturb_lt cfg i j vals
  have hcode : code ≤ 2 := by unfold code; split_ifs <;> decide
  have space := cfg.space
  have big := Nat.pow_le_pow_left cfg.large 2
  have three : 3<radix P n := by omega
  let v := s.write (radix P n) 17 code
  have step : Exec P X Y tape (.query 17 lhs rhs) s 1 v := .prim _
  have v17 : v.reg 17=code := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.reg 37≤s.reg 36
  · let w := v.write (radix P n) 17 (v.reg 17+v.reg 1)
    have w17 : w.reg 17=code+1 := by
      change (v.reg 17+s.reg 1)%radix P n=_
      rw [v17,base.2.1,Nat.mod_eq_of_lt (by omega)]
    refine ⟨_,.seq step (.seq (.ifTrue (show v.reg 37≤v.reg 36 from h) (.prim (.bin 17 .add 17 1))) (.prim (.bin 17 .div 17 10))),
      rfl,?_,?_⟩
    · intro r hr
      unfold keepReg at hr
      simp only [v,Prim.eval,Data.write,show r≠17 by omega,if_false]
    · change (w.reg 17/s.reg 10)%radix P n=0 ↔ _
      rw [w17,two,Nat.mod_eq_of_lt (by omega),cmp]
      unfold code
      split_ifs with lt eq <;> simp [*,h.not_gt]
  · refine ⟨_,.seq step (.seq (.ifFalse (show ¬v.reg 37≤v.reg 36 from h) .skip) (.prim (.bin 17 .div 17 10))),rfl,?_,?_⟩
    · intro r hr
      unfold keepReg at hr
      simp only [v,Prim.eval,Data.write,show r≠17 by omega,if_false]
    · change (v.reg 17/s.reg 10)%radix P n=0 ↔ _
      rw [v17,two,Nat.mod_eq_of_lt (by omega),cmp]
      unfold code
      split_ifs with lt eq <;> simp [*,Nat.lt_of_not_ge h]

theorem compareGaps_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (cfg : Cfg P X Y ε C m) (base : Base n s) (input : Input s E y) (i j : Src y)
    (hi : s.reg 11=i.val.val) (hj : s.reg 12=j.val.val) :
    ∃ z, Exec P X Y tape compareGaps s 31 z ∧ z.mem=s.mem ∧ StableRegs s z ∧
      (z.reg 17=0 ↔ value X Y ε E i < value X Y ε E j) := by
  have transfer {z} (st : StableRegs s z) : Base n z :=
    ⟨(st 0 (by unfold keepReg; decide)).trans base.1,(st 1 (by unfold keepReg; decide)).trans base.2.1,
      (st 9 (by unfold keepReg; decide)).trans base.2.2⟩
  obtain ⟨v,ev,mv,kv,a,b,c,d⟩ := load_correct P X Y tape s cfg base input i j hi hj
  obtain ⟨w,ew,mw,kw,two,vals⟩ := decode_correct P X Y (dropTape tape 16) v cfg.space
    (transfer kv) _ _ _ _ a b c d
  obtain ⟨z,ez,mz,kz,comp⟩ := query_correct P X Y (dropTape (dropTape tape 16) 11)
    w cfg (transfer (kv.trans kw)) two i j vals
  exact ⟨z,.seq ev (.seq ew ez),mz.trans (mw.trans mv),kv.trans (kw.trans kz),comp⟩

end XYSort.RAM.Gap
end

-- Solutions.IDRuns
section
namespace XYSort.RAM.IDSort
open MS
variable {α : Type} {n : ℕ} {s z : Data} {P : Program} {X Y : Fin n → ℝ}
  {key : α → ℝ} {code : α → ℕ} {limit cost : ℕ} {valid : Data → Prop} {cmp : Cmd}
  {w : ℕ} {xs ys : List α}
def Keep (s z : Data) (r : ℕ) :=
  ∀ j, j<2 ∨ j=9 ∨ r<j ∧ j≤25 ∨ j=32 ∨ j=33 ∨ 38≤j → z.reg j=s.reg j

def Preserves (s z : Data) :=
  ∀ j, j≤9 ∨ 18≤j ∧ j≤25 ∨ j=32 ∨ j=33 ∨ 38≤j → z.reg j=s.reg j

def ArrayAt (code : α → ℕ) (s : Data) (u : ℕ) (xs : List α) : Prop :=
  ∀ i (h : i < xs.length), s.mem (u+i) = code xs[i]

def IsSorted (key : α → ℝ) (xs : List α) :=
  xs.Pairwise (fun a b => key a ≤ key b)

def Segments (key : α → ℝ) (w : ℕ) (xs : List α) :=
  ∀ i : ℕ, IsSorted key ((xs.drop (i*w)).take w)

noncomputable def lessEq (key : α → ℝ) (x y : α) : Bool := decide (key x ≤ key y)

theorem lessEq_eq (key : α → ℝ) (x y : α) : lessEq key x y = decide (key x ≤ key y) := rfl

structure CmpSpec (P : Program) (X Y : Fin n → ℝ) (cmp : Cmd) (key : α → ℝ)
    (code : α → ℕ) (limit cost : ℕ) (valid : Data → Prop) : Prop where
  size : ∀ x, code x<n^2
  frame : ∀ {s z : Data}, valid s → (∀ j<limit, z.mem j=s.mem j) → valid z
  run : ∀ (tape : ℕ → Fin (radix P n)) (s : Data),
    Base n s → valid s → ∀ x y, s.mem (s.reg 3) = code x → s.mem (s.reg 2) = code y →
    ∃ t ≤ cost, ∃ z, Exec P X Y tape cmp s t z ∧ z.mem=s.mem ∧
      Preserves s z ∧ (z.reg 17=0 ↔ key x < key y)

theorem Segments.one (key : α → ℝ) (xs : List α) : Segments key 1 xs := by
  intro i
  cases xs.drop (i*1) <;> simp [IsSorted]

theorem Segments.sorted (h : Segments key w xs) (hw : xs.length ≤ w) : IsSorted key xs := by
  simpa only [Nat.zero_mul,List.drop_zero,List.take_of_length_le hw] using h 0

theorem Segments.tail (h : Segments key w xs) : Segments key w ((xs.drop w).drop w) := by
  intro i
  simpa only [List.drop_drop,Nat.add_mul,two_mul,add_comm (i*w)] using h (i+2)

theorem IsSorted.merge (h : IsSorted key xs) (h' : IsSorted key ys) :
    IsSorted key (xs.merge ys (lessEq key)) := by
  have ht : ∀ a b c, lessEq key a b → lessEq key b c →
      lessEq key a c := by
    simp only [lessEq_eq,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hf : ∀ a b, lessEq key a b || lessEq key b a := by
    simp only [lessEq_eq,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have eq (l : List α) :
      l.Pairwise (fun a b => lessEq key a b = true) ↔ IsSorted key l := by
    simp only [lessEq_eq,decide_eq_true_eq,IsSorted]
  exact (eq _).mp (List.pairwise_merge ht hf _ _ ((eq xs).mpr h) ((eq ys).mpr h'))

/-- Prepend the merged first two runs to the processed suffix. A short
merge is possible only when the suffix is empty. -/
theorem Segments.cons_merge (h : Segments key w xs) (hw : 0 < w)
    (perm : ys.Perm ((xs.drop w).drop w)) (hs : Segments key (2*w) ys) :
    let zs := (xs.take w).merge ((xs.drop w).take w) (lessEq key) ++ ys
    zs.Perm xs ∧ Segments key (2*w) zs := by
  let z := (xs.take w).merge ((xs.drop w).take w) (lessEq key)
  have h₁ : IsSorted key (xs.take w) := by simpa using h 0
  have h₂ : IsSorted key ((xs.drop w).take w) := by simpa using h 1
  have hz : IsSorted key z := h₁.merge h₂
  have hzperm : z.Perm (xs.take w ++ (xs.drop w).take w) := List.merge_perm_append _
  have all : (z ++ ys).Perm xs := by
    simpa only [List.append_assoc,List.take_append_drop] using hzperm.append perm
  have cut : (z ++ ys).take (2*w) = z ∧ (z ++ ys).drop (2*w) = ys := by
    have len : z.length = min (2*w) xs.length := by
      rw [hzperm.length_eq,List.length_append,List.length_take,List.length_take,List.length_drop]
      omega
    by_cases long : 2*w ≤ xs.length
    · rw [← (len.trans (min_eq_left long)),List.take_append_length,List.drop_append_length]
      exact ⟨rfl,rfl⟩
    · have hy : ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [perm.length_eq,List.length_drop,List.length_drop]
        omega
      have hh : z.length ≤ 2*w := by omega
      rw [hy,List.append_nil,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]
      exact ⟨rfl,rfl⟩
  refine ⟨all,?_⟩
  change Segments key (2*w) (z ++ ys)
  rintro (_|i)
  · rw [Nat.zero_mul,List.drop_zero,cut.1]
    exact hz
  · rw [Nat.succ_mul i (2*w),Nat.add_comm (i*(2*w)),← List.drop_drop,cut.2]
    exact hs i

end XYSort.RAM.IDSort
end

-- Solutions.IDMerge
section
namespace XYSort.RAM.IDSort
open MS
def mergeKeyBody (cmp : Cmd) : Cmd :=
  .ifLE 4 9 (straight (copyHead 3 5))
    (.ifLE 5 9 (straight (copyHead 2 4))
      (.seq cmp
        (.ifLE 17 9 (straight (copyHead 3 5)) (straight (copyHead 2 4)))))

def mergeKeyCmd (cmp : Cmd) : Cmd := .whileLE 1 8 (mergeKeyBody cmp)

variable {α : Type} {n a b d k l : ℕ} {s v z : Data}
  {key : α → ℝ} {code : α → ℕ} {limit cost : ℕ} {valid : Data → Prop} {cmp : Cmd}
  {x : α} {xs : List α}
def Shifted (code : α → ℕ) (s z : Data) (d : ℕ) (p : α) (a b k l : ℕ) : Prop :=
  Keep s z 17 ∧ (∀ i, z.mem i = if i = d then code p else s.mem i) ∧
    MergeRegs z a b (d+1) k l

private theorem lifted {x : α} (sz : code x<n^2)
    (h : MergeStep.Moved s z d ((indexCell n).symm ⟨code x,sz⟩) a b k l) :
    Shifted code s z d x a b k l := by
  refine ⟨fun j hj => h.1 j (by omega),?_,h.2.2⟩
  intro i
  rw [h.2.1,Equiv.apply_symm_apply]

private theorem copy_left (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (x : α) (sz : code x<n^2) (space : n^2 ≤ radix P n)
    (fit : a+1 < radix P n) (out : d+(k+1+l) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d (k+1) l)
    (head : s.mem a = code x) :
    ∃ z, Exec P X Y tape (straight (copyHead 2 4)) s 6 z ∧ Shifted code s z d x (a+1) b k l := by
  obtain ⟨z,ez,post⟩ := MergeStep.copy_left P X Y tape s ((indexCell n).symm ⟨_,sz⟩)
    space fit out base regs (by rw [Equiv.apply_symm_apply]; exact head)
  exact ⟨z,ez,lifted sz post⟩

private theorem copy_right (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (x : α) (sz : code x<n^2) (space : n^2 ≤ radix P n)
    (fit : b+1 < radix P n) (out : d+(k+(l+1)) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d k (l+1))
    (head : s.mem b = code x) :
    ∃ z, Exec P X Y tape (straight (copyHead 3 5)) s 6 z ∧ Shifted code s z d x a (b+1) k l := by
  obtain ⟨z,ez,post⟩ := MergeStep.copy_right P X Y tape s ((indexCell n).symm ⟨_,sz⟩)
    space fit out base regs (by rw [Equiv.apply_symm_apply]; exact head)
  exact ⟨z,ez,lifted sz post⟩

private theorem split_head (h : ArrayAt code s a (x::xs)) :
    s.mem a = code x ∧ ArrayAt code s (a+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  have e := h (i+1) (by simp [hi])
  rw [List.getElem_cons_succ] at e
  simpa only [Nat.add_assoc, Nat.add_comm i 1] using e

private theorem before_compare (hm : v.mem = s.mem)
    (hr : Preserves s v)
    (h : Shifted code v z d x a b k l) : Shifted code s z d x a b k l :=
  ⟨fun j hj => (h.1 j (by omega)).trans (hr j (by omega)),
    fun i => by rw [h.2.1,hm],h.2.2⟩

/-- The lengths of the unread suffixes sum to one less than the original
length, and their end addresses stay fixed. -/
private theorem mergeStep (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : CmpSpec P X Y cmp key code limit cost valid) (s : Data) (good : valid s) (xs ys : List α) (a b d : ℕ)
    (pos : 0 < xs.length+ys.length) (space : n^2 ≤ radix P n)
    (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : ArrayAt code s a xs) (hy : ArrayAt code s b ys) :
    ∃ t ≤ cost+12, ∃ z x, ∃ (us vs : List α) (a' b' : ℕ),
      Exec P X Y tape (mergeKeyBody cmp) s t z ∧ Shifted code s z d x a' b' us.length vs.length ∧
      xs.merge ys (lessEq key) = x :: us.merge vs (lessEq key) ∧
      us.length+vs.length+1 = xs.length+ys.length ∧
      ArrayAt code s a' us ∧ ArrayAt code s b' vs ∧ a ≤ a' ∧ b ≤ b' ∧
      a'+us.length = a+xs.length ∧ b'+vs.length = b+ys.length := by
  have zero := base.2.2
  have rk := regs.2.2.1
  have rl := regs.2.2.2.1
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at pos
    | cons y ys =>
      obtain ⟨my,tail⟩ := split_head hy
      simp only [List.length_cons,List.length_nil] at rk hb
      obtain ⟨z,run,post⟩ := copy_right (a:=a) (b:=b) (d:=d) (k:=0) (l:=ys.length)
        P X Y (dropTape tape 1) s y (cfg.size y) space (by omega) hd base regs my
      exact ⟨7,by omega,z,y,[],ys,a,b+1,.ifTrue (by omega) run,post,by simp,
        by simp,hx,tail,le_rfl,by omega,rfl,by simp only [List.length_cons]; omega⟩
  | cons x xs =>
    obtain ⟨mx,tailx⟩ := split_head hx
    simp only [List.length_cons] at rk ha
    have left : ¬s.reg 4 ≤ s.reg 9 := by omega
    let w := dropTape (dropTape tape 1) 1
    cases ys with
    | nil =>
      simp only [List.length_nil] at rl
      obtain ⟨z,run,post⟩ := copy_left (a:=a) (b:=b) (d:=d) (k:=xs.length) (l:=0)
        P X Y w s x (cfg.size x) space (by omega) hd base regs mx
      exact ⟨9,by omega,z,x,xs,[],a+1,b,.ifFalse left (.ifTrue (by omega) run),post,
        by simp,by simp,tailx,hy,by omega,le_rfl,by simp only [List.length_cons]; omega,rfl⟩
    | cons y ys =>
      obtain ⟨my,taily⟩ := split_head hy
      simp only [List.length_cons] at rl hb
      have right : ¬s.reg 5 ≤ s.reg 9 := by omega
      obtain ⟨t,ht,v,compare,mem,reg,order⟩ := cfg.run w s base good y x (by rw [regs.2.1,my]) (by rw [regs.1,mx])
      have bv : Base n v :=
        ⟨(reg 0 (by decide)).trans base.1,(reg 1 (by decide)).trans base.2.1,
          (reg 9 (by decide)).trans zero⟩
      have rv : MergeRegs v a b d (xs.length+1) (ys.length+1) := by
        unfold MergeRegs
        rw [reg 2 (by decide),reg 3 (by decide),reg 4 (by decide),reg 5 (by decide),
          reg 6 (by decide),reg 8 (by decide)]
        exact regs
      let w' := dropTape (dropTape w t) 1
      by_cases lt : key y < key x
      · obtain ⟨z,run,post⟩ := copy_right P X Y w' v y (cfg.size y) space (by omega) hd bv rv
          (by rw [mem,my])
        have take : v.reg 17 ≤ v.reg 9 := by rw [order.mpr lt]; exact Nat.zero_le _
        have cmp : ¬lessEq key x y = true := by
          rw [lessEq_eq]; simp [lt.not_ge]
        refine ⟨1+(1+(t+(1+6))+1)+1,by omega,z,y,x::xs,ys,a,b+1,
          .ifFalse left (.ifFalse right (.seq compare (.ifTrue take run))),
          before_compare mem reg post,?_,?_,hx,taily,le_rfl,by omega,rfl,?_⟩
        · rw [List.merge,if_neg cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      · obtain ⟨z,run,post⟩ := copy_left P X Y w' v x (cfg.size x) space (by omega) hd bv rv
          (by rw [mem,mx])
        have take : ¬v.reg 17 ≤ v.reg 9 := by
          have ne := mt order.mp lt
          rw [bv.2.2]
          omega
        have cmp : lessEq key x y = true := by
          rw [lessEq_eq]; simp [le_of_not_gt lt]
        refine ⟨1+(1+(t+(1+6+1))+1)+1,by omega,z,x,xs,y::ys,a+1,b,
          .ifFalse left (.ifFalse right (.seq compare (.ifFalse take run))),
          before_compare mem reg post,?_,?_,tailx,hy,by omega,le_rfl,?_,rfl⟩
        · rw [List.merge,if_pos cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

private theorem after_head (h : ArrayAt code s a xs)
    (mem : ∀ i, z.mem i = if i = d then code x else s.mem i)
    (sep : a + xs.length ≤ d ∨ d < a) : ArrayAt code z a xs := by
  intro i hi
  rw [mem,if_neg (by omega)]
  exact h _ hi

private theorem prepend_head (h : ArrayAt code z (d+1) xs) (f : Frame s z (d+1) k)
    (head : s.mem d = code x) : ArrayAt code z d (x::xs) := by
  intro i hi
  cases i with
  | zero => exact (f d (.inl (by omega))).trans head
  | succ i =>
    rw [List.getElem_cons_succ,show d+i.succ = d+1+i by omega]
    exact h _ (by simpa using hi)

theorem merge_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : CmpSpec P X Y cmp key code limit cost valid) (s : Data) (xs ys : List α) (a b d : ℕ)
    (below : limit ≤ d) (good : valid s)
    (space : n^2 ≤ radix P n) (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (sepA : Apart a xs.length d (xs.length+ys.length))
    (sepB : Apart b ys.length d (xs.length+ys.length))
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : ArrayAt code s a xs) (hy : ArrayAt code s b ys) :
    ∃ t ≤ (cost+14)*(xs.length+ys.length)+2, ∃ z,
      Exec P X Y tape (mergeKeyCmd cmp) s t z ∧
      Keep s z 17 ∧ Frame s z d (xs.length+ys.length) ∧
      ArrayAt code z d (xs.merge ys (lessEq key)) := by
  generalize et : xs.length + ys.length = r
  induction r generalizing tape s xs ys a b d with
  | zero =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    have nilX : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have nilY : ys = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨2,by omega,s,.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,?_⟩
    simp [nilX,nilY,ArrayAt]
  | succ r ih =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    obtain ⟨t,ct,v,x,us,vs,a',b',step,⟨stable,mem,regs'⟩,eq,len,hu,hv,pa,pb,ea,eb⟩ :=
      mergeStep P X Y (dropTape tape 1) cfg s good xs ys a b d (by omega)
        space ha hb hd base regs hx hy
    have bv : Base n v :=
      ⟨(stable 0 (by decide)).trans base.1,(stable 1 (by decide)).trans one,
        (stable 9 (by decide)).trans base.2.2⟩
    unfold Apart at sepA sepB
    have vu := after_head hu mem (by omega)
    have vv := after_head hv mem (by omega)
    have vg := cfg.frame (z:=v) good (fun j hj => by rw [mem,if_neg (by omega)])
    obtain ⟨j,jcost,z,loop,keep,frame,output⟩ :=
      ih (dropTape tape (1+t+1)) v us vs a' b' (d+1) (by omega) vg (by omega) (by omega)
        (by omega) (by unfold Apart; omega) (by unfold Apart; omega)
        bv regs' vu vv (by omega)
    refine ⟨1+t+1+j,by rw [Nat.mul_succ]; omega,z,.whileTrue (by omega) step loop,?_,?_,?_⟩
    · exact fun i hi => (keep i hi).trans (stable i hi)
    · intro i hi
      rw [frame i (by omega),mem,if_neg (by omega)]
    · rw [eq]
      exact prepend_head output frame (by rw [mem,if_pos rfl])

end XYSort.RAM.IDSort
end

-- Solutions.IDSort
section
namespace XYSort.RAM.IDSort
open MS
variable {α : Type} {n : ℕ}
  {key : α → ℝ} {code : α → ℕ} {limit cost : ℕ} {valid : Data → Prop} {cmp : Cmd}
  {s z : Data} {a d k : ℕ} {xs ys : List α}
private theorem split_arr (h : ArrayAt code s a (xs ++ ys)) :
    ArrayAt code s a xs ∧ ArrayAt code s (a+xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at hh
  · intro i hi
    have hh := h (xs.length+i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using hh

private theorem join_arr (hx : ArrayAt code s a xs) (hy : ArrayAt code s (a+xs.length) ys) :
    ArrayAt code s a (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    rw [show a+i = a+xs.length+(i-xs.length) by omega]
    exact hy _ (by omega)

private theorem frame_arr (h : ArrayAt code s a xs) (fr : Frame s z d k)
    (sep : Apart a xs.length d k) : ArrayAt code z a xs := by
  unfold Apart at sep
  intro i hi
  rw [fr _ (by omega)]
  exact h i hi

def passKey (cmp : Cmd) := passCmd setupCmd (mergeKeyCmd cmp)

def sortKey (cmp : Cmd) : Cmd := .whileLE 25 24 (doubleSweep (passKey cmp))

theorem sortKey_safe (h : ClockSafe cmp) : ClockSafe (sortKey cmp) := by
  unfold ClockSafe at *
  simp [sortKey,doubleSweep,sweep,passKey,passCmd,mergeKeyCmd,mergeKeyBody,Cmd.clockSafe,h]
  decide +kernel

theorem sortKey_det (h : ClockDeterministic cmp) : ClockDeterministic (sortKey cmp) := by
  unfold ClockDeterministic at *
  simp [sortKey,doubleSweep,sweep,passKey,passCmd,mergeKeyCmd,mergeKeyBody,Cmd.clockDeterministic,h]
  decide +kernel

variable (P : Program) (X Y : Fin n → ℝ)
theorem pass_run (cfg : CmpSpec P X Y cmp key code limit cost valid) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs : List α) (a d w : ℕ) (below : limit ≤ d)
    (good : valid s)
    (hn : n^2 ≤ radix P n) (ha : a+xs.length < radix P n) (hd : d+xs.length < radix P n)
    (sep : Apart a xs.length d xs.length) (hw : 0<w) (hwr : w<radix P n)
    (hb : Base n s) (hr : PassRegs s a d xs.length w) (hx : ArrayAt code s a xs)
    (hrun : Segments key w xs) :
    ∃ t ≤ (cost+48)*xs.length+2, ∃ z ys, Exec P X Y tape (passKey cmp) s t z ∧
      Keep s z 21 ∧ Frame s z d xs.length ∧ ArrayAt code z d ys ∧ ys.Perm xs ∧
      Segments key (2*w) ys := by
  induction xs using (measure (fun v : List α => v.length)).wf.induction
      generalizing tape s a d with
  | h xs ih =>
    have one := hb.2.1
    have rem := hr.2.2.1
    by_cases empty : xs = []
    · subst xs
      simp only [List.length_nil] at rem
      exact ⟨2,by simp,s,[],.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,
        by simp [ArrayAt],List.Perm.refl _,fun i => by simp [IsSorted]⟩
    have pos := List.length_pos_iff.mpr empty
    let L := xs.take w
    let R := (xs.drop w).take w
    let T := (xs.drop w).drop w
    let K := L.length + R.length
    have llen : L.length = min w xs.length := List.length_take
    have rlen : R.length = min w (xs.length-L.length) := by
      simp only [R,List.length_take,List.length_drop,llen]
      omega
    have lengths : K + T.length = xs.length := by
      simp only [K,T,List.length_drop,llen,rlen]
      omega
    have nonempty : 0 < K := by unfold K; omega
    have shorter : T.length < xs.length := by omega
    obtain ⟨i,ic,u,init,um,us,ur,up⟩ :=
      setup_correct P X Y (dropTape tape 1) s a d xs.length w pos ha hd hw hwr hb hr
    rw [← llen,← rlen] at ur up
    have ug := cfg.frame (z:=u) good (fun j _ => congrFun um j)
    have ub : Base n u := ⟨(us 0 (by decide)).trans hb.1,(us 1 (by decide)).trans hb.2.1,(us 9 (by decide)).trans hb.2.2⟩
    have ux : ArrayAt code u a xs := by intro j hj; rw [um]; exact hx j hj
    have hL : ArrayAt code u a (L ++ xs.drop w) := by simpa only [L,List.take_append_drop] using ux
    obtain ⟨left,rest⟩ := split_arr hL
    have hR : ArrayAt code u (a+L.length) (R ++ T) := by
      simpa only [R,T,List.take_append_drop] using rest
    obtain ⟨right,tail⟩ := split_arr hR
    unfold Apart at sep
    have split : L.length + R.length = K := rfl
    obtain ⟨j,jc,v,run,vs,vf,vx⟩ :=
      merge_run P X Y (dropTape (dropTape tape 1) i) cfg u L R a (a+L.length) d below ug hn
        (by omega) (by omega) (by omega) (by unfold Apart; omega)
        (by unfold Apart; omega) ub ur left right
    have vg := cfg.frame (z:=v) ug (fun j hj => vf j (by omega))
    have vb : Base n v := ⟨(vs 0 (by decide)).trans ub.1,(vs 1 (by decide)).trans ub.2.1,(vs 9 (by decide)).trans ub.2.2⟩
    have vp : PassRegs v (a+K) (d+K) T.length w := by
      unfold PassRegs at up ⊢
      rw [vs 18 (by omega),vs 19 (by omega),vs 20 (by omega),vs 21 (by omega)]
      omega
    have vt : ArrayAt code v (a+K) T := by
      rw [Nat.add_assoc] at tail
      exact frame_arr tail vf (by unfold Apart; omega)
    obtain ⟨k,kc,z,ys,loop,zs,zf,zx,zp,zr⟩ :=
      ih T shorter (dropTape tape (1+(i+j)+1)) v (a+K) (d+K) (by omega) vg
        (by omega) (by omega) (by unfold Apart; omega) vb vp vt hrun.tail
    have sum : (cost+48)*xs.length =
        (cost+14)*(L.length+R.length)+34*K+(cost+48)*T.length := by
      rw [←lengths,←split]; ring
    refine ⟨1+(i+j)+1+k,by omega,z,L.merge R (lessEq key) ++ ys,
      .whileTrue (by omega) (.seq init run) loop,?_,?_,?_,hrun.cons_merge hw zp zr⟩
    · intro x hx'
      exact (zs x hx').trans ((vs x (by omega)).trans (us x (by omega)))
    · intro x hx'
      rw [zf x (by omega),vf x (by omega),um]
    · apply join_arr
      · exact frame_arr vx zf (by unfold Apart; rw [List.length_merge]; omega)
      · rw [List.length_merge]
        exact zx

private theorem roundPrep_spec (tape : ℕ → Fin (radix P n)) (s : Data)
    (i j : ℕ) (_hi : 21 < i) (hj : 21 < j) (h : Base n s)
    (a d l w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = l) (hw : s.reg 25 = w)
    (sa : a+l < radix P n) (sd : d+l < radix P n) (sw : 2*w < radix P n) :
    ∃ z, Exec P X Y tape (straight (roundPrep i j)) s 4 z ∧ z.mem = s.mem ∧
        Stable s z 21 ∧ PassRegs z a d l w := by
  have ha' : a < radix P n := by omega
  have hd' : d < radix P n := by omega
  have hl' : l < radix P n := by omega
  have hw' : w < radix P n := by omega
  refine ⟨_,straight_exec P X Y (roundPrep i j) tape s,rfl,?_,?_⟩
  · intro k hk
    simp [roundPrep,calculate,Prim.eval,Data.write,show k ≠ 18 by omega,
      show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega]
  · simp [PassRegs,roundPrep,calculate,Prim.eval,Data.write,Op.eval,show j ≠ 18 by omega,
      h.2.2,ha,hd,hl,hw,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hd',
      Nat.mod_eq_of_lt hl',Nat.mod_eq_of_lt hw']

private theorem exec_sweep (cfg : CmpSpec P X Y cmp key code limit cost valid) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List α) (i j : ℕ) (hi : 21 < i) (hj : 21 < j)
    (a d w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = xs.length) (hw : s.reg 25 = w)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 2*w < radix P n) (apart : Apart a xs.length d xs.length)
    (below : limit ≤ d) (good : valid s)
    (pw : 0 < w) (h : Base n s) (arr : ArrayAt code s a xs) (runs : Segments key w xs) :
    ∃ t ≤ (cost+48)*xs.length+7, ∃ z ys, Exec P X Y tape (sweep (passKey cmp) i j) s t z ∧
      (∀ r, (r < 2 ∨ r = 9 ∨ 21 < r ∧ r≤25 ∨ r=32 ∨ r=33 ∨ 38≤r) → r ≠ 25 → z.reg r = s.reg r) ∧
      z.reg 25 = 2*w ∧ Frame s z d xs.length ∧ ArrayAt code z d ys ∧ ys.Perm xs ∧ Segments key (2*w) ys := by
  obtain ⟨u,pre,mem,stable,regs⟩ := roundPrep_spec P X Y tape s i j hi hj h a d _ w ha hd hl hw sa sd sw
  have keep : Base n u := ⟨(stable _ (by decide)).trans h.1,
    (stable _ (by decide)).trans h.2.1,(stable _ (by decide)).trans h.2.2⟩
  have input : ArrayAt code u a xs := fun r hr => by rw [mem]; exact arr r hr
  have ug := cfg.frame (z:=u) good (fun i _ => congrFun mem i)
  obtain ⟨t,ht,z,ys,exec,st,fr,output,perm,next⟩ :=
    pass_run P X Y cfg (dropTape tape 4) u xs a d w below ug space sa sd apart pw (by omega) keep regs input runs
  have endw : z.reg 25 = w := (st _ (by decide)).trans ((stable _ (by decide)).trans hw)
  refine ⟨4+(t+1),by omega,_,ys,.seq pre (.seq exec (.prim _)),?_,?_,?_,output,perm,next⟩
  · intro r hr ne
    simp [Prim.eval,Data.write,ne,st r hr,stable r (by omega)]
  · simp [Prim.eval,Data.write,Op.eval,endw,← two_mul,Nat.mod_eq_of_lt sw]
  · intro r hr
    exact (fr r hr).trans (congrFun mem r)

def SortStable (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 21<j ∧ j≤24 ∨ j=32 ∨ j=33 ∨ 38≤j → z.reg j=s.reg j

theorem double_run (cfg : CmpSpec P X Y cmp key code limit cost valid) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List α) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*w < radix P n) (apart : Apart a xs.length d xs.length)
    (low : limit ≤ a) (below : limit ≤ d) (good : valid s)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : ArrayAt code s a xs) (runs : Segments key w xs) :
    ∃ t ≤ 2*((cost+48)*xs.length)+14, ∃ z ys, Exec P X Y tape (doubleSweep (passKey cmp)) s t z ∧
      SortStable s z ∧ RoundRegs z a d xs.length (4*w) ∧ Outside s z a d xs.length ∧
      ArrayAt code z a ys ∧ ys.Perm xs ∧ Segments key (4*w) ys := by
  obtain ⟨ha,hd,hl,hw⟩ := reg
  obtain ⟨t,ht,u,ys,e,st,uw,frame,out,perm,next⟩ :=
    exec_sweep P X Y cfg tape s xs 22 23 (by decide) (by decide) a d w ha hd hl hw
      space sa sd (by omega) apart below good pw h arr runs
  have ug := cfg.frame (z:=u) good (fun i hi => frame i (by omega))
  have base : Base n u := ⟨(st _ (by decide) (by decide)).trans h.1,
    (st _ (by decide) (by decide)).trans h.2.1,(st _ (by decide) (by decide)).trans h.2.2⟩
  have len := perm.length_eq
  obtain ⟨k,hk,z,vs,e',st',zw,frame',out',perm',next'⟩ :=
    exec_sweep P X Y cfg (dropTape tape t) u ys 23 22 (by decide) (by decide) d a (2*w)
      ((st _ (by decide) (by decide)).trans hd) ((st _ (by decide) (by decide)).trans ha)
      ((st _ (by decide) (by decide)).trans (hl.trans len.symm)) uw space
      (by omega) (by omega) (by omega) (by unfold Apart at *; omega) low ug (by omega) base out next
  rw [len] at frame' hk
  rw [show 2*(2*w) = 4*w by omega] at zw next'
  have same : ∀ r, (r < 2 ∨ r = 9 ∨ 21 < r ∧ r≤25 ∨ r=32 ∨ r=33 ∨ 38≤r) → r ≠ 25 → z.reg r = s.reg r :=
    fun r hr ne => (st' r hr ne).trans (st r hr ne)
  exact ⟨t+k,by omega,z,vs,.seq e e',fun r hr => same r (by omega) (by omega),
    ⟨(same _ (by decide) (by decide)).trans ha,(same _ (by decide) (by decide)).trans hd,
      (same _ (by decide) (by decide)).trans hl,zw⟩,
    fun i ia id => (frame' i ia).trans (frame i id),out',perm'.trans perm,next'⟩

private theorem sort_aux (cfg : CmpSpec P X Y cmp key code limit cost valid) (k : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List α) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (low : limit ≤ a) (below : limit ≤ d) (good : valid s)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : ArrayAt code s a xs) (runs : Segments key w xs) (remaining : xs.length < 2^k*w) :
    ∃ t ≤ (2*((cost+48)*xs.length)+16)*k+2, ∃ z ys, Exec P X Y tape (sortKey cmp) s t z ∧
      SortStable s z ∧ Outside s z a d xs.length ∧ ArrayAt code z a ys ∧ ys.Perm xs ∧ IsSorted key ys := by
  induction k generalizing w s xs tape with
  | zero =>
    rw [pow_zero,one_mul] at remaining
    have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; omega
    exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
      arr,.refl _,runs.sorted remaining.le⟩
  | succ k ih =>
    by_cases more : w ≤ xs.length
    · have go : s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      obtain ⟨t,ht,u,ys,e,st,r,fr,out,perm,next⟩ := double_run P X Y cfg (dropTape tape 1)
        s xs a d w space sa sd (by omega) apart low below good pw h reg arr runs
      have len := perm.length_eq
      have ug := cfg.frame (z:=u) good (fun i hi => fr i (by omega) (by omega))
      have base : Base n u := ⟨(st _ (by decide)).trans h.1,
        (st _ (by decide)).trans h.2.1,(st _ (by decide)).trans h.2.2⟩
      have rem : ys.length < 2^k*(4*w) := by
        rw [len]
        rw [pow_succ,Nat.mul_assoc] at remaining
        exact remaining.trans_le (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨v,hv,z,zs,exec,stable,frame,f,prm,done⟩ :=
        ih (dropTape tape (1+t+1)) u ys (4*w) (by rwa [len]) (by rwa [len]) 
          ug (by rwa [len]) (by rwa [len]) (by omega) base (by rwa [len]) out next rem
      rw [len] at frame hv
      refine ⟨1+t+1+v,?_,z,zs,.whileTrue go e exec,fun i hi => (stable i hi).trans (st i hi),
        fun i ia id => (frame i ia id).trans (fr i ia id),f,prm.trans perm,done⟩
      rw [Nat.mul_succ]
      omega
    · have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
        arr,.refl _,runs.sorted (by omega)⟩

theorem sort_run (cfg : CmpSpec P X Y cmp key code limit cost valid) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List α) (a d : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (low : limit ≤ a) (below : limit ≤ d) (good : valid s)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (h : Base n s) (reg : RoundRegs s a d xs.length 1)
    (arr : ArrayAt code s a xs) :
    ∃ t ≤ (2*((cost+48)*xs.length)+16)*(Nat.log 2 xs.length+1)+2, ∃ z ys, Exec P X Y tape (sortKey cmp) s t z ∧
      SortStable s z ∧ Outside s z a d xs.length ∧ ArrayAt code z a ys ∧ ys.Perm xs ∧ IsSorted key ys := by
  exact sort_aux P X Y cfg _ tape s xs a d 1 space sa sd low below good sw apart (by decide) h reg arr
    (Segments.one _ _) (by rw [mul_one]; exact Nat.lt_pow_succ_log_self (by decide) _)

end XYSort.RAM.IDSort
end

-- Solutions.GapCompact
section
namespace XYSort.RAM.Gap
open MS IDSort
variable {n m b C i : ℕ} {ε : ℝ} {X Y : Fin n → ℝ} {E : Fin m → Cell n}
    {y : Fin m → Query b} {s z : Data} {P : Program}
def srcCode (v : Src y) := v.val.val

structure Space (P : Program) (n m : ℕ) : Prop where
  size : m ≤ n^2
  start : 1+5*n^2 ≤ n^3
  limit : n^3+2*n^2 < radix P n
  span : 4*n^2 < radix P n

def prepOps : List Prim :=
  [.bin 23 .mul 0 0,.bin 22 .mul 23 0,.bin 27 .add 23 23,.bin 27 .add 1 27,
   .bin 23 .add 22 23,.const 24 0,.const 25 1,.const 26 1]

def fetchOps : List Prim :=
  [.bin 30 .sub 26 1,.bin 29 .add 27 30,.load 29 29]

def writeOps : List Prim :=
  [.bin 31 .add 22 24,.store 31 30,.bin 24 .add 24 1]

def packBody : Cmd :=
  .seq (straight fetchOps) (.ifLE 32 29 .skip (straight writeOps))

def compact : Cmd := .seq (straight prepOps) (rangeLoop 26 32 1 packBody)

theorem compact_safe : ClockSafe compact := by rfl

theorem compact_det : ClockDeterministic compact := by rfl

def Persist (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=32 ∨ j=33 ∨ 38≤j → z.reg j=s.reg j

structure Packed (n : ℕ) (s z : Data) (y : Fin m → Query b) (i : ℕ) : Prop where
  same : Persist s z
  frame : Frame s z (n^3) (n^2)
  r22 : z.reg 22=n^3
  r23 : z.reg 23=n^3+n^2
  r25 : z.reg 25=1
  r27 : z.reg 27=1+2*n^2
  arr : ∃ xs : List (Src y), xs.length≤ i ∧ xs.Nodup ∧ (∀ v, v∈xs ↔ srcCode v< i) ∧
    z.reg 24=xs.length ∧ ArrayAt srcCode z (n^3) xs

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem prep_run (s : Data) (y : Fin m → Query b)
    (base : Base n s) (space : Space P n m) :
    ∃ v, Exec P X Y tape (straight prepOps) s 8 v ∧ v.reg 26=1 ∧ Packed n s v y 0 := by
  obtain ⟨lim,lo,fit,rad⟩ := space
  have n2 : n^2 < radix P n := by omega
  have n3 : n^3 < radix P n := by omega
  have sum : n^3+n^2 < radix P n := by omega
  have double : n^2+n^2 < radix P n := by omega
  have fs : 1+(n^2+n^2) < radix P n := by omega
  have one : 1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y prepOps tape s,Nat.mod_eq_of_lt one,?_,fun _ _ => rfl,
    ?_,?_,Nat.mod_eq_of_lt one,?_,[],by simp,by simp,fun i => by simp,by simp [prepOps,calculate,Prim.eval,Data.write],
    fun i hi => False.elim (by simp at hi)⟩
  · intro j hj
    simp only [prepOps,calculate,Prim.eval,Data.write,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,
      show j≠27 by omega,if_false]
  all_goals
    simp (config := {decide := true}) only [prepOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←sq,show n^2*n=n^3 by ring,Nat.mod_eq_of_lt n2,
      Nat.mod_eq_of_lt n3,Nat.mod_eq_of_lt sum,Nat.mod_eq_of_lt double,Nat.mod_eq_of_lt fs] <;> omega

private theorem fetch_run (s : Data) (space : Space P n m) (v : ℕ) (hi : i<m)
    (src : s.mem (1+2*n^2+i)=v) (bound : v<radix P n)
    (one : s.reg 1=1) (r26 : s.reg 26=1+i) (r27 : s.reg 27=1+2*n^2) :
    ∃ z, Exec P X Y tape (straight fetchOps) s 3 z ∧
      z.mem=s.mem ∧ (∀ j, j≠29 → j≠30 → z.reg j=s.reg j) ∧ z.reg 29=v ∧ z.reg 30=i := by
  obtain ⟨lim,lo,fit,rad⟩ := space
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have fa : 1+2*n^2+i<radix P n := by omega
  refine ⟨_,straight_exec P X Y fetchOps tape s,rfl,?_,?_⟩
  · intro j h g; simp only [fetchOps,calculate,Prim.eval,Data.write,h,g,if_false]
  · simp (config := {decide := true}) only [fetchOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,r26,r27,one,sub,Nat.mod_eq_of_lt fa,src,Nat.mod_eq_of_lt bound,and_self]

private theorem write_run (s : Data) (space : Space P n m) (j : ℕ) (hj : j≤ i) (hi : i<m)
    (one : s.reg 1=1) (r22 : s.reg 22=n^3) (r24 : s.reg 24=j) (r30 : s.reg 30=i) :
    ∃ z, Exec P X Y tape (straight writeOps) s 3 z ∧
      (∀ k, k≠24 → k≠31 → z.reg k=s.reg k) ∧ z.reg 24=j+1 ∧
      ∀ a, z.mem a=if a=n^3+j then i else s.mem a := by
  obtain ⟨lim,lo,fit,rad⟩ := space
  have fa : n^3+j<radix P n := by omega
  have fj : j+1<radix P n := by omega
  refine ⟨_,straight_exec P X Y writeOps tape s,?_,?_⟩
  · intro k h g; simp only [writeOps,calculate,Prim.eval,Data.write,Data.store,h,g,if_false]
  · simp (config := {decide := true}) only [writeOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,r22,r24,r30,one,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fj,true_and]

    exact fun _ => trivial

private theorem srcCode_inj : Function.Injective (@srcCode m b y) :=
  fun _ _ h => Subtype.ext (Fin.ext h)

set_option maxHeartbeats 950000 in
private theorem body_run (space : Space P n m) (input : Input s E y)
    (fits : ∀ j, s.mem j<radix P n) (hi : i<m)
    (r26 : z.reg 26=1+i) (r32 : z.reg 32=1+m-1) (one : z.reg 1=1)
    (h : Packed n s z y i) :
    ∃ t v, Exec P X Y tape packBody z t v ∧ 0≤t ∧ t≤8 ∧
      v.reg 26=1+i ∧ v.reg 32=1+m-1 ∧ v.reg 1=1 ∧
      Packed n s (v.write (radix P n) 26 (1+i+1)) y (i+1) := by
  have sz := space.size
  have low := space.start
  let a : Fin m := ⟨i,hi⟩
  have read : s.mem (1+2*n^2+i)=destination a (y a) := input.dest a
  have found : z.mem (1+2*n^2+i)=destination a (y a) :=
    (h.frame _ (Or.inl (by omega))).trans read
  obtain ⟨u,eu,mu,su,u29,u30⟩ := fetch_run P X Y tape z space _ hi found
    (read.symm.trans_lt (fits _)) one r26 h.r27
  obtain ⟨xs,len,nd,mem,x24,arr⟩ := h.arr
  have u26 := (su 26 (by decide) (by decide)).trans r26
  have u32 := (su 32 (by decide) (by decide)).trans r32
  have u1 := (su 1 (by decide) (by decide)).trans one
  have u22 := (su 22 (by decide) (by decide)).trans h.r22
  have u24 := (su 24 (by decide) (by decide)).trans x24
  have stay (v : Data) (pv : ∀ j, j≠24 → j≠31 → v.reg j=u.reg j) (j : ℕ)
      (hj : j≠24 ∧ j≠31 ∧ j≠26 ∧ j≠29 ∧ j≠30) :
      (v.write (radix P n) 26 (1+i+1)).reg j=z.reg j := by
    simp only [Data.write,if_neg hj.2.2.1]
    exact (pv _ hj.1 hj.2.1).trans (su _ hj.2.2.2.1 hj.2.2.2.2)
  by_cases valid : destination a (y a)<m
  · let x : Src y := ⟨a,valid⟩
    have id : srcCode x=i := rfl
    have new : x∉xs := by rw [mem,id]; omega
    obtain ⟨v,ev,sv,v24,mv⟩ :=
      write_run P X Y (dropTape (dropTape tape 3) 1) u space xs.length len hi u1 u22 u24 u30
    have kv := stay v sv
    refine ⟨8,v,.seq eu (.ifFalse (by omega) ev),by decide,by decide,
      (sv _ (by decide) (by decide)).trans u26,(sv _ (by decide) (by decide)).trans u32,
      (sv _ (by decide) (by decide)).trans u1,fun j hj => (kv j (by omega)).trans (h.same j hj),
      ?_,(kv 22 (by decide)).trans h.r22,(kv 23 (by decide)).trans h.r23,
      (kv 25 (by decide)).trans h.r25,(kv 27 (by decide)).trans h.r27,
      xs++[x],by simp [len],?_,?_,?_,?_⟩
    · intro j hj
      change v.mem j=_
      rw [mv,if_neg (by omega),mu,h.frame _ hj]
    · exact List.nodup_append.mpr ⟨nd,by simp,by
        intro j hj r hr eq
        exact new ((eq.trans (List.mem_singleton.mp hr)) ▸ hj)⟩
    · intro j
      rw [List.mem_append,mem,List.mem_singleton,←srcCode_inj.eq_iff,id]
      omega
    · change v.reg 24=_; simpa only [List.length_append,List.length_singleton] using v24
    · intro j hj
      change v.mem _=_
      rw [mv,mu]
      by_cases lt : j<xs.length
      · rw [if_neg (by omega),arr _ lt,List.getElem_append_left lt]
      · have eq : j=xs.length := by simp only [List.length_append,List.length_singleton] at hj; omega
        subst j
        simp [id]
  · have kv := stay u (fun _ _ _ => rfl)
    refine ⟨4,u,.seq eu (.ifTrue (by omega) .skip),by decide,by decide,u26,u32,u1,
      fun j hj => (kv j (by omega)).trans (h.same j hj),?_,
      (kv 22 (by decide)).trans h.r22,(kv 23 (by decide)).trans h.r23,
      (kv 25 (by decide)).trans h.r25,(kv 27 (by decide)).trans h.r27,
      xs,by omega,nd,?_,u24,fun j hj => (congrFun mu _).trans (arr _ hj)⟩
    · exact fun j hj => (congrFun mu _).trans (h.frame _ hj)
    · intro j
      have ne : srcCode j ≠ i := by
        intro eq
        have e : j.val=a := Fin.ext eq
        exact valid (e ▸ j.property)
      rw [mem]; omega

theorem compact_correct (s : Data) (base : Base n s) (space : Space P n m) (input : Input s E y)
    (fits : ∀ j, s.mem j<radix P n) (r32 : s.reg 32=m) :
    ∃ t ≤ 11*m+10, ∃ z, Exec P X Y tape compact s t z ∧ Persist s z ∧
      Frame s z (n^3) (n^2) ∧ ∃ xs : List (Src y), xs.length ≤ m ∧ xs.Nodup ∧
      (∀ v, v∈xs) ∧ RoundRegs z (n^3) (n^3+n^2) xs.length 1 ∧ ArrayAt srcCode z (n^3) xs := by
  obtain ⟨v,ev,first,hv⟩ := prep_run P X Y tape s y base space
  have sz := space.size
  have lim := space.start
  have fit := space.limit
  have last := (hv.same 32 (by decide)).trans r32
  obtain ⟨t,z,ez,_,ct,_,_,_,hz⟩ := exec_range_bounds (cur:=26) (last:=32) (one:=1)
    (base:=1) (m:=m) P X Y (dropTape tape 8) v packBody (fun i z => Packed n s z y i)
      (fun _ => 0) (fun _ => 8) (by decide) (by decide) (by omega) (by omega) first
      (by omega) ((hv.same 1 (by decide)).trans base.2.1) hv
      (fun i hi z w => body_run P X Y w space input fits hi)
  obtain ⟨xs,len,nd,mem,z24,arr⟩ := hz.arr
  rw [rangeCost_const] at ct
  exact ⟨8+t,by omega,z,.seq ev ez,hz.same,hz.frame,xs,len,nd,
    fun v => (mem v).mpr v.val.isLt,⟨hz.r22,hz.r23,z24,hz.r25⟩,arr⟩

end XYSort.RAM.Gap
end

-- Solutions.Carry
section
namespace XYSort.Carry
open Finset
def carry (s a b : ℕ) := if 2^s - 1 - suffix s b < suffix s a then 1 else 0

theorem suffix_lt (s a : ℕ) : suffix s a < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The sum of complementary suffixes is all ones, even when s is zero. -/
theorem complementary {s D b : ℕ} (hs : s ≤ D) (hb : b < 2^D) :
    suffix s (complement D b) = 2^s - 1 - suffix s b := by
  let x := suffix s (complement D b) + suffix s b + 1
  have hi : x < 2^s + 2^s := by
    unfold x
    have h1 := suffix_lt s (complement D b)
    have h2 := suffix_lt s b
    omega
  have re : (complement D b + b + 1) = 2^D := by unfold complement; omega
  have eq : x % 2^s = 0 := by
    unfold x suffix
    rw [← Nat.mod_add_mod, Nat.mod_add_mod (complement D b),
        Nat.add_mod_mod, Nat.mod_add_mod, re]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hs)
  have h : 2^s ≤ x := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at eq
    unfold x at eq
    omega
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show x - 2^s < 2^s by omega)] at eq
  unfold x at h eq
  omega

theorem div_sum (s a b : ℕ) :
    (a + b) / 2^s = a / 2^s + b / 2^s + carry s a b := by
  rw [Nat.add_div (Nat.two_pow_pos s)]
  have hb := suffix_lt s b
  have h : 2^s ≤ suffix s a + suffix s b ↔ 2^s - 1 - suffix s b < suffix s a := by omega
  unfold suffix at h
  rw [if_congr h rfl rfl]
  rfl

variable {I : Type} [Fintype I]
/-- Only the low s%ℓ bits of the next block are needed for an unaligned suffix. -/
def partialLow (ℓ s a : ℕ) := suffix (s%ℓ) (block ℓ (s/ℓ) a)

theorem partial_low_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    partialLow ℓ s a = segment (s/ℓ*ℓ) (s%ℓ) a :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.mod_lt s hl).le)

variable {n : ℕ}
/-- Portion of the block from position s to its high end. Padding the
summands with zero bits also handles the shorter top block. -/
def partialHigh (ℓ s a : ℕ) := block ℓ (s/ℓ) a / 2^(s%ℓ)

theorem partial_high_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    partialHigh ℓ s a = segment s (ℓ - s%ℓ) a := by
  have hk : 2^ℓ = 2^(s%ℓ) * 2^(ℓ - s%ℓ) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.mod_lt s hl).le]
  unfold partialHigh block segment
  rw [hk,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← Nat.pow_add,
      Nat.mul_comm (s/ℓ),Nat.div_add_mod]

def oneBit (ℓ s a : ℕ) := partialHigh ℓ s a % 2

theorem oneBit_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    oneBit ℓ s a = a / 2^s % 2 := by
  rw [oneBit,partial_high_eq hl,segment]
  have e : 1 ≤ ℓ - s%ℓ := Nat.sub_pos_of_lt (Nat.mod_lt s hl)
  exact Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 2 e)

theorem append_mod (q a s w : ℕ) :
    ((a / 2^(s+w) % q) * 2^w + segment s w a) % q = a / 2^s % q := by
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.mod_add_mod,Nat.mod_mul_mod,
      Nat.mod_add_mod,Nat.mul_comm _ (2^w),segment,Nat.div_add_mod]

end XYSort.Carry
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.SuffixOrder
section
namespace XYSort.RAM.WT
open Carry
variable {s : Data} {r m w t : ℕ} {x : ℕ → ℕ}
private theorem get_id {xs : List ℕ} {a i : ℕ} (perm : xs.Perm (List.range m))
    (idx : Index s a xs) (hi : i < m) :
    ∃ p : Fin xs.length, xs.get p = i ∧ s.mem (a+i) = p.val := by
  obtain ⟨p,eq⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_range.mpr hi))
  exact ⟨p,eq,by rw [←eq]; exact idx p.val p.isLt⟩

theorem rank_lt (h : Ranks s r m w t x) {k i j : ℕ} (hk : k ≤ t) (hij : i < j) (hj : j < m) :
    s.mem (r+k*m+j) < s.mem (r+k*m+i) ↔ suffix (k*w) (x j) < suffix (k*w) (x i) := by
  obtain ⟨xs,perm,sorted,idx⟩ := h k hk
  obtain ⟨p,ep,hp⟩ := get_id perm idx (hij.trans hj)
  obtain ⟨q,eq,hq⟩ := get_id perm idx hj
  rw [hp,hq]
  constructor
  · intro lt
    have H := List.pairwise_iff_get.mp sorted q p lt
    rw [ep,eq] at H
    exact H.resolve_right fun e => hij.asymm e.2
  · intro lt
    rcases lt_trichotomy q p with l|e|l
    · exact l
    · exact (hij.ne (ep.symm.trans ((congrArg xs.get e.symm).trans eq))).elim
    · have H := List.pairwise_iff_get.mp sorted p q l
      rw [ep,eq] at H
      exact (lt.not_ge (H.elim le_of_lt fun e => e.1.le)).elim

theorem rank_bound (h : Ranks s r m w t x) {k i : ℕ} (hk : k ≤ t) (hi : i < m) :
    s.mem (r+k*m+i) < m := by
  obtain ⟨xs,perm,_,idx⟩ := h k hk
  obtain ⟨p,_,hp⟩ := get_id perm idx hi
  rw [hp]
  exact p.isLt.trans_eq (perm.length_eq.trans List.length_range)

end XYSort.RAM.WT
end

-- Solutions.BuildTables
section
namespace XYSort.RAM.WT
open MS
/-- A register is preserved if no instruction has it as its destination. -/
def avoidsReg (j : ℕ) : Cmd → Bool
  | .skip => true
  | .prim p =>
    match p with
    | .store _ _ => true
    | .const d _ | .bin d _ _ _ | .load d _ | .query d _ _ | .random d => j != d
  | .seq c d | .ifLE _ _ c d => avoidsReg j c && avoidsReg j d
  | .whileLE _ _ c => avoidsReg j c

theorem reg_unchanged {n u j : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {s z : Data} {cmd : Cmd}
    (e : Exec P X Y tape cmd s u z) (h : avoidsReg j cmd = true) :
    z.reg j = s.reg j := by
  induction e with
  | skip | whileFalse => rfl
  | prim p =>
    cases p <;> simp [avoidsReg] at h <;> simp [Prim.eval,Data.store,Data.write,h]
  | seq _ _ ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (ib hb).trans (ia ha)
  | ifTrue _ _ ih => exact ih ((Bool.and_eq_true _ _).mp h).1
  | ifFalse _ _ ih => exact ih ((Bool.and_eq_true _ _).mp h).2
  | whileTrue _ _ _ ia ib => exact (ib h).trans (ia h)

end XYSort.RAM.WT
end

-- Solutions.BoundaryRead
section
namespace XYSort.RAM.WT
set_option maxHeartbeats 650000 in
theorem boundary_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (r w t i j low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hi : i < n) (hj : j < n) (hl : low < t*w)
    (hr : r+(t+1)*(3*n) < radix P n) (base : MS.Base n s)
    (rm : s.reg 24 = 3*n) (rw' : s.reg 25 = w) (ri : s.reg 27 = i)
    (rl : s.reg 28 = low) (rj : s.reg 29 = n+j) (rr : s.reg 30 = r)
    (h : Ranks s r (3*n) w t x)
    (comp : x (2*n+j) = Carry.complement (t*w) (x (n+j)))
    (fit : x (n+j) < 2^(t*w)) :
    ∃ u ≤ 20, ∃ z, Exec P X Y tape boundaryCmd s u z ∧ z.mem = s.mem ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j ∧ j ≠ 31 → z.reg j = s.reg j) ∧
      z.reg 31 = Carry.carry (low/w*w) (x i) (x (n+j)) := by
  have hk : low/w < t := (Nat.div_lt_iff_lt_mul hw).mpr hl
  have hrow := Nat.mul_le_mul_right (3*n) (show low/w+1 ≤ t+1 by omega)
  rw [Nat.succ_mul] at hrow
  have hb := Nat.le_mul_of_pos_right (low/w) (show 0 < 3*n by omega)
  have hk' : low/w < radix P n := by omega
  have hd : low/w*(3*n) < radix P n := by omega
  have ha : r+low/w*(3*n) < radix P n := by omega
  have h6 : n+j+n = 2*n+j := by omega
  have hc : 2*n+j < radix P n := by omega
  have hai : r+low/w*(3*n)+i < radix P n := by omega
  have haj : r+low/w*(3*n)+(2*n+j) < radix P n := by omega
  have hm : 3*n < radix P n := by omega
  have hbi := (rank_bound h hk.le (show i < 3*n by omega)).trans hm
  have hbj := (rank_bound h hk.le (show 2*n+j < 3*n by omega)).trans hm
  let u := calculate P X Y tape s boundaryRead
  have run : Exec P X Y tape (straight boundaryRead) s 8 u :=
    straight_exec P X Y boundaryRead tape s
  have keep (a : ℕ) (ha : a < 2 ∨ a = 9 ∨ 21 < a ∧ a ≠ 31) : u.reg a = s.reg a := by
    simp [u,boundaryRead,calculate,Prim.eval,Data.write,show a ≠ 2 by omega,
      show a ≠ 3 by omega,show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
      show a ≠ 7 by omega,show a ≠ 8 by omega,show a ≠ 10 by omega]
  have loads : u.reg 8 = s.mem (r+low/w*(3*n)+i) ∧
      u.reg 10 = s.mem (r+low/w*(3*n)+(2*n+j)) := by
    constructor <;> simp (config := {decide := true}) only
      [u,boundaryRead,calculate,Prim.eval,Data.write,Op.eval,if_false,if_true,
       base.1,rm,rw',ri,rl,rj,rr,h6,Nat.mod_eq_of_lt hk',Nat.mod_eq_of_lt hd,
       Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hai,Nat.mod_eq_of_lt haj,
       Nat.mod_eq_of_lt hbi,Nat.mod_eq_of_lt hbj]
  have test := rank_lt h hk.le (show i < 2*n+j by omega) (by omega)
  rw [← loads.1,← loads.2,comp,Carry.complementary (Nat.mul_le_mul_right w hk.le) fit] at test
  unfold Carry.carry
  rw [if_congr test.symm rfl rfl]
  by_cases lt : u.reg 10 < u.reg 8
  · refine ⟨11,by decide,u.write (radix P n) 31 1,.seq run (.ifFalse lt.not_ge (.prim _)),
      rfl,?_,?_⟩
    · intro a ha
      exact (show (u.write (radix P n) 31 1).reg a = u.reg a from if_neg (by omega)).trans (keep a ha)
    · change 1 % radix P n = _
      rw [Nat.mod_eq_of_lt (by omega),if_pos lt]
  · refine ⟨10,by decide,u.write (radix P n) 31 0,.seq run (.ifTrue (le_of_not_gt lt) (.prim _)),
      rfl,?_,?_⟩
    · intro a ha
      exact (show (u.write (radix P n) 31 0).reg a = u.reg a from if_neg (by omega)).trans (keep a ha)
    · change 0 % radix P n = _
      rw [Nat.zero_mod,if_neg lt]

end XYSort.RAM.WT
end

-- Solutions.OneResidue
section
namespace XYSort.RAM.WT
open Carry
set_option maxHeartbeats 1600000 in
theorem read_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b m w t q i low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hq : 0 < q) (hi : i < m) (hl : low < t*w)
    (ha : a+t*m < radix P n) (hb : b+(t+1)*m < radix P n)
    (hwq : q*2^w < radix P n) (base : MS.Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rm : s.reg 24 = m)
    (rw' : s.reg 25 = w) (rq : s.reg 26 = q) (ri : s.reg 27 = i)
    (rl : s.reg 28 = low) (hd : Digits s a m w t x) (hr : Residues s b m w t q x) :
    ∃ u ≤ 40, ∃ z, Exec P X Y tape readCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = x i / 2^low % q ∧ z.reg 3 = oneBit w low (x i) ∧
      z.reg 4 = partialLow w low (x i) := by
  refine ⟨21,by decide,_,straight_exec P X Y readList tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [readList,calculate,Prim.eval,Data.write,
      show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
      show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega,
      show j ≠ 8 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega,
      show j ≠ 12 by omega, show j ≠ 13 by omega, show j ≠ 14 by omega,
      show j ≠ 15 by omega, show j ≠ 16 by omega, show j ≠ 17 by omega,
      show j ≠ 18 by omega, show j ≠ 19 by omega, show j ≠ 20 by omega, if_false]
  have kk : low/w < t := (Nat.div_lt_iff_lt_mul hw).mpr hl
  have e : (low/w+1)*m ≤ t*m := Nat.mul_le_mul_right m kk
  have em := e
  rw [Nat.succ_mul] at em
  rw [Nat.succ_mul t] at hb
  have hm : 0 < m := by omega
  have l : low/w+1 ≤ (low/w+1)*m := Nat.le_mul_of_pos_right _ hm
  have c5 : low/w < radix P n := by omega
  have c7 : low/w*m < radix P n := by omega
  have c8 : a+low/w*m < radix P n := by omega
  have c10 : a+low/w*m+i < radix P n := by omega
  have c11 : low/w+1 < radix P n := by omega
  have c11m : (low/w+1)*m < radix P n := by omega
  have c11b : b+(low/w+1)*m < radix P n := by omega
  have c11i : b+(low/w+1)*m+i < radix P n := by omega
  have ww : 2^w < radix P n := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq) hwq
  have wsmall : w < 2^w := Nat.lt_two_pow_self
  have cq : q < radix P n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)) hwq
  have c20 : 2 < radix P n := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) hw) ww
  have rr := Nat.mod_lt low hw
  have c6 : low%w < radix P n := by omega
  have c15 : w-low%w < radix P n := by omega
  have hsub : w+radix P n - low%w = w-low%w+radix P n := by omega
  have c14 : 2^(low%w) < radix P n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) rr.le) ww
  have hp : 2^(w-low%w) ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have c16 := hp.trans_lt ww
  have hs : stored w q (x i) (low/w+1) < q := Nat.mod_lt _ hq
  have c12 := hs.trans cq
  have hdig : block w (low/w) (x i) < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have c13 := hdig.trans ww
  have hh : block w (low/w) (x i) / 2^(low%w) < 2^(w-low%w) := by
    change partialHigh w low (x i) < _
    rw [partial_high_eq hw]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have c17 := hh.trans c16
  have hcap := ((Nat.mul_le_mul_right (2^(w-low%w)) (Nat.succ_le_of_lt hs)).trans
    (Nat.mul_le_mul_left q hp)).trans_lt hwq
  rw [Nat.succ_mul] at hcap
  have c18 : stored w q (x i) (low/w+1)*2^(w-low%w) < radix P n :=
    (Nat.le_add_right _ _).trans_lt hcap
  have c19 : stored w q (x i) (low/w+1)*2^(w-low%w)+
      block w (low/w) (x i) / 2^(low%w) < radix P n := by omega
  have ans : (stored w q (x i) (low/w+1)*2^(w-low%w)+
      block w (low/w) (x i) / 2^(low%w))%q = x i/2^low%q := by
    change (_ + partialHigh w low (x i))%q = _
    have es : low/w * w + low%w = low := by rw [Nat.mul_comm,Nat.div_add_mod]
    unfold stored
    rw [partial_high_eq hw,Nat.succ_mul,show low/w*w+w=low+(w-low%w) by omega]
    exact append_mod q (x i) low (w-low%w)
  have c2 := (Nat.mod_lt (x i/2^low) hq).trans cq
  have c3 := (Nat.mod_lt (block w (low/w) (x i) / 2^(low%w)) (by decide : 0<2)).trans c20
  have c4 := (Nat.mod_lt (block w (low/w) (x i)) (Nat.two_pow_pos (low%w))).trans c14
  simp (config := {decide := true}) only [readList,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,ra,rb,rm,rw',rq,ri,rl,base.2.1,Nat.shiftLeft_eq,one_mul,hsub,
    Nat.add_mod_right,hd _ kk _ hi,hr _ (Nat.succ_le_of_lt kk) _ hi,
    Nat.mod_eq_of_lt c5,Nat.mod_eq_of_lt c6,Nat.mod_eq_of_lt c7,Nat.mod_eq_of_lt c8,
    Nat.mod_eq_of_lt c10,Nat.mod_eq_of_lt c11,Nat.mod_eq_of_lt c11m,Nat.mod_eq_of_lt c11b,
    Nat.mod_eq_of_lt c11i,Nat.mod_eq_of_lt c12,Nat.mod_eq_of_lt c13,Nat.mod_eq_of_lt c14,
    Nat.mod_eq_of_lt c15,Nat.mod_eq_of_lt c16,Nat.mod_eq_of_lt c17,Nat.mod_eq_of_lt c18,
    Nat.mod_eq_of_lt c19,Nat.mod_eq_of_lt c20,ans,Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c3,
    Nat.mod_eq_of_lt c4,oneBit,partialHigh,partialLow,suffix,and_self]

end XYSort.RAM.WT
end

-- Solutions.BlockCarry
section
namespace XYSort.RAM.WT
open Carry
theorem tail_carry {w : ℕ} (hw : 0 < w) (s a b : ℕ) :
    (partialLow w s a + partialLow w s b + carry (s/w*w) a b) / 2^(s%w) = carry s a b := by
  let l := s/w*w
  let d := s%w
  have e : l+d = s := by dsimp [l,d]; rw [Nat.mul_comm,Nat.div_add_mod]
  have eq (x : ℕ) : x / 2^l = partialLow w s x + 2^d * (x / 2^s) := by
    rw [partial_low_eq hw,XYSort.Carry.segment]
    have hh : x / 2^s = x / 2^l / 2^d := by
      rw [Nat.div_div_eq_div_mul,← Nat.pow_add,e]
    rw [hh]
    exact (Nat.mod_add_div (x / 2^l) (2^d)).symm
  have sum := div_sum l a b
  rw [eq a,eq b,eq (a+b),div_sum s] at sum
  have low : partialLow w s (a+b) < 2^d := suffix_lt _ _
  let u := partialLow w s a + partialLow w s b + carry l a b
  have form : u = partialLow w s (a+b) + 2^d * carry s a b := by
    dsimp only [u]
    rw [Nat.mul_add,Nat.mul_add] at sum
    omega
  change u / 2^d = _
  rw [form,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt low,Nat.zero_add]

theorem lookup_residue (q low a b : ℕ) :
    (a / 2^low % q + b / 2^low % q + carry low a b) % q =
       (a+b)/2^low % q := by
  rw [div_sum, Nat.add_mod (a / 2^low + b / 2^low), Nat.add_mod (a / 2^low), Nat.add_mod (_ % q + _ % q)]

theorem lookup_one_bit (w low a b : ℕ) (hw : 0 < w) :
    (oneBit w low a + oneBit w low b + carry low a b) % 2 =
      (a+b)/2^low % 2 := by
  rw [oneBit_eq hw,oneBit_eq hw,lookup_residue]

theorem carry_le (s a b : ℕ) : carry s a b ≤ 1 := by
  unfold carry; split <;> decide

theorem bits_le (s w a : ℕ) : oneBit w s a < 2 := Nat.mod_lt _ (by decide)

end XYSort.RAM.WT
end

-- Solutions.FinishCarry
section
namespace XYSort.RAM.WT
open Carry
theorem finish_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (w q low a b : ℕ) (hw : 0 < w) (hq : 0 < q)
    (hwB : 2*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (base : MS.Base n s) (rw' : s.reg 25=w) (rq : s.reg 26=q) (rl : s.reg 28=low)
    (rc : s.reg 31=carry (low/w*w) a b)
    (ra : s.reg 32=a/2^low%q) (rba : s.reg 33=oneBit w low a)
    (rla : s.reg 34=partialLow w low a) (rb : s.reg 2=b/2^low%q)
    (rbb : s.reg 3=oneBit w low b) (rlb : s.reg 4=partialLow w low b) :
    ∃ u ≤ 30, ∃ z, Exec P X Y tape finishCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = (a+b)/2^low%q ∧ z.reg 3 = (a+b)/2^low%2 := by
  refine ⟨12,by decide,_,straight_exec P X Y finishList tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [finishList,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,
      show j ≠ 7 by omega,if_false]
  have hw2 : w < 2^w := Nat.lt_two_pow_self
  have hrem := Nat.mod_lt low hw
  have hpow : 2^(low%w) ≤ 2^w := Nat.pow_le_pow_right (by decide) hrem.le
  have hla : partialLow w low a < 2^(low%w) := suffix_lt _ _
  have hlb : partialLow w low b < 2^(low%w) := suffix_lt _ _
  have hc := carry_le (low/w*w) a b
  have hl := carry_le low a b
  have ha := Nat.mod_lt (a/2^low) hq
  have hb := Nat.mod_lt (b/2^low) hq
  have hba := bits_le low w a
  have hbb := bits_le low w b
  have c5 : low%w < radix P n := by omega
  have c5' : 2^(low%w) < radix P n := by omega
  have c6 : partialLow w low a + partialLow w low b < radix P n := by omega
  have c6' : partialLow w low a + partialLow w low b + carry (low/w*w) a b < radix P n := by omega
  have c6'' : carry low a b < radix P n := by omega
  have c2 : a/2^low%q + b/2^low%q < radix P n := by omega
  have c2' : a/2^low%q + b/2^low%q + carry low a b < radix P n := by omega
  have c2'' := (Nat.mod_lt ((a+b)/2^low) hq).trans (show q < radix P n by omega)
  have c7 : 2 < radix P n := by omega
  have c3 : oneBit w low a + oneBit w low b < radix P n := by omega
  have c3' : oneBit w low a + oneBit w low b + carry low a b < radix P n := by omega
  have c3'' := (Nat.mod_lt ((a+b)/2^low) (by decide : 0<2)).trans c7
  simp (config := {decide := true}) only [finishList,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,rw',rq,rl,rc,ra,rba,rla,rb,rbb,rlb,base.2.1,Nat.shiftLeft_eq,one_mul,
    Nat.mod_eq_of_lt c5,Nat.mod_eq_of_lt c5',Nat.mod_eq_of_lt c6,Nat.mod_eq_of_lt c6',
    tail_carry hw,Nat.mod_eq_of_lt c6'',Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c2',
    lookup_residue,Nat.mod_eq_of_lt c2'',Nat.mod_eq_of_lt c7,Nat.mod_eq_of_lt c3,
    Nat.mod_eq_of_lt c3',lookup_one_bit w low a b hw,Nat.mod_eq_of_lt c3'',and_self]

end XYSort.RAM.WT
end

-- Solutions.SumRead
section
namespace XYSort.RAM.WT
open Carry MS
def LookupRegs (s : Data) (n a b r w q i j low : ℕ) :=
  Base n s ∧ s.reg 22 = a ∧ s.reg 23 = b ∧ s.reg 24 = 3*n ∧ s.reg 25 = w ∧
  s.reg 26 = q ∧ s.reg 27 = i ∧ s.reg 28 = low ∧ s.reg 29 = n+j ∧ s.reg 30 = r

theorem Tables.move {s z : Data} {n a b r w t q : ℕ} {x : ℕ → ℕ}
    (tab : Tables s n a b r w t q x) (mem : z.mem = s.mem) :
    Tables z n a b r w t q x := by
  unfold Tables Digits Residues Ranks Index at *
  rw [mem]
  exact tab

set_option maxHeartbeats 1200000 in
theorem sum_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b r w t q i j low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hq : 0 < q) (hi : i < n) (hj : j < n) (hl : low < t*w)
    (ha : a+t*(3*n) < radix P n) (hb : b+(t+1)*(3*n) < radix P n)
    (hr : r+(t+1)*(3*n) < radix P n)
    (hwq : q*2^w < radix P n) (hwB : 2*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (regs : LookupRegs s n a b r w q i j low) (tab : Tables s n a b r w t q x) :
    ∃ u ≤ 134, ∃ z, Exec P X Y tape sumCmd s u z ∧ z.mem = s.mem ∧ Stable s z 34 ∧
      z.reg 2 = (x i+x (n+j))/2^low%q ∧ z.reg 3 = (x i+x (n+j))/2^low%2 := by
  obtain ⟨base,ra,rb,rm,rw',rq,ri,rl,rj,rr⟩ := regs
  obtain ⟨u,hu,y,exy,my,sy,cy⟩ := boundary_correct P X Y tape s r w t i j low x
    hw hi hj hl hr base rm rw' ri rl rj rr tab.2.2.1 (tab.2.2.2.1 j hj) (tab.2.2.2.2 j hj)
  have by' : Base n y := ⟨(sy 0 (by decide)).trans base.1,
    (sy 1 (by decide)).trans base.2.1,(sy 9 (by decide)).trans base.2.2⟩
  have ty := tab.move my
  obtain ⟨v,hv,d,exd,md,sd,cd,bd,ld⟩ := read_correct P X Y (dropTape tape u)
    y a b (3*n) w t q i low x hw hq (by omega) hl ha hb hwq by'
    ((sy 22 (by decide)).trans ra) ((sy 23 (by decide)).trans rb)
    ((sy 24 (by decide)).trans rm) ((sy 25 (by decide)).trans rw')
    ((sy 26 (by decide)).trans rq) ((sy 27 (by decide)).trans ri)
    ((sy 28 (by decide)).trans rl) ty.1 ty.2.1
  let tape' := dropTape (dropTape tape u) v
  let e := calculate P X Y tape' d saveList
  have exe : Exec P X Y tape' (straight saveList) d 4 e := straight_exec P X Y saveList tape' d
  have me : e.mem = d.mem := rfl
  have se (k : ℕ) (hk : k ≠ 27 ∧ k ≠ 32 ∧ k ≠ 33 ∧ k ≠ 34) : e.reg k = d.reg k := by
    simp only [e,saveList,calculate,Prim.eval,Data.write,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2,if_false]
  have keep (k : ℕ) (hk : k<2 ∨ k=9 ∨ 21<k ∧ k≠27 ∧ k≠31 ∧ k≠32 ∧ k≠33 ∧ k≠34) :
      e.reg k = s.reg k := (se k (by omega)).trans ((sd k (by omega)).trans (sy k (by omega)))
  have be : Base n e := ⟨(keep 0 (by decide)).trans base.1,(keep 1 (by decide)).trans base.2.1,
    (keep 9 (by decide)).trans base.2.2⟩
  have e25 := (keep 25 (by decide)).trans rw'
  have e26 := (keep 26 (by decide)).trans rq
  have e28 := (keep 28 (by decide)).trans rl
  have e31 := (se 31 (by decide)).trans ((sd 31 (by decide)).trans cy)
  have d9 := (sd 9 (by decide)).trans by'.2.2
  have d29 := (sd 29 (by decide)).trans ((sy 29 (by decide)).trans rj)
  have l1 := Nat.le_mul_of_pos_left (3*n) (show 0<t+1 by omega)
  have cj : n+j < radix P n := by omega
  have cr := (Nat.mod_lt (x i / 2 ^ low) hq).trans (show q < radix P n by omega)
  have cb := (bits_le low w (x i)).trans (show 2 < radix P n by omega)
  have cl : partialLow w low (x i) < radix P n :=
    (suffix_lt _ _).trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.mod_lt low hw).le).trans
      (show 2^w ≤ radix P n by omega))
  have saved : e.reg 27 = n+j ∧ e.reg 32 = x i/2^low%q ∧ e.reg 33 = oneBit w low (x i) ∧
      e.reg 34 = partialLow w low (x i) := by
    simp (config := {decide := true}) only [e,saveList,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,cd,bd,ld,d29,d9,Nat.add_zero,Nat.mod_eq_of_lt cj,Nat.mod_eq_of_lt cr,
      Nat.mod_eq_of_lt cb,Nat.mod_eq_of_lt cl,and_self]
  have te := ty.move (me.trans md)
  obtain ⟨p,hp,f,exf,mf,sf,cf,bf,lf⟩ := read_correct P X Y (dropTape tape' 4)
    e a b (3*n) w t q (n+j) low x hw hq (by omega) hl ha hb hwq be
    ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
    ((keep 24 (by decide)).trans rm) e25 e26 saved.1 e28 te.1 te.2.1
  have bf' : Base n f := ⟨(sf 0 (by decide)).trans be.1,(sf 1 (by decide)).trans be.2.1,
      (sf 9 (by decide)).trans be.2.2⟩
  obtain ⟨k,hk,z,exz,mz,sz,cz,bz⟩ := finish_correct P X Y (dropTape (dropTape tape' 4) p)
    f w q low (x i) (x (n+j)) hw hq hwB hqB bf'
    ((sf 25 (by decide)).trans e25) ((sf 26 (by decide)).trans e26)
    ((sf 28 (by decide)).trans e28) ((sf 31 (by decide)).trans e31)
    ((sf 32 (by decide)).trans saved.2.1) ((sf 33 (by decide)).trans saved.2.2.1)
    ((sf 34 (by decide)).trans saved.2.2.2) cf bf lf
  refine ⟨u+(v+(4+(p+k))), by omega,z,.seq exy (.seq exd (.seq exe (.seq exf exz))),
    mz.trans (mf.trans (me.trans (md.trans my))),?_,cz,bz⟩
  intro l h
  exact (sz l (by omega)).trans ((sf l (by omega)).trans (keep l (by omega)))

end XYSort.RAM.WT
end

-- Solutions.IndexBuild
section
namespace XYSort.RAM.WT
open Carry MS
theorem augment_head {n w t j : ℕ} {x : ℕ → ℕ} (h : j < 2*n) :
    augment n w t x j = x j := if_pos h

theorem Built.frame {s z : Data} {n a w t q : ℕ} {x : ℕ → ℕ} (h : Built s n a w t q x)
    (hf : ∀ i < after n a w t, z.mem i = s.mem i) : Built z n a w t q x := by
  have pow := Nat.two_pow_pos w
  have r := h.2.2.1
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at le
    rw [hf _ (by unfold after workAddr rankAddr resAddr; omega),h.1 _ hk _ hj]
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr rankAddr; rw [Nat.succ_mul t]; omega),h.2.1 _ hk _ hj]
  · intro k hk
    obtain ⟨xs,perm,ord,ind⟩ := r k hk
    refine ⟨xs,perm,ord,?_⟩
    intro j hj
    have lim : xs[j] < 3*n := List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj))
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr; rw [Nat.succ_mul t]; omega),ind j hj]

end XYSort.RAM.WT
end

-- Solutions.SmallLists
section
namespace XYSort
open Finset Filter
namespace Small
variable {n : ℕ}
end Small
theorem modelBits_eventually :
    ∀ᶠ n : ℕ in atTop, modelBits n ≤ n^2 ∧ modelBits n + 3 ≤ 120000002*n*ell n := by
  filter_upwards [eventually_polylog 120000002 1 (by decide),
    eventually_ge_atTop 120000000] with n h hn
  rw [pow_one] at h
  have he := (parameter_bounds (show 2 ≤ n by omega)).1
  have h₁ : 120000002*n*ell n ≤ n^2 := by
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right _ h
  have h₂ := Nat.mul_le_mul hn he
  have h₃ : modelBits n + 3 ≤ 120000002*n*ell n := by
    rw [modelBits,if_pos hn,mul_assoc,mul_assoc]
    omega
  exact ⟨(Nat.le_add_right _ 3).trans (h₃.trans h₁),h₃⟩

end XYSort
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem exec_logStep (tape : ℕ → Fin (radix P n)) (s : Data)
    {i : ℕ} (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(i+1)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight logStep) s 3 z ∧
      z.reg 2 = 2^(i+1)+1 ∧ z.reg 5 = i+1 ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  have h : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have a : i+1 < radix P n := by omega
  have b : 2^(i+1) < radix P n := by omega
  refine ⟨_,straight_exec P X Y logStep tape s,?_,?_,?_,rfl⟩
  · simp (config := {decide := true}) only [logStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h3,h5,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt a,
      Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt space]
  · simp [logStep,calculate,Prim.eval,Data.write,Op.eval,h3,h5,Nat.mod_eq_of_lt a]
  · intro j h2 h5'
    simp [logStep,calculate,Prim.eval,Data.write,h2,h5']

private theorem exec_logLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    {x i m : ℕ} (len : i+m = Nat.clog 2 x)
    (h1 : s.reg 1 = x) (h2 : s.reg 2 = 2^i+1) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logLoop s (5*m+2) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  induction m generalizing i s tape with
  | zero =>
    have hx := Nat.le_pow_clog (show 1 < 2 by decide) x
    rw [← len,Nat.add_zero] at hx
    exact ⟨s,.whileFalse (by omega),by omega,fun _ _ _ => rfl,rfl⟩
  | succ m ih =>
    have lt : i < Nat.clog 2 x := by omega
    have test : 2^i < x := (Nat.lt_clog_iff_pow_lt (by decide)).mp lt
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ Nat.clog 2 x from lt)
    obtain ⟨r,step,r2,r5,regs,mem⟩ := exec_logStep P X Y (dropTape tape 1) s h3 h5 (by omega)
    obtain ⟨z,loop,z5,rest,mem'⟩ := ih (dropTape tape 5) r (i := i+1) (by omega)
      ((regs _ (by decide) (by decide)).trans h1) r2
      ((regs _ (by decide) (by decide)).trans h3) r5
    refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem'.trans mem⟩
    rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
    exact .whileTrue (by omega) step loop

theorem exec_logSetup (tape : ℕ → Fin (radix P n)) (s : Data) {x : ℕ}
    (h1 : s.reg 1 = x) (h3 : s.reg 3 = 1)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logSetup s (logTime x) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  let code : List Prim := [.const 2 2,.const 5 0]
  let r := calculate P X Y tape s code
  have two : 2 < radix P n := by have := Nat.two_pow_pos (Nat.clog 2 x); omega
  have r2 : r.reg 2 = 2^0+1 := by simp [r,code,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt two]
  have r5 : r.reg 5 = 0 := by simp [r,code,calculate,Prim.eval,Data.write]
  have regs (j : ℕ) (a : j ≠ 2) (b : j ≠ 5) : r.reg j = s.reg j := by
    simp [r,code,calculate,Prim.eval,Data.write,a,b]
  obtain ⟨z,loop,z5,rest,mem⟩ := exec_logLoop P X Y (dropTape tape 2) r
    (zero_add (Nat.clog 2 x)) ((regs _ (by decide) (by decide)).trans h1) r2
    ((regs _ (by decide) (by decide)).trans h3) r5 space
  refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem⟩
  rw [show logTime x = 2+(5*Nat.clog 2 x+2) by unfold logTime; omega]
  exact .seq (straight_exec P X Y code tape s) loop

end XYSort.RAM
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
theorem start_le (n a w t : ℕ) : a+t*(3*n) ≤ after n a w t := by
  unfold after workAddr rankAddr resAddr
  have := Nat.two_pow_pos w
  omega

def nextFree (n a : ℕ) := after n (second n a) (ell n) (blocks n)

theorem width {n : ℕ} (hn : 120000000 ≤ n) :
    0 < ell n ∧ 2^ell n < 4*n ∧ modelBits n + 3 < blocks n*ell n := by
  have hn' : 1 < 2*n := by omega
  have he : 0 < ell n := Nat.clog_pos (by decide) hn'
  refine ⟨he,?_,?_⟩
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hn'
    rw [show ell n=(ell n).pred+1 from (Nat.succ_pred_eq_of_pos he).symm,pow_succ]
    unfold ell
    omega
  · unfold modelBits blocks
    rw [if_pos hn, Nat.add_mul]
    omega

theorem dual_space {n a : ℕ} (hn : 120000000 ≤ n) :
    nextFree n a ≤ a + 3000000000*n^2 := by
  have pow := (width hn).2.1
  have nl : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have el : blocks n*(3*n) ≤ 360000003*n^2 := by
    unfold blocks
    rw [show (120000000*n+6)*(3*n) = 360000000*n^2+18*n by ring]
    have e : 6*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have el' := Nat.succ_mul (blocks n) (3*n)
  unfold nextFree second after workAddr rankAddr resAddr
  have bl : blocks n ≤ 120000001*n := by unfold blocks; omega
  change (blocks n+1)*(3*n) = _ at el'
  omega

end XYSort.RAM.WT
end

-- Solutions.ModelSpace
section
namespace XYSort.RAM.WT
structure Fits (P : Program) (n a q : ℕ) : Prop where
  big : 3*2^ell n+2 < radix P n
  t : blocks n < radix P n
  d : modelBits n+3 < radix P n
  first : after n a (ell n) (blocks n) < radix P n
  b : second n a < radix P n
  last : nextFree n a < radix P n
  prod : q*2^ell n < radix P n
  twice : 2*q+2 < radix P n

theorem model_space {n a q : ℕ} {P : Program} (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (small : q ≤ n^60) : Fits P n a q := by
  have h1 : 1 ≤ n := by omega
  have sz := (width hn).2.1
  have h := radix_power_lt P n (a := 70) (by omega)
  have h25 : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 3000000000 ≤ 2000^3 by decide).trans
      (Nat.pow_le_pow_left (by omega : 2000 ≤ n) 3))
  have h5 : 2*n^5 ≤ n^70 := by
    rw [show 70=65+5 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h60 : 4*n^60 ≤ n^70 := by
    rw [show 70=10+60 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have nn : n ≤ n^60 := Nat.le_self_pow (by decide) _
  have last := dual_space (a := a) hn
  have fr := start_le n (second n a) (ell n) (blocks n)
  have f : second n a ≤ nextFree n a := (Nat.le_add_right _ _).trans fr
  have front : after n a (ell n) (blocks n) + blocks n ≤ nextFree n a := f
  have bd : modelBits n+3 < n^5 := by
    have el : ell n ≤ 4*n := le_trans (Nat.lt_two_pow_self.le) sz.le
    have lm := Nat.mul_le_mul_left (120000000*n) el
    rw [show 120000000*n*(4*n)=480000000*n^2 by ring] at lm
    rw [modelBits,if_pos hn]
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
  refine (Nat.mul_le_mul small sz.le).trans_lt (lt_of_le_of_lt ?_ h)
  rw [show 70=60+10 by decide,Nat.pow_add]
  apply Nat.mul_le_mul_left
  rw [show 10=9+1 by decide,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))

end XYSort.RAM.WT
end

-- Solutions.TrieBudget
section
namespace XYSort.Trie
variable {n : ℕ}
/-- The padded depth tree for the integer model has logarithmic height. -/
theorem model_height (hn : 2 ≤ n) :
    height (modelBits n + 3) + 1 ≤ 4 * ell n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  let c := if 120000000 ≤ n then 120000000 else 2
  have hc : 2 ≤ c ∧ c ≤ n := by unfold c; split <;> omega
  have hn' : n ≤ 2^(ell n) := by omega
  have hu : c*n*ell n ≤ 2^(ell n) * 2^(ell n) * 2^(ell n) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hc.2.trans hn') hn') Nat.lt_two_pow_self.le
  have hl := Nat.mul_le_mul (Nat.mul_le_mul hc.1 hn) he
  have bound : height (modelBits n + 3) ≤ ell n + ell n + ell n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_add,pow_add]
    change c*n*ell n+2+3+1 ≤ _
    omega
  omega

theorem model_candidate_bound (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    (candidates D (depths D H)).card ≤ 2^10 * (ell n)^45 := by
  intro D
  apply (scale_candidates_card D H).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hH) (model_height hn)).trans
  calc
    _ = 864 * (ell n)^45 := by unfold Lpar; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem ell_le_double_log (n : ℕ) :
    ell n ≤ 2^(Nat.log 2 (Nat.log 2 n)+2) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  change ell n ≤ 2^(k+2)
  rw [show k+2 = k+1+1 from rfl,pow_succ]
  omega

/-- Two dictionary lookups per search round give O(log log n) lookups
for each retained list, including the case of an empty list. -/
theorem lookup_budget (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    2 * (2 * Nat.clog 2 (candidates D (depths D H)).card + 1) ≤
      402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  intro D
  have bound : Nat.clog 2 (candidates D (depths D H)).card ≤
      10 + (Nat.log 2 (Nat.log 2 n)+2)*45 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact (model_candidate_bound hn H hH).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ell_le_double_log n) 45))
  omega

end XYSort.Trie
end

-- Solutions.ProductModulus
section
namespace XYSort
open Finset Filter
variable {D d n q : ℕ}
namespace PrefixHash
variable {P : Finset ℕ}
end PrefixHash
open PrefixHash
namespace Trie
def productAsk (q : ℕ) (S : Finset ℕ) (D x t : ℕ) : Option ℕ :=
  read ((dictionary S D).image (reduceRecord q)) (t,prefixBits D t x % q)

private theorem read_congr {T U : Finset Record} {k l : ℕ × ℕ}
    (eq : ∀ r, (k,r) ∈ T ↔ (l,r) ∈ U) : read T k = read U l := by
  let F := fun A : Finset ℕ => if h : A.Nonempty then some (A.min' h) else none
  have as_min (R : Finset Record) (a : ℕ × ℕ) :
      read R a = F ((R.filter fun e => e.1 = a).image Prod.snd) := by
    unfold read
    dsimp only [F]
    split
    next yes => rw [dif_pos (yes.image _)]
    next no => rw [dif_neg (mt image_nonempty.mp no)]
  rw [as_min,as_min]
  apply congrArg F
  ext r
  simp [eq]

theorem productAsk_eq {S : Finset ℕ} {x : ℕ}
    (ok : ∀ t ≤ D, ∀ y ∈ S, prefixBits D t y % q = prefixBits D t x % q →
      prefixBits D t y = prefixBits D t x) :
    productAsk q S D x = ask S D x := by
  funext t
  apply read_congr
  intro r
  constructor
  · intro h
    obtain ⟨⟨⟨a,k⟩,b⟩,mem,e⟩ := mem_image.mp h
    simp only [reduceRecord,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,key⟩,rfl⟩ := e
    obtain ⟨y,hy,hr,rfl,hs⟩ := mem_dictionary.mp mem
    have ht := (edge_least hs).1.trans (node_bound hr)
    exact mem_dictionary.mpr ⟨y,hy,hr,(ok _ ht y hy key).symm,hs⟩
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

end Trie
end XYSort
end

-- Solutions.QueryIndex
section
namespace XYSort.RAM.WT
open MS
set_option maxHeartbeats 900000 in
private theorem query_setup {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src a w t q D i j k : ℕ)
    (hi : i<n) (hj : j<n) (hk : k≤D) (hDB : D < radix P n)
    (fit : after n a w t < radix P n) (small : q < radix P n)
    (base : MS.Base n s) (ra : s.reg src=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) (rd : s.reg 47=D) (ri : s.reg 51=i) (rj : s.reg 52=j)
    (rk : s.reg 53=k) :
    ∃ v, Exec P X Y tape (straight (querySetup src)) s 13 v ∧ v.mem=s.mem ∧
      Stable s v 37 ∧ LookupRegs v n a (resAddr n a t) (rankAddr n a t) w q i j (D-k) := by
  refine ⟨_,straight_exec P X Y (querySetup src) tape s,rfl,?_,?_⟩
  · intro l hl
    simp only [querySetup,calculate,Prim.eval,Data.write,show l ≠ 22 by omega,show l ≠ 23 by omega,
      show l ≠ 24 by omega,show l ≠ 25 by omega,show l ≠ 26 by omega,show l ≠ 27 by omega,
      show l ≠ 28 by omega,show l ≠ 29 by omega,show l ≠ 30 by omega,show l ≠ 2 by omega,if_false]
  have lt := Nat.le_mul_of_pos_right (t+1) (show 0 < 3*n by omega)
  have pow : w < 2^w := Nat.lt_two_pow_self
  unfold after workAddr rankAddr resAddr at fit
  have z3 : 3 < radix P n := by omega
  have za : a < radix P n := by omega
  have zm : 3*n < radix P n := by omega
  have zw : w < radix P n := by omega
  have zi : i < radix P n := by omega
  have zj : n+j < radix P n := by omega
  have zt1 : t+1 < radix P n := by omega
  have zl : t*(3*n) < radix P n := by omega
  have zb : a+t*(3*n) < radix P n := by omega
  have zk : (t+1)*(3*n) < radix P n := by omega
  have zr : a+t*(3*n)+(t+1)*(3*n) < radix P n := by omega
  have zs : (D+radix P n-k) % radix P n = D-k := by
    rw [show D+radix P n-k = radix P n+(D-k) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  simp (config := {decide := true}) only [LookupRegs,MS.Base,querySetup,calculate,Prim.eval,Op.eval,
    Data.write,if_true,if_false,base.1,base.2.1,base.2.2,ra,rt,rw',rq,rd,ri,rj,rk,Nat.add_zero,zs,
    Nat.mod_eq_of_lt z3,Nat.mod_eq_of_lt za,Nat.mod_eq_of_lt zm,Nat.mod_eq_of_lt zw,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt zi,Nat.mod_eq_of_lt zj,Nat.mod_eq_of_lt zt1,
    Nat.mod_eq_of_lt zl,Nat.mod_eq_of_lt zb,Nat.mod_eq_of_lt zk,Nat.mod_eq_of_lt zr,
    rankAddr,resAddr,and_self]

theorem query_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src a w t q D i j k : ℕ) (x : ℕ → ℕ)
    (_hs : 42<src) (hw : 0<w) (hq : 0<q) (hi : i<n) (hj : j<n) (hk : k≤D)
    (hD : D<t*w) (hDB : D < radix P n) (fit : after n a w t < radix P n)
    (prod : q*2^w < radix P n) (hwB : 3*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (base : MS.Base n s) (ra : s.reg src=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) (rd : s.reg 47=D) (ri : s.reg 51=i) (rj : s.reg 52=j)
    (rk : s.reg 53=k) (h : Built s n a w t q x) :
    ∃ u ≤ 160, ∃ z, Exec P X Y tape (queryCmd src) s u z ∧ z.mem=s.mem ∧ Stable s z 37 ∧
      z.reg 2=prefixBits D k (x i+x (n+j)) % q ∧ z.reg 3=prefixBits D k (x i+x (n+j)) % 2 := by
  obtain ⟨v,ev,mv,sv,regs⟩ := query_setup P X Y tape s src a w t q D i j k hi hj hk hDB
    fit (by omega) base ra rt rw' rq rd ri rj rk
  unfold Built at h
  unfold after workAddr rankAddr resAddr at fit
  obtain ⟨u,hu,z,ez,mz,sz,r,b⟩ := sum_correct P X Y (dropTape tape 13) v
    a (resAddr n a t) (rankAddr n a t) w t q i j (D-k) (augment n w t x)
    hw hq hi hj (by omega) (by omega) (by unfold resAddr; omega)
    (by unfold rankAddr resAddr; omega) prod (by omega) hqB regs (h.move mv)
  rw [augment_head (j:=i) (by omega),augment_head (j:=n+j) (by omega)] at r b
  refine ⟨13+u,by omega,z,.seq ev ez,mz.trans mv,?_,r,b⟩
  intro l hl
  exact (sz l (by omega)).trans (sv l hl)

end XYSort.RAM.WT
end

-- Solutions.PrefixIndex
section
namespace XYSort.RAM.WT
open MS Filter PrefixHash
variable {n : ℕ}
theorem Ready.move {s z : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (mem : ∀ i < nextFree n a, z.mem i = s.mem i)
    (reg : ∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤49 → z.reg j=s.reg j) : Ready z a q A B := by
  have le : after n a (ell n) (blocks n) ≤ nextFree n a :=
    (Nat.le_add_right _ (blocks n)).trans ((Nat.le_add_right (second n a) _).trans
      (start_le n (second n a) (ell n) (blocks n)))
  exact ⟨⟨(reg 0 (by decide)).trans ok.base.1,(reg 1 (by decide)).trans ok.base.2.1,
    (reg 9 (by decide)).trans ok.base.2.2⟩,(reg 43 (by decide)).trans ok.r43,
    (reg 44 (by decide)).trans ok.r44,(reg 45 (by decide)).trans ok.r45,
    (reg 46 (by decide)).trans ok.r46,(reg 47 (by decide)).trans ok.r47,
    (reg 49 (by decide)).trans ok.r49,ok.pos,ok.small,
    ok.first.frame (fun i hi => mem i (hi.trans_le le)),ok.shifted.frame mem,ok.exactKeys⟩

theorem row_sum (A B : Fin n → ℕ) (p : Cell n) :
    rows A B p.1.val = A p.1 ∧ rows A B (n+p.2.val) = B p.2 := by
  simp [rows,p.1.isLt,show ¬ n+p.2.val<n by omega,p.2.isLt]

theorem Ready.query {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (b : Bool) (p : Cell n) (k : ℕ) (hk : k≤modelBits n+3)
    (ri : s.reg 51 = p.1.val) (rj : s.reg 52 = p.2.val) (rk : s.reg 53=k) :
    ∃ u ≤ 160, ∃ z, Exec P X Y tape (readAt b) s u z ∧ z.mem=s.mem ∧ Stable s z 37 ∧
      z.reg 2=representedPrefix (modelBits n+3) b k (sums A B p) % q ∧
      z.reg 3=representedPrefix (modelBits n+3) b k (sums A B p) % 2 := by
  have cap := model_space hn hf ha ok.small
  obtain ⟨hw,_,hd⟩ := width hn
  obtain ⟨ai,bj⟩ := row_sum A B p
  cases b
  · have h := query_correct P X Y tape s 43 a _ _ q _ _ _ k (rows A B) (by decide) hw ok.pos
      p.1.isLt p.2.isLt hk hd cap.d cap.first cap.prod cap.big cap.twice ok.base
      ok.r43 ok.r44 ok.r45 ok.r46 ok.r47 ri rj rk ok.first
    rw [ai,bj] at h
    exact h
  · have h := query_correct P X Y tape s 49 (second n a) _ _ q _ _ _ k
      (shiftRows n (modelBits n+3) (rows A B)) (by decide) hw ok.pos
      p.1.isLt p.2.isLt hk hd cap.d cap.last cap.prod cap.big cap.twice ok.base
      ok.r49 ok.r44 ok.r45 ok.r46 ok.r47 ri rj rk ok.shifted
    simp only [shiftRows,p.1.isLt,if_true,show ¬ n+p.2.val<n by omega,if_false,ai,bj,
      Nat.add_right_comm (A p.1) (thirdShift (modelBits n+3))] at h
    exact h

end XYSort.RAM.WT
end

-- Solutions.IndexLCP
section
namespace XYSort.RAM.WT
namespace PairQuery
variable {n : ℕ}
def Kept (s z : Data) :=
  z.mem = s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 → z.reg j=s.reg j

theorem Kept.trans {s z u : Data} (h : Kept s z) (g : Kept z u) : Kept s u :=
  ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

theorem Kept.ready {s z : Data} {a q : ℕ} {A B : Fin n → ℕ}
    (h : Kept s z) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

def pack (n key i j l : ℕ) := ((key*n+j)*n+i)*n^3+l

private theorem append_lt {x y a b : ℕ} (hx : x < n^a) (hy : y < n^b) :
    x*n^b+y < n^(a+b) := by
  rw [Nat.pow_add]
  have h := Nat.mul_le_mul_right (n^b) (show x+1≤n^a from hx)
  rw [Nat.succ_mul] at h
  omega

private theorem packed_limit (P : Program) (_hn : 0 < n) (hf : 70 ≤ P.factor)
    {key i j l : ℕ} (keylt : key < n^60) (hi : i<n) (hj : j<n) (hl : l<n^3) :
    pack n key i j l < radix P n := by
  have a : key*n+j < n^61 := by simpa using append_lt keylt (show j<n^1 by simpa)
  have b : (key*n+j)*n+i < n^62 := by simpa using append_lt a (show i<n^1 by simpa)
  exact (append_lt b hl).trans (radix_power_lt P n (a := 65) (by omega))

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ k, k<2 ∨ k=9 ∨ 39≤k ∧ k≠51 ∧ k≠52 → z.reg k=s.reg k

theorem Hold.ready {s z : Data} {a q : ℕ} {A B : Fin n → ℕ}
    (h : Hold s z) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

private theorem save_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (p p' : Cell n) (l key : ℕ) (hf : 70≤P.factor)
    (base : MS.Base n s) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val)
    (r38 : s.reg 38=l) (r2 : s.reg 2=key) (kl : key < n^60) (ll : l < n^3) :
    ∃ z, Exec P X Y tape (straight save) s 10 z ∧ Hold s z ∧
      z.reg 51=p'.1.val ∧ z.reg 52=p'.2.val ∧ z.reg 38=pack n key p.1.val p.2.val l := by
  refine ⟨_,straight_exec P X Y save tape s,⟨rfl,?_⟩,?_⟩
  · intro k hk
    simp only [save,calculate,Prim.eval,Data.write,show k≠3 by omega,show k≠4 by omega,
      show k≠38 by omega,show k≠51 by omega,show k≠52 by omega,if_false]
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have b := packed_limit P hn hf kl p.1.isLt p.2.isLt ll
  unfold pack at b
  have c := Nat.le_mul_of_pos_right ((key*n+p.2.val)*n+p.1.val) (Nat.pow_pos (n:=3) hn)
  have d := Nat.le_mul_of_pos_right (key*n+p.2.val) hn
  have h3 := radix_power_lt P n (a:=3) (by omega)
  have h2 := radix_power_lt P n (a:=2) (by omega)
  have h4 : key*n<radix P n := by omega
  have h5 : key*n+p.2.val<radix P n := by omega
  have h6 : (key*n+p.2.val)*n<radix P n := by omega
  have h7 : (key*n+p.2.val)*n+p.1.val<radix P n := by omega
  have h8 : ((key*n+p.2.val)*n+p.1.val)*n^3<radix P n := by omega
  have hi := p'.1.isLt.trans (input_fits P)
  have hj := p'.2.isLt.trans (input_fits P)
  simp (config := {decide := true}) only [save,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,base.2.2,r51,r52,r61,r62,r38,r2,← sq,← Nat.pow_succ,
    Nat.add_zero,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
    Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,pack,and_self]

private theorem restore_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (p : Cell n) (l key : ℕ) (hf : 70≤P.factor)
    (base : MS.Base n s) (r38 : s.reg 38=pack n key p.1.val p.2.val l)
    (kl : key < n^60) (ll : l < n^3) :
    ∃ z, Exec P X Y tape (straight restore) s 8 z ∧ Hold s z ∧
      z.reg 51=p.1.val ∧ z.reg 52=p.2.val ∧ z.reg 38=l ∧ z.reg 3=key ∧ z.reg 2=s.reg 2 := by
  refine ⟨_,straight_exec P X Y restore tape s,⟨rfl,?_⟩,?_⟩
  · intro k hk
    simp only [restore,calculate,Prim.eval,Data.write,show k≠3 by omega,show k≠4 by omega,
      show k≠38 by omega,show k≠51 by omega,show k≠52 by omega,if_false]
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have b := packed_limit P hn hf kl p.1.isLt p.2.isLt ll
  unfold pack at b
  have c := Nat.le_mul_of_pos_right ((key*n+p.2.val)*n+p.1.val) (Nat.pow_pos (n:=3) hn)
  have d := Nat.le_mul_of_pos_right (key*n+p.2.val) hn
  have h3 := radix_power_lt P n (a:=3) (by omega)
  have h2 := radix_power_lt P n (a:=2) (by omega)
  have h5 : key*n+p.2.val<radix P n := by omega
  have h7 : (key*n+p.2.val)*n+p.1.val<radix P n := by omega
  have hi := p.1.isLt.trans (input_fits P)
  have hj := p.2.isLt.trans (input_fits P)
  have hk := kl.trans (radix_power_lt P n (by omega))
  have hl := ll.trans h3
  have div (x y m : ℕ) (hy : y<m) : (x*m+y)/m=x := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hy,zero_add]
  have rem (x y m : ℕ) (hy : y<m) : (x*m+y)%m=y := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]
  simp (config := {decide := true}) only [restore,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,r38,pack,← sq,← Nat.pow_succ,div _ _ _ ll,rem _ _ _ ll,
    div _ _ _ p.1.isLt,rem _ _ _ p.1.isLt,div _ _ _ p.2.isLt,rem _ _ _ p.2.isLt,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h7,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl,and_self]

set_option maxHeartbeats 1000000 in
theorem compareAt_correct {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (b : Bool) (p p' : Cell n) (k : ℕ) (hk : k≤modelBits n+3)
    (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val) (r53 : s.reg 53=k)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val) (ll : s.reg 38<n^3) :
    ∃ t ≤ 338, ∃ z, Exec P X Y tape (compareAt b) s t z ∧ Kept s z ∧
      z.reg 38=s.reg 38 ∧ z.reg 39=s.reg 39 ∧ z.reg 53=k ∧
      z.reg 3=PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p) % q ∧
      z.reg 2=PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p') % q := by
  obtain ⟨u,hu,y,ey,my,sy,hy,_⟩ := ok.query P X Y tape hn hf ha b p k hk r51 r52 r53
  let key := PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p) % q
  have kl : key<n^60 := (Nat.mod_lt _ ok.pos).trans_le ok.small
  have ry := ok.move (fun i _ => congrFun my i) (fun j hj => sy j (by omega))
  obtain ⟨d,ed,hd,d51,d52,d38⟩ := save_correct P X Y (dropTape tape u) y p p' _ key hf ry.base
    ((sy 51 (by decide)).trans r51) ((sy 52 (by decide)).trans r52)
    ((sy 61 (by decide)).trans r61) ((sy 62 (by decide)).trans r62)
    (sy 38 (by decide)) hy kl ll
  have d53 := (hd.2 53 (by decide)).trans ((sy 53 (by decide)).trans r53)
  let w := dropTape (dropTape tape u) 10
  obtain ⟨v,hv,e,ee,me,se,he,_⟩ := (hd.ready ry).query P X Y w hn hf ha b p' k hk d51 d52 d53
  have re := (hd.ready ry).move (fun i _ => congrFun me i) (fun j hj => se j (by omega))
  obtain ⟨z,ez,hz,z51,z52,z38,z3,z2⟩ := restore_correct P X Y (dropTape w v) e p _ key hf
    re.base ((se 38 (by decide)).trans d38) kl ll
  have retain (j : ℕ) (hj : j<2 ∨ j=9 ∨ 39≤j ∧ j≠51 ∧ j≠52) : z.reg j=s.reg j :=
    (hz.2 j hj).trans ((se j (by omega)).trans ((hd.2 j hj).trans (sy j (by omega))))
  refine ⟨u+(10+(v+8)),by omega,z,.seq ey (.seq ed (.seq ee ez)),⟨hz.1.trans
    (me.trans (hd.1.trans my)),?_⟩,z38,retain 39 (by decide),(retain 53 (by decide)).trans r53,z3,z2.trans he⟩
  intro j hj
  by_cases h51 : j=51
  · subst j; exact z51.trans r51.symm
  by_cases h52 : j=52
  · subst j; exact z52.trans r52.symm
  exact retain j (by omega)

theorem same_prefix {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (k : ℕ) (hk : k≤modelBits n+3) :
    let D := modelBits n+3
    let f := Trie.reprValues (sums A B) D b
    PrefixHash.representedPrefix D b k (sums A B p) % q =
      PrefixHash.representedPrefix D b k (sums A B p') % q ↔ k ≤ lcp D (f p) (f p') := by
  intro D f
  rw [ok.exactKeys b k hk p p']
  have eq (i : Cell n) : PrefixHash.representedPrefix D b k (sums A B i) =
      prefixBits D k (f i) := by cases b <;> rfl
  rw [eq,eq]
  have bd (i : Cell n) : f i < 2^D := by
    cases b
    · exact (fit i).trans_le (Nat.pow_le_pow_right (by decide) (by unfold D; omega))
    · exact shifted_fits (fit i)
  exact ⟨le_lcp hk,fun h => prefixBits_shorten h (lcp_le _ _ _) (lcp_eq (bd p) (bd p'))⟩

private theorem adjust_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (k : ℕ) (hk : 0<k) (room : k+1<radix P n)
    (base : MS.Base n s) (r53 : s.reg 53=k) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape adjust s u z ∧ Kept s z ∧
       z.reg 38 = (if s.reg 3=s.reg 2 then k+1 else s.reg 38) ∧
       z.reg 39 = (if s.reg 3=s.reg 2 then s.reg 39 else k-1) := by
  have keep (j v : ℕ) (hj : j=38 ∨ j=39) : Kept s (s.write (radix P n) j v) :=
    ⟨rfl,fun i hi => if_neg (by omega)⟩
  have minus : (s.reg 53+radix P n-s.reg 1)%radix P n = k-1 := by
    rw [r53,base.2.1,show k+radix P n-1=k-1+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  by_cases h : s.reg 3≤s.reg 2
  · by_cases h' : s.reg 2≤s.reg 3
    · have he := le_antisymm h h'
      refine ⟨3,by decide,_,.ifTrue h (.ifTrue h' (.prim (.bin 38 .add 53 1))),
        keep _ _ (Or.inl rfl),?_,?_⟩
      · change (s.reg 53+s.reg 1)%radix P n=_
        rw [if_pos he,r53,base.2.1,Nat.mod_eq_of_lt room]
      · rw [if_pos he]; rfl
    · have ne : s.reg 3≠s.reg 2 := by omega
      refine ⟨4,by decide,_,.ifTrue h (.ifFalse h' (.prim (.bin 39 .sub 53 1))),
        keep _ _ (Or.inr rfl),?_,?_⟩
      · rw [if_neg ne]; rfl
      · rw [if_neg ne]; exact minus
  · have ne : s.reg 3≠s.reg 2 := by omega
    refine ⟨3,by decide,_,.ifFalse h (.prim (.bin 39 .sub 53 1)),keep _ _ (Or.inr rfl),?_,?_⟩
    · rw [if_neg ne]; rfl
    · rw [if_neg ne]; exact minus

private theorem mid_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (lo hi : ℕ) (fit : lo+hi < radix P n) (two : 2<radix P n)
    (hlo : s.reg 38=lo) (hhi : s.reg 39=hi) :
    ∃ z, Exec P X Y tape (straight midpoint) s 3 z ∧ Kept s z ∧
      z.reg 38=lo ∧ z.reg 39=hi ∧ z.reg 53=(lo+hi)/2 := by
  refine ⟨_,straight_exec P X Y midpoint tape s,⟨rfl,?_⟩,hlo,hhi,?_⟩
  · intro j hj
    simp only [midpoint,calculate,Data.write,Prim.eval,show j≠2 by omega,show j≠53 by omega,if_false]
  · have hh : (lo+hi)/2 < radix P n := by omega
    simp (config := {decide := true}) only [midpoint,calculate,Data.write,Prim.eval,Op.eval,
      if_true,if_false,hlo,hhi,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt hh]

set_option maxHeartbeats 1000000 in
private theorem loop_correct {a q : ℕ} {A B : Fin n → ℕ}
    (P : Program) (X Y : Fin n → ℝ) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (r : ℕ)
    (hr : r=lcp (modelBits n+3) (Trie.reprValues (sums A B) (modelBits n+3) b p)
                                (Trie.reprValues (sums A B) (modelBits n+3) b p'))
    (fuel : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data) (lo hi : ℕ)
    (ok : Ready s a q A B) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi)
    (hl : lo≤r) (hu : r≤hi) (hm : hi≤modelBits n+3) (len : hi-lo+1≤2^fuel) :
    ∃ t ≤ 347*fuel+2, ∃ z, Exec P X Y tape (loop b) s t z ∧ Kept s z ∧ z.reg 39=r := by
  induction fuel generalizing tape s lo hi with
  | zero =>
    rw [Nat.pow_zero] at len
    exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩
  | succ fuel ih =>
    by_cases more : lo<hi
    · rw [Nat.pow_succ] at len
      have n3 : 3*n^2 ≤ n^3 := by
        rw [Nat.pow_succ' (m := n) (n := 2)]
        exact Nat.mul_le_mul_right _ (by omega)
      have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
      have nbound := radix_power_lt P n (a:=3) (by omega)
      let k := (lo+1+hi)/2
      have hk : lo<k ∧ k≤hi := by unfold k; omega
      obtain ⟨d,ed,dk,d38,d39,d53⟩ := mid_correct P X Y (dropTape tape 1) s (lo+1) hi
        (by omega) (by omega) r38 r39
      let w := dropTape (dropTape tape 1) 3
      obtain ⟨i,ic,u,eu,uk,u38,u39,u53,lkey,rkey⟩ := compareAt_correct (dk.ready ok)
        P X Y w hn hf ha b p p' k (by omega) ((dk.2 51 (by decide)).trans r51)
        ((dk.2 52 (by decide)).trans r52) d53 ((dk.2 61 (by decide)).trans r61)
        ((dk.2 62 (by decide)).trans r62) (by omega)
      have same : u.reg 3=u.reg 2 ↔ k≤r := by
        rw [lkey,rkey,hr]
        exact same_prefix ok fit b p p' k (by omega)
      have keep := dk.trans uk
      obtain ⟨j,jc,v,ev,vk,v38,v39⟩ := adjust_correct P X Y (dropTape w i) u k (by omega)
        (by omega) (keep.ready ok).base u53
      rw [u38,d38] at v38
      rw [u39,d39] at v39
      have low : v.reg 38=(if k≤r then k else lo)+1 := by split_ifs at * <;> omega
      have high : v.reg 39=(if k≤r then hi else k-1) := by split_ifs at * <;> omega
      have len' : (if k≤r then hi else k-1)-(if k≤r then k else lo)+1≤2^fuel := by
        unfold k
        split <;> omega
      let c := 3+(i+j)
      have keep' := keep.trans vk
      obtain ⟨t,tc,z,ez,zk,z39⟩ := ih (dropTape tape (1+c+1)) v _ _ (keep'.ready ok)
        ((keep'.2 51 (by decide)).trans r51) ((keep'.2 52 (by decide)).trans r52)
        ((keep'.2 61 (by decide)).trans r61) ((keep'.2 62 (by decide)).trans r62)
        low high (by split <;> omega) (by split <;> omega) (by split <;> omega) len'
      exact ⟨1+c+1+t,by unfold c; omega,z,.whileTrue (by omega) (.seq ed (.seq eu ev)) ez,
        keep'.trans zk,z39⟩
    · exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩

end PairQuery
open PairQuery
theorem Ready.lcp_query {n a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val) :
    let f := Trie.reprValues (sums A B) (modelBits n+3) b
    ∃ t ≤ 1000*ell n, ∃ z, Exec P X Y tape (lcpCmd b) s t z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 → z.reg j=s.reg j) ∧
      z.reg 2=lcp (modelBits n+3) (f p) (f p') := by
  intro f
  let D := modelBits n+3
  have fD : D < radix P n := hd.trans_lt (radix_power_lt P n (by omega))
  have one : 1 < radix P n := (show 1 < n by omega).trans (input_fits P)
  let d := calculate P X Y tape s PairQuery.init
  have ed : Exec P X Y tape (straight PairQuery.init) s 2 d :=
    straight_exec P X Y _ tape s
  have dk : Kept s d := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [d,PairQuery.init,calculate,Prim.eval,Data.write,show j≠38 by omega,
      show j≠39 by omega,if_false]
  have d38 : d.reg 38 = 0+1 := Nat.mod_eq_of_lt one
  have d39 : d.reg 39 = D := by
    change (s.reg 47 + s.reg 9)%radix P n = _
    rw [ok.r47,ok.base.2.2,Nat.add_zero]
    exact Nat.mod_eq_of_lt fD
  have len : D-0+1 ≤ 2^(2*ell n) := by
    have cnt := Nat.pow_le_pow_left (show 2*n ≤ 2^ell n from Nat.le_pow_clog (by decide) _) 2
    rw [← pow_mul,Nat.mul_comm (ell n),Nat.mul_pow] at cnt
    have hi : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
    change 4*n^2 ≤ _ at cnt
    unfold D
    omega
  obtain ⟨u,hu,v,ev,vk,v39⟩ := PairQuery.loop_correct P X Y hn hf ha hd fit b p p'
    (lcp D (f p) (f p')) rfl (2*ell n) (dropTape tape 2) d 0 D (dk.ready ok)
    ((dk.2 51 (by decide)).trans r51) ((dk.2 52 (by decide)).trans r52)
    ((dk.2 61 (by decide)).trans r61) ((dk.2 62 (by decide)).trans r62)
    d38 d39 (Nat.zero_le _) (lcp_le _ _ _) le_rfl len
  have w := dk.trans vk
  have he := (width hn).1
  refine ⟨2+(u+1),by omega,_,.seq ed (.seq ev (.prim (.bin 2 .add 39 9))),w.1,?_,?_⟩
  · intro j hj
    exact (if_neg (show j≠2 by omega)).trans (w.2 j hj)
  · change (v.reg 39+v.reg 9)%radix P n=_
    rw [v39,w.2 9 (by decide),ok.base.2.2,Nat.add_zero,Nat.mod_eq_of_lt ((lcp_le _ _ _).trans_lt fD)]

end XYSort.RAM.WT
end

-- Solutions.IndexCompare
section
namespace XYSort.RAM.WT.CSort
open MS
variable {n a q : ℕ} {A B : Fin n → ℕ} {P : Program} {X Y : Fin n → ℝ}
  {s z : Data} {t : ℕ} {tape : ℕ → Fin (radix P n)}
def reals (A : Fin n → ℕ) : Fin n → ℝ := fun i => A i

structure Cfg (P : Program) (a : ℕ) (A B : Fin n → ℕ) : Prop where
  big : 120000000 ≤ n
  factor : 70 ≤ P.factor
  small : a ≤ n^5
  size : modelBits n+3 ≤ n^2
  fit : ∀ p, sums A B p < 2^modelBits n
  inj : Function.Injective (sums A B)

theorem Cfg.lt (cfg : Cfg P a A B) (x y : Cell n) :
    trueRank (reals A) (reals B) x < trueRank (reals A) (reals B) y ↔ sums A B x < sums A B y := by
  rw [trueRank_lt_iff]
  have cast (p : Cell n) : reals A p.1+reals B p.2 = (sums A B p:ℝ) := by
    simp [reals,sums]
  rw [cast,cast,Nat.cast_lt,Nat.cast_inj]
  constructor
  · rintro (lt|⟨e,h⟩)
    · exact lt
    have := cfg.inj e
    subst y
    simp at h
  · exact Or.inl

def Limited (R : ℕ) (s : Data) := ∀ j, 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25 → s.reg j<R

theorem Limited.next {cmd : Cmd} (h : Limited (radix P n) s)
    (e : Exec P X Y tape cmd s t z) : Limited (radix P n) z := by
  induction e with
  | skip => exact h
  | @prim w s p =>
    have write (d v : ℕ) : Limited (radix P n) (s.write (radix P n) d v) := by
      intro j hj
      simp only [Data.write]
      split
      · exact Nat.mod_lt _ (radix_pos P n)
      · exact h j hj
    cases p with
    | store => exact h
    | _ => exact write _ _
  | seq _ _ f g => exact g (f h)
  | ifTrue _ _ ih => exact ih h
  | ifFalse _ _ ih => exact ih h
  | whileFalse => exact h
  | whileTrue _ _ _ f g => exact g (f h)

structure Good (P : Program) (a q : ℕ) (A B : Fin n → ℕ) (s : Data) : Prop where
  ok : Ready s a q A B
  lim : Limited (radix P n) s

def Keep (s z : Data) (r : ℕ) :=
  ∀ j, j<2 ∨ j=9 ∨ r<j ∧ j≤25 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j

theorem Good.move {cmd : Cmd} (h : Good P a q A B s) (ex : Exec P X Y tape cmd s t z)
    (mem : ∀ i < nextFree n a, z.mem i=s.mem i)
    (reg : ∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤49 → z.reg j=s.reg j) : Good P a q A B z :=
  ⟨h.ok.move mem reg,h.lim.next ex⟩

private theorem cmp_bit {x y D : ℕ} (hx : x<2^D) (hy : y<2^D) (lt : lcp D x y<D) :
    prefixBits D (lcp D x y+1) x%2 = 0 ↔ x<y := by
  let r := lcp D x y
  have ne : prefixBits D (r+1) x ≠ prefixBits D (r+1) y := fun e =>
    Nat.not_succ_le_self r (le_lcp lt e)
  have eq : prefixBits D (r+1) x/2 = prefixBits D (r+1) y/2 := by
    have d : D-r = D-(r+1)+1 := by unfold r; omega
    have h : prefixBits D r x = prefixBits D r y := lcp_eq hx hy
    unfold prefixBits at *
    rw [d,pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at h
    exact h
  change prefixBits D (r+1) x%2 = 0 ↔ _
  rcases le_total x y with h|h
  · have := prefixBits_mono D (r+1) h
    have ih : x≠y := fun e => ne (congrArg (prefixBits D (r+1)) e)
    omega
  · have := prefixBits_mono D (r+1) h
    omega

def bit : Cmd :=
  .ifLE 47 2 (.const 17 1)
    (.seq (.bin 53 .add 2 1) (.seq (readAt false) (.bin 17 .add 3 9)))

def bitsCmd : Cmd := .seq (lcpCmd false) bit

private theorem bit_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : Cfg P a A B) (ok : Ready s a q A B)
    (x y : Cell n) (h51 : s.reg 51=x.1.val) (h52 : s.reg 52=x.2.val)
    (h2 : s.reg 2=lcp (modelBits n+3) (sums A B x) (sums A B y)) :
    ∃ t ≤ 164, ∃ z, Exec P X Y tape bit s t z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 → z.reg j=s.reg j) ∧
      (z.reg 17=0 ↔ sums A B x < sums A B y) := by
  let D := modelBits n+3
  have hv (p : Cell n) : sums A B p < 2^D :=
    (cfg.fit _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold D; omega))
  have h47 := ok.r47
  have hf := cfg.factor
  have cap : D < radix P n := cfg.size.trans_lt (radix_power_lt P n (by omega))
  have one : 1<radix P n := by unfold D at cap; omega
  by_cases h : s.reg 47 ≤ s.reg 2
  · have le := lcp_le D (sums A B x) (sums A B y)
    have e := lcp_eq (hv x) (hv y)
    rw [show lcp D (sums A B x) (sums A B y)=D by unfold D at *; omega] at e
    simp [prefixBits] at e
    refine ⟨2,by decide,_,.ifTrue h (.prim (.const 17 1)),rfl,fun _ hj => if_neg (by omega),?_⟩
    simp [Prim.eval,Data.write,Nat.mod_eq_of_lt one,e]
  have lt : lcp D (sums A B x) (sums A B y)<D := by unfold D; omega
  let v := s.write (radix P n) 53 (s.reg 2+s.reg 1)
  have ev : Exec P X Y (dropTape tape 1) (.bin 53 .add 2 1) s 1 v := .prim _
  have vok := ok.move (z:=v) (fun _ _ => rfl) (fun j hj => if_neg (by omega))
  have vk : v.reg 53 = lcp D (sums A B x) (sums A B y)+1 := by
    have bound : lcp D (sums A B x) (sums A B y)+1 < radix P n := by omega
    simp only [v,Data.write,if_true,h2,ok.base.2.1,Nat.mod_eq_of_lt bound,D] at *
  obtain ⟨u,hu,z,ez,mz,kz,_,bz⟩ := vok.query P X Y (dropTape (dropTape tape 1) 1)
    cfg.big cfg.factor cfg.small false x _ lt h51 h52 vk
  change z.reg 3 = prefixBits D (lcp D (sums A B x) (sums A B y)+1) (sums A B x) % 2 at bz
  have z3 : z.reg 3 < radix P n := by omega
  refine ⟨1+(1+(u+1))+1,by omega,_,.ifFalse h (.seq ev (.seq ez (.prim (.bin 17 .add 3 9)))),
    mz,?_,?_⟩
  · intro j hj
    exact (show _=z.reg j from if_neg (by omega)).trans
      ((kz j (by omega)).trans (if_neg (by omega)))
  simp only [Prim.eval,Data.write,if_true,Op.eval,kz 9 (by decide),vok.base.2.2,Nat.add_zero,
    Nat.mod_eq_of_lt z3]
  rw [bz]
  exact cmp_bit (hv x) (hv y) lt

def copy (src dst : ℕ) : ℕ → Cmd
  | 0 => .skip
  | j+1 => .seq (copy src dst j) (.bin (dst+j) .add (src+j) 9)

private theorem copy_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (src dst k : ℕ) (h9 : s.reg 9=0)
    (ne : 9<dst ∨ dst+k≤9) (sep : src+k≤dst ∨ dst+k≤src)
    (cap : ∀ j<k, s.reg (src+j) < radix P n) :
    ∃ z, Exec P X Y tape (copy src dst k) s k z ∧ z.mem=s.mem ∧
      (∀ i, i<dst ∨ dst+k≤ i → z.reg i=s.reg i) ∧
      ∀ i<k, z.reg (dst+i)=s.reg (src+i) := by
  induction k with
  | zero => exact ⟨s,.skip,rfl,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    obtain ⟨v,ev,mv,sv,cv⟩ := ih (by omega) (by omega) (fun j hj => cap j (by omega))
    refine ⟨_,.seq ev (.prim (.bin (dst+k) .add (src+k) 9)),mv,?_,?_⟩
    · intro i hi
      exact (if_neg (show i≠dst+k by omega)).trans (sv i (by omega))
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact (if_neg (show dst+i≠dst+k by omega)).trans (cv i lt)
    subst i
    simp only [Prim.eval,Data.write,Op.eval,if_true,sv 9 (by omega),h9,Nat.add_zero,
      sv (src+k) (by omega),Nat.mod_eq_of_lt (cap k (by omega))]

def save := Cmd.seq (copy 2 54 7) (copy 18 70 8)

def restore := Cmd.seq (copy 54 2 7) (copy 70 18 8)

private theorem save_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (h : Good P a q A B s) :
    ∃ z, Exec P X Y tape save s 15 z ∧ z.mem=s.mem ∧
      (∀ i, i≤50 ∨ 80≤ i → z.reg i=s.reg i) ∧
      ∀ j, 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25 → z.reg (52+j)=s.reg j := by
  obtain ⟨v,ev,mv,sv,cv⟩ := copy_run P X Y tape s 2 54 7 h.ok.base.2.2
    (by decide) (by decide) (fun j hj => h.lim _ (by omega))
  obtain ⟨z,ez,mz,sz,cz⟩ := copy_run P X Y (dropTape tape 7) v 18 70 8
    ((sv 9 (by decide)).trans h.ok.base.2.2) (by decide) (by decide)
    (fun j hj => by rw [sv _ (by omega)]; exact h.lim _ (by omega))
  refine ⟨z,.seq ev ez,mz.trans mv,fun i hi => (sz _ (by omega)).trans (sv _ (by omega)),?_⟩
  intro j hj
  rcases hj with hj|hj
  · rw [sz _ (by omega),show 52+j=54+(j-2) by omega,cv _ (by omega),show 2+(j-2)=j by omega]
  · rw [show 52+j=70+(j-18) by omega,cz _ (by omega),sv _ (by omega),show 18+(j-18)=j by omega]

private theorem restore_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s v : Data) (h : Limited (radix P n) s) (h9 : v.reg 9=0)
    (back : ∀ j, 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25 → v.reg (52+j)=s.reg j) :
    ∃ z, Exec P X Y tape restore v 15 z ∧ z.mem=v.mem ∧
      (∀ i, i<2 ∨ i=9 ∨ i=17 ∨ 26≤ i → z.reg i=v.reg i) ∧
      ∀ j, 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25 → z.reg j=s.reg j := by
  obtain ⟨u,eu,mu,su,cu⟩ := copy_run P X Y tape v 54 2 7 h9 (by decide) (by decide)
    (fun j hj => by rw [show 54+j=52+(2+j) by omega,back _ (by omega)]; exact h _ (by omega))
  obtain ⟨z,ez,mz,sz,cz⟩ := copy_run P X Y (dropTape tape 7) u 70 18 8
    ((su 9 (by decide)).trans h9) (by decide) (by decide)
    (fun j hj => by rw [su _ (by omega),show 70+j=52+(18+j) by omega,back _ (by omega)]; exact h _ (by omega))
  refine ⟨z,.seq eu ez,mz.trans mu,fun i hi => (sz _ (by omega)).trans (su _ (by omega)),?_⟩
  intro j hj
  rw [←back _ hj]
  rcases hj with hj|hj
  · rw [sz _ (by omega),←show 2+(j-2)=j by omega,cu _ (by omega),show 52+(2+(j-2))=54+(j-2) by omega]
  · rw [←show 18+(j-18)=j by omega,cz _ (by omega),su _ (by omega),
      show 52+(18+(j-18))=70+(j-18) by omega]

def read : List Prim :=
  [.load 10 3,.bin 51 .div 10 0,.bin 52 .rem 10 0,
   .load 10 2,.bin 61 .div 10 0,.bin 62 .rem 10 0]

private theorem heads_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (x y : Cell n) (h0 : s.reg 0=n) (space : n^2≤radix P n)
    (hx : s.mem (s.reg 3)=(indexCell n x).val) (hy : s.mem (s.reg 2)=(indexCell n y).val) :
    ∃ z, Exec P X Y tape (straight read) s 6 z ∧ z.mem=s.mem ∧
      (∀ i, i<2 ∨ i=9 ∨ 40≤ i ∧ (i≤50 ∨ 54≤ i ∧ i≤60 ∨ 63≤ i) → z.reg i=s.reg i) ∧
      z.reg 51=x.1.val ∧ z.reg 52=x.2.val ∧ z.reg 61=y.1.val ∧ z.reg 62=y.2.val := by
  have cap (p : Cell n) := (indexCell n p).isLt.trans_le space
  have fin (j : Fin n) := j.isLt.trans (input_fits P)
  refine ⟨_,straight_exec P X Y read tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [read,calculate,Prim.eval,Data.write,show j≠10 by omega,
      show j≠51 by omega,show j≠52 by omega,show j≠61 by omega,show j≠62 by omega,if_false]
  simp (config := {decide := true}) only [read,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h0,hx,hy,Nat.mod_eq_of_lt (cap _),indexCell_div,indexCell_rem,
    Nat.mod_eq_of_lt (fin _),and_self]

def cmpCmd := Cmd.seq save (.seq (straight read) (.seq bitsCmd restore))

theorem cmp_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : Cfg P a A B) (h : Good P a q A B s)
    (x y : Cell n) (hx : s.mem (s.reg 3)=(indexCell n x).val)
    (hy : s.mem (s.reg 2)=(indexCell n y).val) :
    ∃ t ≤ 1000*ell n+200, ∃ z, Exec P X Y tape cmpCmd s t z ∧ z.mem=s.mem ∧
      (∀ j, j≤9 ∨ 18≤j ∧ j≤25 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j) ∧
      (z.reg 17=0 ↔ trueRank (reals A) (reals B) x < trueRank (reals A) (reals B) y) := by
  obtain ⟨v,ev,mv,sv,bv⟩ := save_run P X Y tape h
  let w := dropTape tape 15
  have hf := cfg.factor
  obtain ⟨u,eu,mu,su,u51,u52,u61,u62⟩ := heads_run P X Y w v x y
    ((sv _ (by decide)).trans h.ok.base.1) (radix_power_lt P n (by omega)).le
    (by rw [mv,sv _ (by decide),hx]) (by rw [mv,sv _ (by decide),hy])
  have oku := h.ok.move (z:=u) (fun j _ => congrFun (mu.trans mv) j)
    (fun j hj => (su _ (by omega)).trans (sv _ (by omega)))
  let w' := dropTape w 6
  obtain ⟨t,ht,r,er,mr,sr,r2⟩ := oku.lcp_query P X Y w' cfg.big hf cfg.small cfg.size cfg.fit
    false x y u51 u52 u61 u62
  have okr := oku.move (z:=r) (fun j _ => congrFun mr j) (fun j hj => sr _ (by omega))
  obtain ⟨k,hk,l,el,ml,sl,ord⟩ := bit_run P X Y (dropTape w' t) cfg okr x y
    ((sr 51 (by decide)).trans u51) ((sr 52 (by decide)).trans u52) r2
  have back (j) (hj : 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25) : l.reg (52+j)=s.reg j :=
    (sl _ (by omega)).trans ((sr _ (by omega)).trans ((su _ (by omega)).trans (bv _ hj)))
  obtain ⟨z,ez,mz,sz,bz⟩ := restore_run P X Y (dropTape w' (t+k)) s l
    h.lim ((sl 9 (by decide)).trans okr.base.2.2) back
  refine ⟨15+(6+((t+k)+15)),by omega,z,.seq ev (.seq eu (.seq (.seq er el) ez)),
    mz.trans (ml.trans (mr.trans (mu.trans mv))),?_,by rw [sz _ (by decide),ord,cfg.lt]⟩
  intro j hj
  by_cases g : 2≤j ∧ j≤8 ∨ 18≤j ∧ j≤25
  · exact bz _ g
  exact (sz _ (by omega)).trans ((sl _ (by omega)).trans
    ((sr _ (by omega)).trans ((su _ (by omega)).trans (sv _ (by omega)))))

end XYSort.RAM.WT.CSort
end

-- Solutions.IndexMerge
section
namespace XYSort.RAM.WT.CSort
open MS MS.MergeStep
def mergeKeyBody : Cmd :=
  .ifLE 4 9 (straight (copyHead 3 5))
    (.ifLE 5 9 (straight (copyHead 2 4))
      (.seq cmpCmd
        (.ifLE 17 9 (straight (copyHead 3 5)) (straight (copyHead 2 4)))))

def mergeKeyCmd : Cmd := .whileLE 1 8 mergeKeyBody

variable {n a b d k l i q : ℕ} {x : Cell n} {xs : List (Cell n)} {s v z : Data}
  {A B : Fin n → ℕ}
def Shifted (s z : Data) (d : ℕ) (p : Cell n) (a b k l : ℕ) : Prop :=
  Keep s z 17 ∧ (∀ i, z.mem i = if i = d then (indexCell n p).val else s.mem i) ∧
    MergeRegs z a b (d+1) k l

private theorem shifted {p : Cell n} (h : Moved s z d p a b k l) : Shifted s z d p a b k l :=
  ⟨fun j hj => h.1 j (by omega),h.2⟩

private theorem split_head (h : Arr s a (x::xs)) :
    s.mem a = (indexCell n x).val ∧ Arr s (a+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  have e := h (i+1) (by simp [hi])
  rw [List.getElem_cons_succ] at e
  simpa only [Nat.add_assoc, Nat.add_comm i 1] using e

private theorem before_compare (hm : v.mem = s.mem)
    (hr : ∀ j, j≤9 ∨ 18≤j ∧ j≤25 ∨ 40≤j ∧ j≤50 ∨ 80≤j → v.reg j = s.reg j)
    (h : Moved v z d x a b k l) : Shifted s z d x a b k l :=
  ⟨fun j hj => (h.1 j (by omega)).trans (hr j (by omega)),
    fun i => by rw [h.2.1,hm],h.2.2⟩

/-- The lengths of the unread suffixes sum to one less than the original
length, and their end addresses stay fixed. -/
private theorem mergeStep (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : Cfg P i A B) (s : Data) (good : Good P i q A B s) (xs ys : List (Cell n)) (a b d : ℕ)
    (pos : 0 < xs.length+ys.length) (space : n^2 ≤ radix P n)
    (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : Arr s a xs) (hy : Arr s b ys) :
    ∃ t ≤ 1000*ell n+212, ∃ z x, ∃ (us vs : List (Cell n)) (a' b' : ℕ),
      Exec P X Y tape mergeKeyBody s t z ∧ Shifted s z d x a' b' us.length vs.length ∧
      xs.merge ys (Charged.sumCmp (reals A) (reals B)) = x :: us.merge vs (Charged.sumCmp (reals A) (reals B)) ∧
      us.length+vs.length+1 = xs.length+ys.length ∧
      Arr s a' us ∧ Arr s b' vs ∧ a ≤ a' ∧ b ≤ b' ∧
      a'+us.length = a+xs.length ∧ b'+vs.length = b+ys.length := by
  have zero := base.2.2
  have rk := regs.2.2.1
  have rl := regs.2.2.2.1
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at pos
    | cons y ys =>
      obtain ⟨my,tail⟩ := split_head hy
      simp only [List.length_cons,List.length_nil] at rk hb
      obtain ⟨z,run,post⟩ := copy_right (a:=a) (b:=b) (d:=d) (k:=0) (l:=ys.length)
        P X Y (dropTape tape 1) s y space (by omega) hd base regs my
      exact ⟨7,by omega,z,y,[],ys,a,b+1,.ifTrue (by omega) run,shifted post,by simp,
        by simp,hx,tail,le_rfl,by omega,rfl,by simp only [List.length_cons]; omega⟩
  | cons x xs =>
    obtain ⟨mx,tailx⟩ := split_head hx
    simp only [List.length_cons] at rk ha
    have left : ¬s.reg 4 ≤ s.reg 9 := by omega
    let w := dropTape (dropTape tape 1) 1
    cases ys with
    | nil =>
      simp only [List.length_nil] at rl
      obtain ⟨z,run,post⟩ := copy_left (a:=a) (b:=b) (d:=d) (k:=xs.length) (l:=0)
        P X Y w s x space (by omega) hd base regs mx
      exact ⟨9,by omega,z,x,xs,[],a+1,b,.ifFalse left (.ifTrue (by omega) run),shifted post,
        by simp,by simp,tailx,hy,by omega,le_rfl,by simp only [List.length_cons]; omega,rfl⟩
    | cons y ys =>
      obtain ⟨my,taily⟩ := split_head hy
      simp only [List.length_cons] at rl hb
      have right : ¬s.reg 5 ≤ s.reg 9 := by omega
      obtain ⟨t,ht,v,compare,mem,reg,order⟩ := cmp_run P X Y w cfg good y x (by rw [regs.2.1,my]) (by rw [regs.1,mx])
      have bv : Base n v :=
        ⟨(reg 0 (by decide)).trans base.1,(reg 1 (by decide)).trans base.2.1,
          (reg 9 (by decide)).trans zero⟩
      have rv : MergeRegs v a b d (xs.length+1) (ys.length+1) := by
        unfold MergeRegs
        rw [reg 2 (by decide),reg 3 (by decide),reg 4 (by decide),reg 5 (by decide),
          reg 6 (by decide),reg 8 (by decide)]
        exact regs
      let w' := dropTape (dropTape w t) 1
      by_cases lt : trueRank (reals A) (reals B) y < trueRank (reals A) (reals B) x
      · obtain ⟨z,run,post⟩ := copy_right P X Y w' v y space (by omega) hd bv rv
          (by rw [mem,my])
        have take : v.reg 17 ≤ v.reg 9 := by rw [order.mpr lt]; exact Nat.zero_le _
        have cmp : ¬Charged.sumCmp (reals A) (reals B) x y = true := by
          rw [Charged.sumCmp_eq]; simp [lt.not_ge]
        refine ⟨1+(1+(t+(1+6))+1)+1,by omega,z,y,x::xs,ys,a,b+1,
          .ifFalse left (.ifFalse right (.seq compare (.ifTrue take run))),
          before_compare mem reg post,?_,?_,hx,taily,le_rfl,by omega,rfl,?_⟩
        · rw [List.merge,if_neg cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      · obtain ⟨z,run,post⟩ := copy_left P X Y w' v x space (by omega) hd bv rv
          (by rw [mem,mx])
        have take : ¬v.reg 17 ≤ v.reg 9 := by
          have ne := mt order.mp lt
          rw [bv.2.2]
          omega
        have cmp : Charged.sumCmp (reals A) (reals B) x y = true := by
          rw [Charged.sumCmp_eq]; simp [le_of_not_gt lt]
        refine ⟨1+(1+(t+(1+6+1))+1)+1,by omega,z,x,xs,y::ys,a+1,b,
          .ifFalse left (.ifFalse right (.seq compare (.ifFalse take run))),
          before_compare mem reg post,?_,?_,tailx,hy,by omega,le_rfl,?_,rfl⟩
        · rw [List.merge,if_pos cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

private theorem after_head (h : Arr s a xs)
    (mem : ∀ i, z.mem i = if i = d then (indexCell n x).val else s.mem i)
    (sep : a + xs.length ≤ d ∨ d < a) : Arr z a xs := by
  intro i hi
  rw [mem,if_neg (by omega)]
  exact h _ hi

private theorem prepend_head (h : Arr z (d+1) xs) (f : Frame s z (d+1) k)
    (head : s.mem d = (indexCell n x).val) : Arr z d (x::xs) := by
  intro i hi
  cases i with
  | zero => exact (f d (.inl (by omega))).trans head
  | succ i =>
    rw [List.getElem_cons_succ,show d+i.succ = d+1+i by omega]
    exact h _ (by simpa using hi)

theorem merge_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (cfg : Cfg P i A B) (s : Data) (xs ys : List (Cell n)) (a b d : ℕ)
    (below : nextFree n i ≤ d) (good : Good P i q A B s)
    (space : n^2 ≤ radix P n) (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (sepA : Apart a xs.length d (xs.length+ys.length))
    (sepB : Apart b ys.length d (xs.length+ys.length))
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : Arr s a xs) (hy : Arr s b ys) :
    ∃ t ≤ (1000*ell n+214)*(xs.length+ys.length)+2, ∃ z,
      Exec P X Y tape mergeKeyCmd s t z ∧
      Keep s z 17 ∧ Frame s z d (xs.length+ys.length) ∧
      Arr z d (xs.merge ys (Charged.sumCmp (reals A) (reals B))) := by
  generalize et : xs.length + ys.length = r
  induction r generalizing tape s xs ys a b d with
  | zero =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    have nilX : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have nilY : ys = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨2,by omega,s,.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,?_⟩
    simp [nilX,nilY,Arr]
  | succ r ih =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    obtain ⟨t,cost,v,x,us,vs,a',b',step,⟨stable,mem,regs'⟩,eq,len,hu,hv,pa,pb,ea,eb⟩ :=
      mergeStep P X Y (dropTape tape 1) cfg s good xs ys a b d (by omega)
        space ha hb hd base regs hx hy
    have bv : Base n v :=
      ⟨(stable 0 (by decide)).trans base.1,(stable 1 (by decide)).trans one,
        (stable 9 (by decide)).trans base.2.2⟩
    unfold Apart at sepA sepB
    have vu := after_head hu mem (by omega)
    have vv := after_head hv mem (by omega)
    have vg := good.move step (fun j hj => by rw [mem,if_neg (by omega)])
      (fun j hj => stable j (by omega))
    obtain ⟨j,jcost,z,loop,keep,frame,output⟩ :=
      ih (dropTape tape (1+t+1)) v us vs a' b' (d+1) (by omega) vg (by omega) (by omega)
        (by omega) (by unfold Apart; omega) (by unfold Apart; omega)
        bv regs' vu vv (by omega)
    refine ⟨1+t+1+j,by rw [Nat.mul_succ]; omega,z,.whileTrue (by omega) step loop,?_,?_,?_⟩
    · exact fun i hi => (keep i hi).trans (stable i hi)
    · intro i hi
      rw [frame i (by omega),mem,if_neg (by omega)]
    · rw [eq]
      exact prepend_head output frame (by rw [mem,if_pos rfl])

end XYSort.RAM.WT.CSort
end

-- Solutions.IndexSort
section
namespace XYSort.RAM.WT.CSort
open MS
variable {n root q : ℕ} {A B : Fin n → ℕ}
  {s z : Data} {a d k : ℕ} {xs ys : List (Cell n)}
private theorem split_arr (h : Arr s a (xs ++ ys)) :
    Arr s a xs ∧ Arr s (a+xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at hh
  · intro i hi
    have hh := h (xs.length+i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using hh

private theorem join_arr (hx : Arr s a xs) (hy : Arr s (a+xs.length) ys) :
    Arr s a (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    rw [show a+i = a+xs.length+(i-xs.length) by omega]
    exact hy _ (by omega)

private theorem frame_arr (h : Arr s a xs) (fr : Frame s z d k)
    (sep : Apart a xs.length d k) : Arr z a xs := by
  unfold Apart at sep
  intro i hi
  rw [fr _ (by omega)]
  exact h i hi

def passKey := passCmd setupCmd mergeKeyCmd

def sortKey : Cmd := .whileLE 25 24 (doubleSweep passKey)

variable (P : Program) (X Y : Fin n → ℝ)
theorem pass_run (cfg : Cfg P root A B) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs : List (Cell n)) (a d w : ℕ) (below : nextFree n root ≤ d)
    (good : Good P root q A B s)
    (hn : n^2 ≤ radix P n) (ha : a+xs.length < radix P n) (hd : d+xs.length < radix P n)
    (sep : Apart a xs.length d xs.length) (hw : 0<w) (hwr : w<radix P n)
    (hb : Base n s) (hr : PassRegs s a d xs.length w) (hx : Arr s a xs)
    (hrun : Runs (reals A) (reals B) w xs) :
    ∃ t ≤ (1000*ell n+248)*xs.length+2, ∃ z ys, Exec P X Y tape passKey s t z ∧
      Keep s z 21 ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧
      Runs (reals A) (reals B) (2*w) ys := by
  induction xs using (measure (fun v : List (Cell n) => v.length)).wf.induction
      generalizing tape s a d with
  | h xs ih =>
    have one := hb.2.1
    have rem := hr.2.2.1
    by_cases empty : xs = []
    · subst xs
      simp only [List.length_nil] at rem
      exact ⟨2,by simp,s,[],.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,
        by simp [Arr],List.Perm.refl _,fun i => by simp [Sorted]⟩
    have pos := List.length_pos_iff.mpr empty
    let L := xs.take w
    let R := (xs.drop w).take w
    let T := (xs.drop w).drop w
    let K := L.length + R.length
    have llen : L.length = min w xs.length := List.length_take
    have rlen : R.length = min w (xs.length-L.length) := by
      simp only [R,List.length_take,List.length_drop,llen]
      omega
    have lengths : K + T.length = xs.length := by
      simp only [K,T,List.length_drop,llen,rlen]
      omega
    have nonempty : 0 < K := by unfold K; omega
    have shorter : T.length < xs.length := by omega
    obtain ⟨i,ic,u,init,um,us,ur,up⟩ :=
      setup_correct P X Y (dropTape tape 1) s a d xs.length w pos ha hd hw hwr hb hr
    rw [← llen,← rlen] at ur up
    have ug := good.move init (fun j _ => congrFun um j) (fun j hj => us _ (by omega))
    have ub := ug.ok.base
    have ux : Arr u a xs := by intro j hj; rw [um]; exact hx j hj
    have hL : Arr u a (L ++ xs.drop w) := by simpa only [L,List.take_append_drop] using ux
    obtain ⟨left,rest⟩ := split_arr hL
    have hR : Arr u (a+L.length) (R ++ T) := by
      simpa only [R,T,List.take_append_drop] using rest
    obtain ⟨right,tail⟩ := split_arr hR
    unfold Apart at sep
    have split : L.length + R.length = K := rfl
    obtain ⟨j,jc,v,run,vs,vf,vx⟩ :=
      merge_run P X Y (dropTape (dropTape tape 1) i) cfg u L R a (a+L.length) d below ug hn
        (by omega) (by omega) (by omega) (by unfold Apart; omega)
        (by unfold Apart; omega) ub ur left right
    have vg := ug.move run (fun j hj => vf j (by omega)) (fun j hj => vs _ (by omega))
    have vb := vg.ok.base
    have vp : PassRegs v (a+K) (d+K) T.length w := by
      unfold PassRegs at up ⊢
      rw [vs 18 (by omega),vs 19 (by omega),vs 20 (by omega),vs 21 (by omega)]
      omega
    have vt : Arr v (a+K) T := by
      rw [Nat.add_assoc] at tail
      exact frame_arr tail vf (by unfold Apart; omega)
    obtain ⟨k,kc,z,ys,loop,zs,zf,zx,zp,zr⟩ :=
      ih T shorter (dropTape tape (1+(i+j)+1)) v (a+K) (d+K) (by omega) vg
        (by omega) (by omega) (by unfold Apart; omega) vb vp vt hrun.tail
    have sum : (1000*ell n+248)*xs.length =
        (1000*ell n+214)*(L.length+R.length)+34*K+(1000*ell n+248)*T.length := by
      rw [←lengths,←split]; ring
    refine ⟨1+(i+j)+1+k,by omega,z,L.merge R (Charged.sumCmp (reals A) (reals B)) ++ ys,
      .whileTrue (by omega) (.seq init run) loop,?_,?_,?_,hrun.cons_merge hw zp zr⟩
    · intro x hx'
      exact (zs x hx').trans ((vs x (by omega)).trans (us x (by omega)))
    · intro x hx'
      rw [zf x (by omega),vf x (by omega),um]
    · apply join_arr
      · exact frame_arr vx zf (by unfold Apart; rw [List.length_merge]; omega)
      · rw [List.length_merge]
        exact zx

private theorem roundPrep_spec (tape : ℕ → Fin (radix P n)) (s : Data)
    (i j : ℕ) (_hi : 21 < i) (hj : 21 < j) (h : Base n s)
    (a d l w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = l) (hw : s.reg 25 = w)
    (sa : a+l < radix P n) (sd : d+l < radix P n) (sw : 2*w < radix P n) :
    ∃ z, Exec P X Y tape (straight (roundPrep i j)) s 4 z ∧ z.mem = s.mem ∧
        Stable s z 21 ∧ PassRegs z a d l w := by
  have ha' : a < radix P n := by omega
  have hd' : d < radix P n := by omega
  have hl' : l < radix P n := by omega
  have hw' : w < radix P n := by omega
  refine ⟨_,straight_exec P X Y (roundPrep i j) tape s,rfl,?_,?_⟩
  · intro k hk
    simp [roundPrep,calculate,Prim.eval,Data.write,show k ≠ 18 by omega,
      show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega]
  · simp [PassRegs,roundPrep,calculate,Prim.eval,Data.write,Op.eval,show j ≠ 18 by omega,
      h.2.2,ha,hd,hl,hw,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hd',
      Nat.mod_eq_of_lt hl',Nat.mod_eq_of_lt hw']

private theorem exec_sweep (cfg : Cfg P root A B) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (i j : ℕ) (hi : 21 < i) (hj : 21 < j)
    (a d w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = xs.length) (hw : s.reg 25 = w)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 2*w < radix P n) (apart : Apart a xs.length d xs.length)
    (below : nextFree n root ≤ d) (good : Good P root q A B s)
    (pw : 0 < w) (h : Base n s) (arr : Arr s a xs) (runs : Runs (reals A) (reals B) w xs) :
    ∃ t ≤ (1000*ell n+248)*xs.length+7, ∃ z ys, Exec P X Y tape (sweep passKey i j) s t z ∧
      (∀ r, (r < 2 ∨ r = 9 ∨ 21 < r ∧ r≤25 ∨ 40≤r ∧ r≤50 ∨ 80≤r) → r ≠ 25 → z.reg r = s.reg r) ∧
      z.reg 25 = 2*w ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧ Runs (reals A) (reals B) (2*w) ys := by
  obtain ⟨u,pre,mem,stable,regs⟩ := roundPrep_spec P X Y tape s i j hi hj h a d _ w ha hd hl hw sa sd sw
  have keep : Base n u := ⟨(stable _ (by decide)).trans h.1,
    (stable _ (by decide)).trans h.2.1,(stable _ (by decide)).trans h.2.2⟩
  have input : Arr u a xs := fun r hr => by rw [mem]; exact arr r hr
  have ug := good.move pre (fun i _ => congrFun mem i) (fun i hi => stable _ (by omega))
  obtain ⟨t,ht,z,ys,exec,st,fr,output,perm,next⟩ :=
    pass_run P X Y cfg (dropTape tape 4) u xs a d w below ug space sa sd apart pw (by omega) keep regs input runs
  have endw : z.reg 25 = w := (st _ (by decide)).trans ((stable _ (by decide)).trans hw)
  refine ⟨4+(t+1),by omega,_,ys,.seq pre (.seq exec (.prim _)),?_,?_,?_,output,perm,next⟩
  · intro r hr ne
    simp [Prim.eval,Data.write,ne,st r hr,stable r (by omega)]
  · simp [Prim.eval,Data.write,Op.eval,endw,← two_mul,Nat.mod_eq_of_lt sw]
  · intro r hr
    exact (fr r hr).trans (congrFun mem r)

theorem double_run (cfg : Cfg P root A B) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*w < radix P n) (apart : Apart a xs.length d xs.length)
    (low : nextFree n root ≤ a) (below : nextFree n root ≤ d) (good : Good P root q A B s)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs (reals A) (reals B) w xs) :
    ∃ t ≤ 2*((1000*ell n+248)*xs.length)+14, ∃ z ys, Exec P X Y tape (doubleSweep passKey) s t z ∧
      Keep s z 25 ∧ RoundRegs z a d xs.length (4*w) ∧ Outside s z a d xs.length ∧
      Arr z a ys ∧ ys.Perm xs ∧ Runs (reals A) (reals B) (4*w) ys := by
  obtain ⟨ha,hd,hl,hw⟩ := reg
  obtain ⟨t,ht,u,ys,e,st,uw,frame,out,perm,next⟩ :=
    exec_sweep P X Y cfg tape s xs 22 23 (by decide) (by decide) a d w ha hd hl hw
      space sa sd (by omega) apart below good pw h arr runs
  have ug := good.move e (fun i hi => frame i (by omega)) (fun j hj => st _ (by omega) (by omega))
  have base : Base n u := ⟨(st _ (by decide) (by decide)).trans h.1,
    (st _ (by decide) (by decide)).trans h.2.1,(st _ (by decide) (by decide)).trans h.2.2⟩
  have len := perm.length_eq
  obtain ⟨k,hk,z,vs,e',st',zw,frame',out',perm',next'⟩ :=
    exec_sweep P X Y cfg (dropTape tape t) u ys 23 22 (by decide) (by decide) d a (2*w)
      ((st _ (by decide) (by decide)).trans hd) ((st _ (by decide) (by decide)).trans ha)
      ((st _ (by decide) (by decide)).trans (hl.trans len.symm)) uw space
      (by omega) (by omega) (by omega) (by unfold Apart at *; omega) low ug (by omega) base out next
  rw [len] at frame' hk
  rw [show 2*(2*w) = 4*w by omega] at zw next'
  have same : ∀ r, (r < 2 ∨ r = 9 ∨ 21 < r ∧ r≤25 ∨ 40≤r ∧ r≤50 ∨ 80≤r) → r ≠ 25 → z.reg r = s.reg r :=
    fun r hr ne => (st' r hr ne).trans (st r hr ne)
  exact ⟨t+k,by omega,z,vs,.seq e e',fun r hr => same r (by omega) (by omega),
    ⟨(same _ (by decide) (by decide)).trans ha,(same _ (by decide) (by decide)).trans hd,
      (same _ (by decide) (by decide)).trans hl,zw⟩,
    fun i ia id => (frame' i ia).trans (frame i id),out',perm'.trans perm,next'⟩

private theorem sort_aux (cfg : Cfg P root A B) (k : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (low : nextFree n root ≤ a) (below : nextFree n root ≤ d) (good : Good P root q A B s)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs (reals A) (reals B) w xs) (remaining : xs.length < 2^k*w) :
    ∃ t ≤ (2*((1000*ell n+248)*xs.length)+16)*k+2, ∃ z ys, Exec P X Y tape sortKey s t z ∧
      Keep s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted (reals A) (reals B) ys := by
  induction k generalizing w s xs tape with
  | zero =>
    rw [pow_zero,one_mul] at remaining
    have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; omega
    exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
      arr,.refl _,runs.sorted remaining.le⟩
  | succ k ih =>
    by_cases more : w ≤ xs.length
    · have go : s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      obtain ⟨t,ht,u,ys,e,st,r,fr,out,perm,next⟩ := double_run P X Y cfg (dropTape tape 1)
        s xs a d w space sa sd (by omega) apart low below good pw h reg arr runs
      have len := perm.length_eq
      have ug := good.move e (fun i hi => fr i (by omega) (by omega)) (fun j hj => st _ (by omega))
      have base : Base n u := ⟨(st _ (by decide)).trans h.1,
        (st _ (by decide)).trans h.2.1,(st _ (by decide)).trans h.2.2⟩
      have rem : ys.length < 2^k*(4*w) := by
        rw [len]
        rw [pow_succ,Nat.mul_assoc] at remaining
        exact remaining.trans_le (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨v,hv,z,zs,exec,stable,frame,f,prm,done⟩ :=
        ih (dropTape tape (1+t+1)) u ys (4*w) (by rwa [len]) (by rwa [len]) 
          ug (by rwa [len]) (by rwa [len]) (by omega) base (by rwa [len]) out next rem
      rw [len] at frame hv
      refine ⟨1+t+1+v,?_,z,zs,.whileTrue go e exec,fun i hi => (stable i hi).trans (st i hi),
        fun i ia id => (frame i ia id).trans (fr i ia id),f,prm.trans perm,done⟩
      rw [Nat.mul_succ]
      omega
    · have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
        arr,.refl _,runs.sorted (by omega)⟩

theorem sort_run (cfg : Cfg P root A B) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (low : nextFree n root ≤ a) (below : nextFree n root ≤ d) (good : Good P root q A B s)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (h : Base n s) (reg : RoundRegs s a d xs.length 1)
    (arr : Arr s a xs) :
    ∃ t ≤ (2*((1000*ell n+248)*xs.length)+16)*(Nat.log 2 xs.length+1)+2, ∃ z ys, Exec P X Y tape sortKey s t z ∧
      Keep s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted (reals A) (reals B) ys := by
  exact sort_aux P X Y cfg _ tape s xs a d 1 space sa sd low below good sw apart (by decide) h reg arr
    (Runs.one _ _ _) (by rw [mul_one]; exact Nat.lt_pow_succ_log_self (by decide) _)

end XYSort.RAM.WT.CSort
end

-- Solutions.RangeCover
section
namespace XYSort.Trie
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {f : V → ℕ} {D x s r : ℕ} {y : V}
private theorem extend_lt {t a b : ℕ} (hst : s ≤ t) (ht : t ≤ D)
    (lt : prefixBits D s a < prefixBits D s b) :
    prefixBits D t a < prefixBits D t b := by
  have hab : a ≤ b := le_of_not_ge fun h => lt.not_ge (prefixBits_mono D s h)
  exact lt_of_le_of_ne (prefixBits_mono D t hab) fun eq =>
    lt.ne (prefixBits_shorten hst ht eq)

/-- On a compressed edge the interval of samples does not change. -/
theorem constant_edge (bound : ∀ i ∈ S, f i < 2^D) (hy : y ∈ S)
    (hr : r ∈ nodes (S.image f) D (f y))
    (edge : ((s,prefixBits D s x),r) ∈ edgeRecords (S.image f) D (f y) r)
    (i : V) (hi : i ∈ S) :
    prefixBits D s (f i) = prefixBits D s x ↔
    prefixBits D r (f i) = prefixBits D r (f y) := by
  obtain ⟨_,matched,starts⟩ := edge_mem.mp edge
  obtain ⟨le,least⟩ := edge_least starts
  have top := node_bound hr
  constructor
  · intro eq
    have h := le_lcp (le.trans top) (matched.symm.trans eq.symm)
    have node : lcp D (f y) (f i) ∈ nodes (S.image f) D (f y) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_image_of_mem _ hi)))
    exact (prefixBits_shorten (least _ node h) (lcp_le _ _ _) (lcp_eq (bound _ hy) (bound _ hi))).symm
  · exact fun eq => (prefixBits_shorten le top eq).trans matched.symm

theorem mismatch_cover (bound : ∀ i ∈ S, f i < 2^D) (hy : y ∈ S)
    (hr : r ∈ nodes (S.image f) D (f y))
    (edge : ((s,prefixBits D s x),r) ∈ edgeRecords (S.image f) D (f y) r)
    (hne : prefixBits D r x ≠ prefixBits D r (f y)) :
    prefixCandidates S f D (min D (r+1)) x ⊆ prefixCandidates S f D r (f y) := by
  let t := min D (r+1)
  obtain ⟨_,matched,starts⟩ := edge_mem.mp edge
  have sr := (edge_least starts).1
  have rd := node_bound hr
  have rt : r ≤ t := le_min rd (Nat.le_succ _)
  have td : t ≤ D := min_le_left _ _
  have const := constant_edge bound hy hr edge
  have below (i : V) (hi : i ∈ S) (lt : prefixBits D r (f i) < prefixBits D r (f y)) :
      prefixBits D t (f i) < prefixBits D t x := by
    apply extend_lt (sr.trans rt) td
    rcases lt_trichotomy (prefixBits D s (f i)) (prefixBits D s x) with h|h|h
    · exact h
    · exact (lt.ne ((const i hi).mp h)).elim
    · exact (lt.asymm (extend_lt sr rd (matched ▸ h))).elim
  have above (i : V) (hi : i ∈ S) (lt : prefixBits D r (f y) < prefixBits D r (f i)) :
      prefixBits D t x < prefixBits D t (f i) := by
    apply extend_lt (sr.trans rt) td
    rcases lt_trichotomy (prefixBits D s (f i)) (prefixBits D s x) with h|h|h
    · exact (lt.asymm (extend_lt sr rd (matched ▸ h))).elim
    · exact (lt.ne ((const i hi).mp h).symm).elim
    · exact h
  have miss (i : V) (hi : i ∈ S) (eq : prefixBits D t (f i) = prefixBits D t x) : False :=
    hne ((prefixBits_shorten rt td eq).symm.trans
      ((const i hi).mp (prefixBits_shorten (sr.trans rt) td eq)))
  intro i hi
  change i ∈ prefixCandidates S f D t x at hi
  simp only [prefixCandidates,firstBy,lastBy,prefixRange,mem_union,mem_filter] at hi ⊢
  rcases hi with ((⟨⟨h,e⟩,_⟩|⟨⟨h,e⟩,_⟩)|(⟨⟨h,lo⟩,mx⟩|⟨⟨h,up⟩,mn⟩))
  · exact (miss i h e).elim
  · exact (miss i h e).elim
  · rcases lt_trichotomy (prefixBits D r (f i)) (prefixBits D r (f y)) with lt|eq|gt
    · exact .inr (.inl ⟨⟨h,lt⟩,fun j hj => mx j ⟨hj.1,below _ hj.1 hj.2⟩⟩)
    · have side : prefixBits D r (f y) < prefixBits D r x := by
        rcases lt_or_gt_of_ne hne with lt|gt
        · rw [← eq] at lt
          exact (lo.asymm (extend_lt rt td lt)).elim
        · exact gt
      refine .inl (.inr ⟨⟨h,eq⟩,fun j hj => mx j ⟨hj.1,extend_lt rt td ?_⟩⟩)
      exact hj.2.trans_lt side
    · exact (lo.asymm (above i h gt)).elim
  · rcases lt_trichotomy (prefixBits D r (f i)) (prefixBits D r (f y)) with lt|eq|gt
    · exact (up.asymm (below i h lt)).elim
    · have side : prefixBits D r x < prefixBits D r (f y) := by
        rcases lt_or_gt_of_ne hne with lt|gt
        · exact lt
        · rw [← eq] at gt
          exact (up.asymm (extend_lt rt td gt)).elim
      refine .inl (.inl ⟨⟨h,eq⟩,fun j hj => mn j ⟨hj.1,extend_lt rt td ?_⟩⟩)
      exact side.trans_eq hj.2.symm
    · exact .inr (.inr ⟨⟨h,gt⟩,fun j hj => mn j ⟨hj.1,above _ hj.1 hj.2⟩⟩)

def packetCode (D r y x : ℕ) :=
  if r < D ∧ prefixBits D r x = prefixBits D r y then prefixBits D (r+1) x % 2 else 2

theorem packetCode_bound (D r y x : ℕ) : packetCode D r y x < 3 := by
  unfold packetCode
  split
  · omega
  · decide

private theorem congr_candidates {a b t : ℕ} (eq : prefixBits D t a = prefixBits D t b) :
    prefixCandidates S f D t a = prefixCandidates S f D t b := by
  unfold prefixCandidates prefixRange
  rw [eq]

theorem packet_match (hr : r ≤ D) (hh : prefixBits D r x = prefixBits D r (f y)) :
    prefixCandidates S f D (min D (r+1)) x =
      packet S f D r (f y) (packetCode D r (f y) x) := by
  rcases hr.eq_or_lt with e|lt
  · subst r
    simp only [packetCode,lt_self_iff_false,false_and,if_false,packet,packetDepth,packetKey,if_true,
      min_eq_left (Nat.le_succ _)]
    exact congr_candidates hh
  · have k := Nat.mod_lt (prefixBits D (r+1) x) (by decide : 0 < 2)
    simp only [packetCode,if_pos (And.intro lt hh),packet,packetDepth,packetKey,if_neg k.ne,
      min_eq_right (show r+1 ≤ D from lt)]
    apply congr_candidates
    have digit : prefixBits D (r+1) x / 2 = prefixBits D r x := by
      unfold prefixBits
      rw [Nat.div_div_eq_div_mul,← Nat.pow_succ,show (D-(r+1)).succ = D-r by omega]
    rw [← hh,← digit,Nat.div_add_mod]
    exact (Nat.mul_div_cancel _ (Nat.two_pow_pos _)).symm

theorem packet_cover (bound : ∀ i ∈ S, f i < 2^D) (hy : y ∈ S)
    (hr : r ∈ nodes (S.image f) D (f y))
    (edge : ((s,prefixBits D s x),r) ∈ edgeRecords (S.image f) D (f y) r) :
    prefixCandidates S f D (min D (r+1)) x ⊆
      packet S f D r (f y) (packetCode D r (f y) x) := by
  by_cases h : prefixBits D r x = prefixBits D r (f y)
  · exact (packet_match (node_bound hr) h).subset
  · simpa only [packetCode,h,and_false,if_false,packet,packetDepth,packetKey,if_true]
      using mismatch_cover bound hy hr edge h

theorem ask_witness (h : ask (S.image f) D x s = some r) :
    ∃ y ∈ S, r ∈ nodes (S.image f) D (f y) ∧
      ((s,prefixBits D s x),r) ∈ edgeRecords (S.image f) D (f y) r := by
  have mem : ((s,prefixBits D s x),r) ∈ dictionary (S.image f) D := by
    unfold ask read at h
    dsimp only at h
    split at h
    next hp =>
      let R := (dictionary (S.image f) D).filter fun e => e.1 = (s,prefixBits D s x)
      obtain ⟨⟨a,b⟩,ha,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (hp.image _))
      obtain ⟨mem,ea⟩ := mem_filter.mp ha
      change a = (s,prefixBits D s x) at ea
      have eb : b = r := eq.trans (Option.some.inj h)
      rwa [ea,eb] at mem
    next => contradiction
  obtain ⟨v,hv,node,eq,starts⟩ := mem_dictionary.mp mem
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact ⟨y,hy,node,edge_mem.mpr ⟨rfl,eq,starts⟩⟩

end XYSort.Trie
end

-- Solutions.SearchStep
section
namespace XYSort.RAM.WT
open MS
def branch (l r stop : ℕ) :=
  if l=0 then 0 else if stop<l then 2 else if r=0 then 1 else 2

def depth (l r stop : ℕ) :=
  if l=0 then 0 else if stop<l then l-1 else if r=0 then l-1 else r-1

def chooseStep : Cmd :=
  .ifLE 55 9 (straight [.const 3 0,.const 4 0])
    (.ifLE 55 56
      (.ifLE 2 9 (straight [.const 3 1,.bin 4 .sub 55 1])
        (straight [.const 3 2,.bin 4 .sub 2 1]))
      (straight [.const 3 2,.bin 4 .sub 55 1]))

def keepDepth : Cmd := .ifLE 57 4 (.bin 57 .add 4 9) .skip

def descend : List Prim :=
  [.const 5 3,.bin 58 .mul 5 58,.bin 58 .add 58 1,.bin 58 .add 58 3]

def stepCmd : Cmd := .seq chooseStep (.seq keepDepth (straight descend))

theorem step_safe : ClockSafe stepCmd := by unfold ClockSafe; decide +kernel

theorem step_det : ClockDeterministic stepCmd := by unfold ClockDeterministic; decide +kernel

private theorem pred_word {B j : ℕ} (hj : 0 < j) (lt : j < B) :
    (j+B-1) % B = j-1 := by
  rw [show j+B-1 = B+(j-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem choose_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (l r stop : ℕ)
    (hsmall : 3 < radix P n) (hl : l < radix P n) (hr : r < radix P n)
    (base : MS.Base n s) (lreg : s.reg 55 = l) (rreg : s.reg 2 = r) (breg : s.reg 56 = stop) :
    ∃ u ≤ 7, ∃ z, Exec P X Y tape chooseStep s u z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 3 → j ≠ 4 → z.reg j = s.reg j) ∧
      z.reg 3 = branch l r stop ∧ z.reg 4 = depth l r stop := by
  have zero := base.2.2
  have one : 1 < radix P n := by omega
  have two : 2 < radix P n := by omega
  by_cases h : l = 0
  · refine ⟨3,by decide,_,.ifTrue (by omega)
      (straight_exec P X Y _ _ s),rfl,?_,?_⟩
    · intro j hj hk
      simp only [calculate,Prim.eval,Data.write,hj,hk,if_false]
    · simp [branch,depth,h,calculate,Prim.eval,Data.write]
  have subl := pred_word (show 0 < l by omega) hl
  by_cases gt : stop < l
  · refine ⟨6,by decide,_,.ifFalse (by omega) (.ifFalse (by omega)
      (straight_exec P X Y _ _ s)),rfl,?_,?_⟩
    · intro j hj hk
      simp only [calculate,Prim.eval,Data.write,hj,hk,if_false]
    · simp (config := {decide := true}) only [branch,depth,if_neg h,if_pos gt,
        calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,lreg,base.2.1,
        Nat.mod_eq_of_lt two,subl,and_self]
  by_cases b : r = 0
  · refine ⟨6,by decide,_,.ifFalse (by omega) (.ifTrue (by omega) (.ifTrue (by omega)
      (straight_exec P X Y _ _ s))),rfl,?_,?_⟩
    · intro j hj hk
      simp only [calculate,Prim.eval,Data.write,hj,hk,if_false]
    · simp (config := {decide := true}) only [branch,depth,if_neg h,if_neg gt,if_pos b,
        calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,lreg,base.2.1,
        Nat.mod_eq_of_lt one,subl,and_self]
  · have subr := pred_word (show 0 < r by omega) hr
    refine ⟨7,by decide,_,.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega)
      (straight_exec P X Y _ _ s))),rfl,?_,?_⟩
    · intro j hj hk
      simp only [calculate,Prim.eval,Data.write,hj,hk,if_false]
    · simp (config := {decide := true}) only [branch,depth,if_neg h,if_neg gt,if_neg b,
        calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,rreg,base.2.1,
        Nat.mod_eq_of_lt two,subr,and_self]

private theorem keep_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (prev d : ℕ)
    (h : d < radix P n) (zero : s.reg 9 = 0) (preg : s.reg 57 = prev) (dreg : s.reg 4 = d) :
    ∃ z, Exec P X Y tape keepDepth s 2 z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 57 → z.reg j = s.reg j) ∧ z.reg 57 = max prev d := by
  by_cases le : prev ≤ d
  · refine ⟨_,.ifTrue (by omega) (.prim (.bin 57 .add 4 9)),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,hj,if_false]
    · simp [Prim.eval,Data.write,Op.eval,dreg,zero,Nat.mod_eq_of_lt h,max_eq_right le]
  · exact ⟨s,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,
      by rw [max_eq_left (by omega : d ≤ prev),preg]⟩

theorem step_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (l r stop prev node : ℕ)
    (hsmall : 3*node+3 < radix P n) (hl : l < radix P n) (hr : r < radix P n)
    (base : MS.Base n s) (lreg : s.reg 55 = l) (rreg : s.reg 2 = r)
    (breg : s.reg 56 = stop) (preg : s.reg 57 = prev) (ireg : s.reg 58 = node) :
    ∃ u ≤ 50, ∃ z, Exec P X Y tape stepCmd s u z ∧ z.mem = s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 37<j ∧ j≠57 ∧ j≠58 → z.reg j = s.reg j) ∧
      z.reg 57 = max prev (depth l r stop) ∧ z.reg 58 = 3*node+1+branch l r stop := by
  have three : 3 < radix P n := by omega
  have bd : depth l r stop < radix P n := by unfold depth; split_ifs <;> omega
  have bb : branch l r stop ≤ 2 := by unfold branch; split_ifs <;> omega
  obtain ⟨u,hu,b,sel,mb,kb,b3,b4⟩ :=
    choose_correct P X Y tape s l r stop three hl hr base lreg rreg breg
  obtain ⟨c,set,mc,kc,c57⟩ := keep_correct P X Y (dropTape tape u) b prev _ bd
    ((kb 9 (by decide) (by decide)).trans base.2.2)
    ((kb 57 (by decide) (by decide)).trans preg) b4
  refine ⟨u+(2+4),by omega,_,.seq sel (.seq set
    (straight_exec P X Y descend (dropTape (dropTape tape u) 2) c)),mc.trans mb,?_,c57,?_⟩
  · intro j hj
    simp only [descend,calculate,Prim.eval,Data.write,show j ≠ 5 by omega,
      show j ≠ 58 by omega,if_false,kc j (by omega),kb j (by omega) (by omega)]
  · have c1 := (kc 1 (by decide)).trans ((kb 1 (by decide) (by decide)).trans base.2.1)
    have c3 := (kc 3 (by decide)).trans b3
    have c58 := (kc 58 (by decide)).trans ((kb 58 (by decide) (by decide)).trans ireg)
    simp (config := {decide := true}) only [descend,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,c1,c3,c58,Nat.mod_eq_of_lt three,
      Nat.mod_eq_of_lt (show 3*node < radix P n by omega),
      Nat.mod_eq_of_lt (show 3*node+1 < radix P n by omega),
      Nat.mod_eq_of_lt (show 3*node+1+branch l r stop < radix P n by omega)]

end XYSort.RAM.WT
end

-- Solutions.PlanInterface
section
namespace XYSort.RAM.WT
open MS
/-- The non-scratch registers common to all probes in one search. -/
def Fixed (s v : Data) :=
  v.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤52 ∨ j=54 ∨ 59≤j → v.reg j=s.reg j

end XYSort.RAM.WT
end

-- Solutions.PlanRead
section
namespace XYSort.RAM.WT
def planReadOps : List Prim :=
  [.bin 3 .add 58 58, .bin 3 .add 59 3, .load 53 3, .bin 3 .add 3 1, .load 56 3]

def planReadCmd : Cmd := straight planReadOps

def planNextOps : List Prim := [.bin 55 .add 2 9, .bin 53 .add 56 9]

def planNextCmd : Cmd := straight planNextOps

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem planRead_correct (a node left stop : ℕ) (hsmall : a+2*node+1 < radix P n)
    (hl : left < radix P n) (hr : stop < radix P n) (base : MS.Base n s)
    (ireg : s.reg 58 = node) (areg : s.reg 59 = a) (m1 : s.mem (a+2*node) = left)
    (m2 : s.mem (a+2*node+1) = stop) :
    ∃ u ≤ 10, ∃ z, Exec P X Y tape planReadCmd s u z ∧ z.mem = s.mem ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 37 < j ∧ j ≠ 53 ∧ j ≠ 56 → z.reg j = s.reg j) ∧
      z.reg 53 = left ∧ z.reg 56 = stop := by
  have f1 : 2*node < radix P n := by omega
  have f2 : a+2*node < radix P n := by omega
  refine ⟨5,by decide,_,straight_exec P X Y planReadOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [planReadOps,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 53 by omega,show j ≠ 56 by omega,if_false]
  · simp (config := {decide := true}) only [planReadOps,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,ireg,areg,base.2.1,← two_mul node,Nat.mod_eq_of_lt f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt hsmall,m1,m2,Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hr,and_self]

theorem planNext_correct (l stop : ℕ) (hl : l < radix P n) (hs : stop < radix P n)
    (base : MS.Base n s) (rl : s.reg 2 = l) (rs : s.reg 56 = stop) :
    ∃ u ≤ 10, ∃ z, Exec P X Y tape planNextCmd s u z ∧ z.mem = s.mem ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 37 < j ∧ j ≠ 53 ∧ j ≠ 55 → z.reg j = s.reg j) ∧
      z.reg 53 = stop ∧ z.reg 55 = l := by
  refine ⟨2,by decide,_,straight_exec P X Y planNextOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [planNextOps,calculate,Prim.eval,Data.write,show j ≠ 53 by omega,
      show j ≠ 55 by omega,if_false]
  · simp (config := {decide := true}) only [planNextOps,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,rl,rs,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hs,and_self]

theorem planRead_safe : ClockSafe planReadCmd := by rfl

theorem planRead_det : ClockDeterministic planReadCmd := by rfl

theorem planNext_safe : ClockSafe planNextCmd := by rfl

theorem planNext_det : ClockDeterministic planNextCmd := by rfl

end XYSort.RAM.WT
end

-- Solutions.IndexAsk
section
namespace XYSort.RAM.WT
open Finset MS PrefixHash
variable {n a q D : ℕ} {s : Data} {A B : Fin n → ℕ}
def AskSpec (cmd : Cmd) (f : ℕ → Option ℕ) (s : Data) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (v : Data),
    120000000 ≤ n → 70 ≤ P.factor → v.reg 0 = n → v.mem = s.mem →
    (∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤52 ∨ j=54 → v.reg j=s.reg j) →
    ∃ u ≤ 180, ∃ z, Exec P X Y tape cmd v u z ∧ z.mem=v.mem ∧ Stable v z 37 ∧
      z.reg 2=encode (f (v.reg 53))

def askLoad : List Prim :=
  [.bin 3 .mul 53 46, .bin 3 .add 54 3, .bin 3 .add 3 2, .load 2 3]

def askCmd (b : Bool) : Cmd :=
  .ifLE 53 47 (.seq (readAt b) (straight askLoad)) (.const 2 0)

theorem ask_safe (b : Bool) : ClockSafe (askCmd b) := by
  cases b <;> unfold ClockSafe <;> decide +kernel

theorem ask_det (b : Bool) : ClockDeterministic (askCmd b) := by
  cases b <;> unfold ClockDeterministic <;> decide +kernel

theorem ask_none {k : ℕ} (S : Finset ℕ) (x : ℕ) (hk : D < k) : Trie.ask S D x k = none := by
  apply Trie.read_eq
  intro r
  refine iff_of_false (fun h => ?_) (by simp)
  obtain ⟨_,_,hr,_,hs⟩ := Trie.mem_dictionary.mp h
  exact hk.not_ge ((Trie.edge_least hs).1.trans (Trie.node_bound hr))

theorem encode_ask_le (S : Finset ℕ) (D x k : ℕ) : encode (Trie.ask S D x k) ≤ D+1 := by
  unfold Trie.ask Trie.read
  dsimp only
  split
  next h =>
    let R := (Trie.dictionary S D).filter fun e => e.1 = (k,prefixBits D k x)
    obtain ⟨⟨⟨a,b⟩,r⟩,mem,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (h.image _))
    obtain ⟨_,_,hr,_,_⟩ := Trie.mem_dictionary.mp (mem_filter.mp mem).1
    change r = _ at eq
    change (R.image Prod.snd).min' (h.image _) + 1 ≤ D+1
    rw [← eq]
    exact Nat.succ_le_succ (Trie.node_bound hr)
  · exact Nat.zero_le _

private theorem ask_load_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (k c l r : ℕ) (hk : k ≤ D) (hc : c < q)
    (space : l+(D+1)*q < radix P n) (r53 : s.reg 53=k) (r46 : s.reg 46=q)
    (r54 : s.reg 54=l) (r2 : s.reg 2=c) (mem : s.mem (l+k*q+c)=r) (hr : r ≤ D+1) :
    ∃ z, Exec P X Y tape (straight askLoad) s 4 z ∧ z.mem=s.mem ∧ Stable s z 37 ∧ z.reg 2=r := by
  have hrow := Nat.mul_le_mul_right q (show k+1 ≤ D+1 by omega)
  rw [Nat.succ_mul k] at hrow
  have hd := Nat.le_mul_of_pos_right (D+1) (show 0 < q by omega)
  have hm : k*q < radix P n := by omega
  have ha : l+k*q < radix P n := by omega
  have hx : l+k*q+c < radix P n := by omega
  have hs : r < radix P n := by omega
  refine ⟨_,straight_exec P X Y askLoad tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [askLoad,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,if_false]
  · simp (config := {decide := true}) only [askLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r53,r46,r54,r2,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hx,mem,Nat.mod_eq_of_lt hs]

private theorem repr_prefix (v : Cell n → ℕ) (D : ℕ) (b : Bool) (p : Cell n) (k : ℕ) :
    representedPrefix D b k (v p) = prefixBits D k (Trie.reprValues v D b p) := by
  cases b <;> rfl

/-- The same dictionary remains valid for any later probe, including
probes at depths outside the represented range. -/
theorem Ready.ask (ok : Ready s a q A B) (ha : a ≤ n^5) (b : Bool) (S : Finset (Cell n))
    (p : Cell n) (ri : s.reg 51=p.1.val) (rj : s.reg 52=p.2.val)
    (space : s.reg 54+(modelBits n+4)*q < n^70)
    (dict : Dict s q (modelBits n+3) (S.image (Trie.reprValues (sums A B) (modelBits n+3) b))) :
    let f := Trie.reprValues (sums A B) (modelBits n+3) b
    AskSpec (askCmd b) (Trie.ask (S.image f) (modelBits n+3) (f p)) s := by
  intro f m P X Y tape v hn hf h0 mv sv
  have hnm : n = m := ok.base.1.symm.trans ((sv 0 (by decide)).symm.trans h0)
  clear h0
  subst m
  have ready := ok.move (z:=v) (fun i _ => congrFun mv i) (fun j hj => sv j (by omega))
  let k := v.reg 53
  let D := modelBits n+3
  have rd : v.reg 47 = D := ready.r47
  by_cases hk : k ≤ D
  · obtain ⟨u,hu,y,ey,my,sy,cy,_⟩ := ready.query P X Y (dropTape tape 1) hn hf ha b p k hk
      ((sv 51 (by decide)).trans ri) ((sv 52 (by decide)).trans rj) rfl
    let c := prefixBits D k (f p) % q
    have hc : c < q := Nat.mod_lt _ ok.pos
    have rc : y.reg 2=c := cy.trans (congrArg (· % q) (repr_prefix _ _ _ _ _))
    have exactAsk : Trie.productAsk q (S.image f) D (f p) = Trie.ask (S.image f) D (f p) := by
      apply Trie.productAsk_eq
      intro t ht x hx
      obtain ⟨p',_,rfl⟩ := mem_image.mp hx
      have key := (ok.exactKeys b t ht p' p).mp
      rw [repr_prefix (sums A B) _ b p',repr_prefix (sums A B) _ b p] at key
      exact key
    have read : y.mem (s.reg 54+k*q+c) = encode (Trie.ask (S.image f) D (f p) k) := by
      rw [my,mv,dict k hk c hc,← exactAsk]
      rfl
    have fit : s.reg 54+(D+1)*q < radix P n :=
      space.trans (radix_power_lt P n (a:=70) (by omega))
    obtain ⟨z,ez,mz,sz,rz⟩ := ask_load_correct P X Y (dropTape (dropTape tape 1) u) y k c
      (s.reg 54) _ hk hc fit (sy 53 (by decide)) ((sy 46 (by decide)).trans ready.r46)
      ((sy 54 (by decide)).trans (sv 54 (by decide))) rc read (encode_ask_le _ _ _ _)
    refine ⟨1+(u+4),by omega,z,.ifTrue (hk.trans_eq rd.symm) (.seq ey ez),mz.trans my,?_,rz⟩
    exact fun j hj => (sz j hj).trans (sy j hj)
  · have no : ¬ v.reg 53 ≤ v.reg 47 := fun le => hk (le.trans_eq rd)
    refine ⟨3,by decide,v.write (radix P n) 2 0,.ifFalse no (.prim _),rfl,?_,?_⟩
    · intro j hj
      exact if_neg (show j ≠ 2 by omega)
    · change 0 % radix P n = encode (Trie.ask (S.image f) D (f p) k)
      rw [Nat.zero_mod,ask_none _ _ (lt_of_not_ge hk)]
      rfl

end XYSort.RAM.WT
end

-- Solutions.PlanSize
section
namespace XYSort.RAM.WT
open Filter Finset
theorem plan_power {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (hq : Q.card ≤ 2^10*(ell n)^45) :
    3^(treeRounds Q+2) ≤ (2^6*(2^11)^4)*(ell n)^(45*4) := by
  have size : 2^(Nat.clog 2 Q.card) ≤ 2^11*(ell n)^45 := by
    by_cases h : 1 < Q.card
    · have pos := Nat.clog_pos (by decide : 1 < 2) h
      have prev := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      have e : 2^(Nat.clog 2 Q.card) = 2^(Nat.clog 2 Q.card).pred*2 := by
        rw [← pow_succ,show (Nat.clog 2 Q.card).pred+1 = Nat.clog 2 Q.card from Nat.succ_pred_eq_of_pos pos]
      rw [e]
      omega
    · have he : 0 < ell n := by have := (parameter_bounds hn).1; omega
      have k : Nat.clog 2 Q.card ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
      rw [Nat.eq_zero_of_le_zero k,pow_zero]
      exact Nat.mul_pos (by decide) (Nat.pow_pos he)
  calc
    _ ≤ (2^2)^(treeRounds Q+2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^6 * (2^(Nat.clog 2 Q.card))^4 := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      unfold treeRounds
      omega
    _ ≤ 2^6 * (2^11*(ell n)^45)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 4)
    _ = _ := by rw [mul_pow,← pow_mul (ell n),← Nat.mul_assoc]

private theorem plan_depth (D : ℕ) (H : Finset ℕ) :
    ∀ j ∈ Trie.candidates D (depths D H), j ≤ D := by
  intro j hj
  obtain ⟨⟨i,k⟩,h,rfl⟩ := mem_image.mp hj
  have hd : i ∈ depths D H := (mem_product.mp h).1
  obtain ⟨s,_,ht⟩ := mem_biUnion.mp hd
  simp only [mem_insert,mem_singleton] at ht
  exact (Nat.div_mul_le_self i (2^k)).trans (by omega)

theorem eventually_plan_size :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset ℕ, H.card ≤ 72*(Lpar n)^22 →
      let Q := Trie.candidates (modelBits n+3) (depths (modelBits n+3) H)
      3^(treeRounds Q+2) ≤ n ∧ treeRounds Q ≤ 201*(Nat.log 2 (Nat.log 2 n)+1) ∧
        ∀ j ∈ Q, j ≤ modelBits n+3 := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_polylog (2^6*(2^11)^4) (45*4) (by decide)] with n hn size
  intro H hH Q
  refine ⟨(plan_power hn Q (Trie.model_candidate_bound hn H hH)).trans size,?_,plan_depth _ _⟩
  have bound : 2*treeRounds Q ≤ 402*(Nat.log 2 (Nat.log 2 n)+1) :=
    Trie.lookup_budget hn H hH
  omega

end XYSort.RAM.WT
end

-- Solutions.SearchPlan
section
namespace XYSort.RAM.WT
open Finset Trie
variable {D : ℕ} {Q : Finset ℕ}
@[simp] theorem Qstate_root : Qstate D Q 0 = Q := by rw [Qstate]

theorem Qstate_child (node i : ℕ) (hi : i < 3) :
    Qstate D Q (3*node+1+i) = planChild (Qstate D Q node) i := by
  rw [show 3*node+1+i = (3*node+i)+1 by omega,Qstate,
    show (3*node+i)/3 = node by omega,show (3*node+i)%3 = i by omega]

theorem planChild_subset (Q : Finset ℕ) (i : ℕ) : planChild Q i ⊆ Q := by
  unfold planChild
  split
  · dsimp only
    split
    · exact sdiff_subset
    split
    · exact inter_subset_left
    · exact filter_subset _ _
  · exact empty_subset _

theorem Qstate_subset (D : ℕ) (Q : Finset ℕ) (node : ℕ) : Qstate D Q node ⊆ Q := by
  induction node using Nat.strong_induction_on with
  | h node ih =>
    cases node with
    | zero => rw [Qstate]
    | succ x =>
      rw [Qstate]
      exact (planChild_subset _ _).trans (ih (x/3) (by omega))

private theorem balanced_bounds {j k : ℕ} (hq : ∀ x ∈ Q, x ≤ D) (big : 1 < Q.card)
    (lo : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (up : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    k*2^j ≤ D ∧ (k+1)*2^j ≤ 2*D := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q ∩ dyadicI j k).card by omega)
  have hleft := (mem_Ico.mp (mem_inter.mp hx).2).1.trans (hq x (mem_inter.mp hx).1)
  refine ⟨hleft,?_⟩
  have width : 2^j ≤ D := by
    by_contra! wide
    have zero : k = 0 := by
      by_contra! h
      have hle := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero h)
      omega
    have sub : Q ⊆ dyadicI j k := by
      intro y hy
      have lt := (hq y hy).trans_lt wide
      simpa [zero,dyadicI] using lt
    rw [inter_eq_left.mpr sub] at up
    omega
  rw [Nat.succ_mul]
  omega

theorem probe_bounds (hq : ∀ x ∈ Q, x ≤ D) :
    left D Q ≤ 2*(D+1) ∧ stop D Q ≤ 2*(D+1) := by
  by_cases h : 1 < Q.card
  · rw [left,stop,dif_pos h,dif_pos h]
    obtain ⟨hl,hs⟩ := balanced_bounds hq h (balanced Q h).1 (balanced Q h).2
    omega
  rw [left,stop,dif_neg h,dif_neg h]
  split
  next hn =>
    have := hq _ (Q.min'_mem hn)
    omega
  next => omega

theorem plan_bounds (hq : ∀ x ∈ Q, x ≤ D) (node : ℕ) :
    left D (Qstate D Q node) ≤ 2*(D+1) ∧ stop D (Qstate D Q node) ≤ 2*(D+1) :=
  probe_bounds (fun x hx => hq x (Qstate_subset D Q node hx))

/-- The two machine probes may include an unused second lookup. Their
branch and depth agree with the adaptive oracle probe in every case. -/
private theorem interval_response (f : ℕ → Option ℕ) (Q : Finset ℕ) (j k : ℕ) :
    let b := (k+1)*2^j
    let l := encode (f (k*2^j))
    let r := encode (f b)
    let i := branch l r b
    (if i = 0 then Q \ dyadicI j k else if i = 1 then Q ∩ dyadicI j k
      else Q.filter (b ≤ ·)) = ((intervalProbe Q j k).run f).remaining ∧
    depth l r b = ((intervalProbe Q j k).run f).depth := by
  dsimp only
  cases hl : f (k*2^j) with
  | none => simp [branch,depth,encode,intervalProbe,Probe.run,hl]
  | some y =>
    by_cases reach : (k+1)*2^j ≤ y
    · simp [branch,depth,encode,intervalProbe,Probe.run,hl,reach]
    cases hr : f ((k+1)*2^j) <;>
      simp [branch,depth,encode,intervalProbe,Probe.run,hl,hr,reach]

theorem plan_response (Q : Finset ℕ) (f : ℕ → Option ℕ)
    (above : ∀ j, D < j → f j = none) :
    let b := stop D Q
    let l := encode (f (left D Q))
    let r := encode (f b)
    planChild Q (branch l r b) = ((probe Q).run f).remaining ∧
    depth l r b = ((probe Q).run f).depth := by
  by_cases h : 1 < Q.card
  · simp only [left,stop,planChild,probe,dif_pos h]
    exact interval_response f Q _ _
  by_cases hn : Q.Nonempty
  · cases hl : f (Q.min' hn) <;>
      simp [left,stop,planChild,probe,Probe.run,h,hn,hl,encode,depth]
  · simp [left,planChild,probe,Probe.run,h,hn,above (D+1) (by omega),encode,depth]

/-- The node encodes the remaining candidates. The accumulated maximum
is exactly the depth that the abstract search remembers after t rounds. -/
structure PlanInv (D : ℕ) (Q : Finset ℕ) (f : ℕ → Option ℕ) (t node best : ℕ) : Prop where
  remain : Qstate D Q node = (rounds f Q t).remaining
  best_eq : best = (rounds f Q t).depth
  small : 2*node+3 ≤ 3^(t+1)

theorem PlanInv.init (D : ℕ) (Q : Finset ℕ) (f : ℕ → Option ℕ) : PlanInv D Q f 0 0 0 :=
  ⟨Qstate_root,rfl,by decide⟩

variable {f : ℕ → Option ℕ} {t node best l r b : ℕ}
theorem PlanInv.node_lt (h : PlanInv D Q f t node best) : node < 3^(t+1) := by
  have := h.small
  omega

theorem PlanInv.finish (h : PlanInv D Q f (2*Nat.clog 2 Q.card+1) node best) :
    best = (search f Q).1 := h.best_eq

theorem PlanInv.step (h : PlanInv D Q f t node best) (above : ∀ j, D < j → f j = none)
    (hl : l = encode (f (left D (Qstate D Q node))))
    (hr : r = encode (f (stop D (Qstate D Q node))))
    (hb : b = stop D (Qstate D Q node)) :
    PlanInv D Q f (t+1) (3*node+1+branch l r b) (max best (depth l r b)) := by
  have hi : branch l r b < 3 := by
    unfold branch
    split_ifs <;> decide
  have resp := plan_response (Qstate D Q node) f above
  dsimp only at resp
  rw [← hl,← hr,← hb] at resp
  constructor
  · rw [Qstate_child _ _ hi,resp.1,h.remain,rounds]
  · rw [resp.2,h.remain,h.best_eq,rounds]
  · rw [pow_succ]
    have := h.small
    omega

end XYSort.RAM.WT
end

-- Solutions.IndexSeek
section
namespace XYSort.RAM.WT
open Filter
def SearchTables {n : ℕ} (s : Data) (q : ℕ) (A B : Fin n → ℕ)
    (b : Bool) (S : Finset (Cell n)) (H : Finset ℕ) :=
  let D := modelBits n+3
  s.reg 54+(D+1)*q < n^70 ∧ s.reg 59+2*n+3 < n^70 ∧
  s.reg 39=treeRounds (choiceSet n H) ∧
  Dict s q D (S.image (Trie.reprValues (sums A B) D b)) ∧ Plan s D (choiceSet n H)

end XYSort.RAM.WT
end

-- Solutions.SeekKey
section
namespace XYSort.RAM.WT
open Filter
/-- Move down one bit from the deepest node reached. A leaf is its own
query. Even an end mismatch uses the same capped depth. -/
def bump : Cmd := .ifLE 47 57 (.bin 53 .add 47 9) (.bin 53 .add 57 1)

theorem bump_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (D r : ℕ) (base : MS.Base n s)
    (fit : D < radix P n) (rd : s.reg 47=D) (rr : s.reg 57=r) :
    ∃ u ≤ 3, ∃ z, Exec P X Y tape bump s u z ∧ Fixed s z ∧ (∀ j, j≠53 → z.reg j=s.reg j) ∧ z.reg 53=min D (r+1) := by
  have keep (v : ℕ) : Fixed s (s.write (radix P n) 53 v) := by
    refine ⟨rfl,?_⟩
    intro j hj
    exact if_neg (by omega)
  by_cases h : D ≤ r
  · have le : s.reg 47 ≤ s.reg 57 := by omega
    refine ⟨_,by decide,_,.ifTrue le (.prim (.bin 53 .add 47 9)),keep _,fun _ h => if_neg h,?_⟩
    simp only [Prim.eval,Data.write,if_true,Op.eval,rd,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt fit]
    omega
  · have gt : ¬ s.reg 47 ≤ s.reg 57 := by omega
    refine ⟨_,by decide,_,.ifFalse gt (.prim (.bin 53 .add 57 1)),keep _,fun _ h => if_neg h,?_⟩
    simp only [Prim.eval,Data.write,if_true,Op.eval,rr,base.2.1,Nat.mod_eq_of_lt (show r+1<radix P n by omega)]
    omega

end XYSort.RAM.WT
end

-- Solutions.PacketAddress
section
namespace XYSort.RAM.WT
open MS
def packetLoad : List Prim :=
  [.bin 4 .mul 53 46, .bin 4 .add 4 2, .const 5 13,
   .bin 4 .mul 5 4, .bin 65 .add 64 4, .load 66 65]

def selectCode : Cmd :=
  .ifLE 47 57 (.const 4 2)
    (.ifLE 66 67 (.ifLE 67 66 (.bin 4 .add 3 9) (.const 4 2)) (.const 4 2))

def selectSlot : List Prim :=
  [.const 5 4,.bin 5 .mul 5 4,.bin 65 .add 65 1,.bin 65 .add 65 5]

def chooseSlot : Cmd := .seq selectCode (straight selectSlot)

def readPacket (b : Bool) : Cmd :=
  .seq (.bin 53 .add 63 9) (.seq (readAt b) (.seq (straight packetLoad)
  (.seq (.bin 53 .add 57 9) (.seq (readAt b) (.seq (.bin 67 .add 2 9)
  (.seq bump (.seq (readAt b) chooseSlot)))))))

theorem readPacket_safe (b : Bool) : ClockSafe (readPacket b) := by
  cases b <;> unfold ClockSafe <;> decide +kernel

theorem readPacket_det (b : Bool) : ClockDeterministic (readPacket b) := by
  cases b <;> unfold ClockDeterministic <;> decide +kernel

def PacketSame (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤52 ∨ 54≤j ∧ j≤64 ∨ 68≤j → z.reg j=s.reg j

theorem PacketSame.base {n} {s z : Data} (h : PacketSame s z) (b : Base n s) :
    Base n z := ⟨(h.2 0 (by decide)).trans b.1,(h.2 1 (by decide)).trans b.2.1,
      (h.2 9 (by decide)).trans b.2.2⟩

theorem PacketSame.trans {s z w : Data} (h : PacketSame s z) (g : PacketSame z w) :
    PacketSame s w := ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

theorem PacketSame.fromStable {s z : Data} (m : z.mem=s.mem) (h : Stable s z 37) :
    PacketSame s z := ⟨m,fun j hj => h j (by omega)⟩

theorem PacketSame.ready {n a q : ℕ} {A B : Fin n → ℕ} {s z : Data}
    (h : PacketSame s z) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem packet_load (base q k h y : ℕ) (fit : recordBase base q k h + 13 < radix P n)
    (hy : y < radix P n) (r53 : s.reg 53=k) (r46 : s.reg 46=q)
    (r64 : s.reg 64=base) (r2 : s.reg 2=h) (mem : s.mem (recordBase base q k h)=y) :
    ∃ z, Exec P X Y tape (straight packetLoad) s 6 z ∧ PacketSame s z ∧
      z.reg 65=recordBase base q k h ∧ z.reg 66=y := by
  unfold recordBase at *
  have a : k*q < radix P n := by omega
  have b : k*q+h < radix P n := by omega
  have c : 13 < radix P n := by omega
  have d : 13*(k*q+h) < radix P n := by omega
  have e : base+13*(k*q+h) < radix P n := by omega
  refine ⟨_,straight_exec P X Y packetLoad tape s,⟨rfl,?_⟩,?_⟩
  · intro j hj
    simp only [packetLoad,calculate,Prim.eval,Data.write,show j≠4 by omega,show j≠5 by omega,
      show j≠65 by omega,show j≠66 by omega,if_false]
  simp (config := {decide := true}) only [packetLoad,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r53,r46,r64,r2,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,mem,Nat.mod_eq_of_lt hy,and_self]

def choice (D r u v bit : ℕ) := if D ≤ r then 2 else if u = v then bit else 2

theorem select_code (D r u v bit : ℕ) (_rad : 2 < radix P n) (_rb : bit < 2)
    (zero : s.reg 9=0) (r47 : s.reg 47=D) (r57 : s.reg 57=r)
    (r66 : s.reg 66=u) (r67 : s.reg 67=v) (r3 : s.reg 3=bit) :
    ∃ t ≤ 7, ∃ z, Exec P X Y tape selectCode s t z ∧
      z = s.write (radix P n) 4 (choice D r u v bit) := by
  by_cases h : D ≤ r
  · exact ⟨_,by decide,_,.ifTrue (by omega) (.prim (.const 4 2)),by simp [Prim.eval,choice,h]⟩
  by_cases a : u ≤ v
  · by_cases c : v ≤ u
    · exact ⟨_,by decide,_,.ifFalse (by omega) (.ifTrue (by omega) (.ifTrue (by omega)
        (.prim (.bin 4 .add 3 9)))),by simp [Prim.eval,Op.eval,r3,zero,choice,h,le_antisymm a c]⟩
    · exact ⟨_,by decide,_,.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega)
        (.prim (.const 4 2)))),by simp [Prim.eval,choice,h,show u≠v by omega]⟩
  · exact ⟨_,by decide,_,.ifFalse (by omega) (.ifFalse (by omega)
      (.prim (.const 4 2))),by simp [Prim.eval,choice,h,show u≠v by omega]⟩

theorem choose_slot (base D r u v bit : ℕ) (fit : base+13 < radix P n)
    (rb : bit < 2) (b : Base n s) (r47 : s.reg 47=D) (r57 : s.reg 57=r)
    (r65 : s.reg 65=base) (r66 : s.reg 66=u) (r67 : s.reg 67=v) (r3 : s.reg 3=bit) :
    ∃ t ≤ 11, ∃ z, Exec P X Y tape chooseSlot s t z ∧ PacketSame s z ∧
      z.reg 65=recordSlot base (choice D r u v bit) := by
  obtain ⟨t,cost,w,ew,hw⟩ := select_code P X Y tape s D r u v bit (by omega) rb
    b.2.2 r47 r57 r66 r67 r3
  let j := choice D r u v bit
  have small : j≤2 := by unfold j choice; split_ifs <;> omega
  have a : j < radix P n := by omega
  have c : 4*j < radix P n := by omega
  have d : 4 < radix P n := by omega
  have e : base+1 < radix P n := by omega
  have f : base+1+4*j < radix P n := by omega
  have w4 : w.reg 4=j := by rw [hw]; exact Nat.mod_eq_of_lt a
  have w1 : w.reg 1=1 := by rw [hw]; exact b.2.1
  have w65 : w.reg 65=base := by rw [hw]; exact r65
  refine ⟨t+4,by omega,_,.seq ew (straight_exec P X Y selectSlot _ _),⟨?_,?_⟩,?_⟩
  · rw [hw]; rfl
  · intro i hi
    rw [hw]
    simp only [selectSlot,calculate,Prim.eval,Data.write,show i≠4 by omega,show i≠5 by omega,
      show i≠65 by omega,if_false]
  simp (config := {decide := true}) only [selectSlot,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,w1,w65,w4,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,
    Nat.mod_eq_of_lt f,recordSlot]
  rfl

end XYSort.RAM.WT
end

-- Solutions.PacketQuery
section
namespace XYSort.RAM.WT
open MS PrefixHash
variable {n a q : ℕ} {A B : Fin n → ℕ} {s : Data}
theorem PacketSame.save {R d v : ℕ} (h : d=53 ∨ d=67) :
    PacketSame s (s.write R d v) := by
  refine ⟨rfl,?_⟩
  intro i hi
  exact if_neg (by omega)

theorem Ready.read_depth (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ)
    (τ : ℕ → Fin (radix P n)) (hn : 120000000 ≤ n) (hf : 70≤P.factor) (ha : a≤n^5)
    (b : Bool) (p : Cell n) (j k : ℕ) (rk : s.reg j=k) (hk : k≤modelBits n+3)
    (ri : s.reg 51=p.1.val) (rj : s.reg 52=p.2.val) :
    let x := Trie.reprValues (sums A B) (modelBits n+3) b p
    ∃ t ≤ 160, ∃ z, Exec P X Y (dropTape τ 1) (readAt b)
      (s.write (radix P n) 53 (s.reg j+s.reg 9)) t z ∧
      PacketSame s z ∧ z.reg 53=k ∧ z.reg 2=prefixBits (modelBits n+3) k x % q ∧
      z.reg 65=s.reg 65 ∧ z.reg 66=s.reg 66 := by
  intro x
  let y := s.write (radix P n) 53 (s.reg j+s.reg 9)
  have wy : PacketSame s y := PacketSame.save (by decide)
  have eq : y.reg 53=k := by
    simp [y,Data.write,rk,ok.base.2.2,Nat.mod_eq_of_lt (hk.trans_lt (model_space hn hf ha ok.small).d)]
  obtain ⟨t,c,z,run,mem,st,res,_⟩ := (wy.ready ok).query P X Y (dropTape τ 1)
    hn hf ha b p k hk ri rj eq
  have pr : representedPrefix (modelBits n+3) b k (sums A B p) = prefixBits (modelBits n+3) k x := by
    unfold x; cases b <;> rfl
  rw [pr] at res
  exact ⟨t,c,z,run,wy.trans (.fromStable mem st),(st 53 (by decide)).trans eq,res,
    st 65 (by decide),st 66 (by decide)⟩

theorem Ready.repr_exact (h : Ready s a q A B) (b : Bool) (p y : Cell n) (k : ℕ)
    (hk : k ≤ modelBits n+3) :
    let f := Trie.reprValues (sums A B) (modelBits n+3) b
    prefixBits (modelBits n+3) k (f p) % q = prefixBits (modelBits n+3) k (f y) % q ↔
      prefixBits (modelBits n+3) k (f p) = prefixBits (modelBits n+3) k (f y) := by
  cases b
  · exact h.exactKeys false _ hk p y
  · exact h.exactKeys true _ hk p y

theorem choice_eq {D r x y q : ℕ}
    (key : prefixBits D r x % q=prefixBits D r y % q ↔ prefixBits D r x=prefixBits D r y) :
    choice D r (prefixBits D r y % q) (prefixBits D r x % q)
      (prefixBits D (min D (r+1)) x % 2) = Trie.packetCode D r y x := by
  unfold choice Trie.packetCode
  by_cases h : D ≤ r
  · rw [if_pos h,if_neg (by omega)]
  · simp only [if_neg h,min_eq_right (show r+1≤D by omega), and_iff_right (show r<D by omega)]
    split_ifs <;> grind

theorem Ready.resolve (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ)
    (τ : ℕ → Fin (radix P n)) (hn : 120000000 ≤ n) (hf : 70≤P.factor) (ha : a≤n^5)
    (b : Bool) (p y : Cell n) (k r : ℕ) (hk : k≤modelBits n+3) (hr : r≤modelBits n+3)
    (ri : s.reg 51=p.1.val) (rj : s.reg 52=p.2.val)
    (r63 : s.reg 63=k) (r57 : s.reg 57=r) :
    let D := modelBits n+3
    let f := Trie.reprValues (sums A B) D b
    let ptr := recordBase (s.reg 64) q k (prefixBits D k (f p) % q)
    ptr+13 < radix P n → s.mem ptr=prefixBits D r (f y) % q →
    ∃ t ≤ 510, ∃ z, Exec P X Y τ (readPacket b) s t z ∧ PacketSame s z ∧
      z.reg 65=recordSlot ptr (Trie.packetCode D r (f y) (f p)) := by
  intro D f ptr fit mem
  have cap := model_space hn hf ha ok.small
  have modlt (x : ℕ) := (Nat.mod_lt x ok.pos).trans (show q<radix P n by have := cap.twice; omega)
  let u := s.write (radix P n) 53 (s.reg 63+s.reg 9)
  have eu : Exec P X Y τ (.bin 53 .add 63 9) s 1 u := .prim _
  obtain ⟨t1,h1,v,ev,sv,v53,v2,_⟩ := ok.read_depth P X Y τ hn hf ha b p 63 k r63 hk ri rj
  let τ1 := dropTape (dropTape τ 1) t1
  have vm : v.mem ptr=prefixBits D r (f y)%q := by rw [sv.1,mem]
  obtain ⟨w,ew,sw,w65,w66⟩ := packet_load P X Y τ1 v (s.reg 64) q k (prefixBits D k (f p)%q)
    (prefixBits D r (f y)%q) fit (modlt _) v53 ((sv.2 46 (by decide)).trans ok.r46)
    (sv.2 64 (by decide)) v2 vm
  let τ2 := dropTape τ1 6
  have fw := sv.trans sw
  let g := w.write (radix P n) 53 (w.reg 57+w.reg 9)
  have eg : Exec P X Y τ2 (.bin 53 .add 57 9) w 1 g := .prim _
  obtain ⟨t2,h2,d,ed,sd,_,d2,d65,d66⟩ := (fw.ready ok).read_depth P X Y τ2 hn hf ha b p 57 r
    ((fw.2 57 (by decide)).trans r57) hr ((fw.2 51 (by decide)).trans ri) ((fw.2 52 (by decide)).trans rj)
  let τ3 := dropTape (dropTape τ2 1) t2
  have fd := fw.trans sd
  let e := d.write (radix P n) 67 (d.reg 2+d.reg 9)
  have ee : Exec P X Y τ3 (.bin 67 .add 2 9) d 1 e := .prim _
  have fe : PacketSame s e := fd.trans (PacketSame.save (by decide))
  have e67 : e.reg 67=prefixBits D r (f p)%q := by
    change (d.reg 2+d.reg 9)%radix P n = _
    rw [(fd.base ok.base).2.2,Nat.add_zero,d2,Nat.mod_eq_of_lt (modlt _)]
  obtain ⟨t3,h3,l,el,sl,nl,l53⟩ := bump_correct P X Y (dropTape τ3 1) e D r (fe.base ok.base)
    cap.d ((fe.2 47 (by decide)).trans ok.r47) ((fe.2 57 (by decide)).trans r57)
  let τ4 := dropTape (dropTape τ3 1) t3
  have fl : PacketSame s l := fe.trans ⟨sl.1,fun j hj => nl j (by omega)⟩
  obtain ⟨t4,h4,o,eo,mo,so,_,bit⟩ := (fl.ready ok).query P X Y τ4 hn hf ha b p _
    (min_le_left D (r+1)) ((fl.2 51 (by decide)).trans ri) ((fl.2 52 (by decide)).trans rj) l53
  let τ5 := dropTape τ4 t4
  have fo := fl.trans (.fromStable mo so)
  have o65 : o.reg 65=ptr := (so 65 (by decide)).trans ((sl.2 65 (by decide)).trans (d65.trans w65))
  have o66 : o.reg 66=prefixBits D r (f y)%q :=
    (so 66 (by decide)).trans ((sl.2 66 (by decide)).trans (d66.trans w66))
  have o67 := (so 67 (by decide)).trans ((sl.2 67 (by decide)).trans e67)
  have eq : representedPrefix D b (min D (r+1)) (sums A B p) = prefixBits D (min D (r+1)) (f p) := by
    unfold f; cases b <;> rfl
  rw [eq] at bit
  obtain ⟨t5,h5,z,ez,sz,res⟩ := choose_slot P X Y τ5 o ptr D r _ _ _ fit
    (Nat.mod_lt _ (by decide)) (fo.base ok.base) ((fo.2 47 (by decide)).trans ok.r47)
    ((fo.2 57 (by decide)).trans r57) o65 o66 o67 bit
  refine ⟨1+(t1+(6+(1+(t2+(1+(t3+(t4+t5))))))),by omega,z,
    .seq eu (.seq ev (.seq ew (.seq eg (.seq ed (.seq ee (.seq el (.seq eo ez))))))),fo.trans sz,?_⟩
  exact res.trans (congrArg (recordSlot ptr) (choice_eq (ok.repr_exact b p y r hr)))

end XYSort.RAM.WT
end

-- Solutions.TraceStep
section
namespace XYSort.RAM.WT
open MS
def Witness (f : ℕ → Option ℕ) (k d : ℕ) := (k=0 ∧ d=0) ∨ f k=some d

def TraceFixed (s v : Data) :=
  v.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤52 ∨ j=54 ∨ 59≤j ∧ j≠63 → v.reg j=s.reg j

theorem TraceFixed.base {s v : Data} {n : ℕ} (f : TraceFixed s v) (h : Base n s) : Base n v :=
  ⟨(f.2 0 (by decide)).trans h.1,(f.2 1 (by decide)).trans h.2.1,(f.2 9 (by decide)).trans h.2.2⟩

def traceHit (key ans : ℕ) : Cmd :=
  .seq (.bin 4 .sub ans 1) (.ifLE 4 57 .skip (.bin 63 .add key 9))

def traceSelect : Cmd :=
  .ifLE 55 9 .skip (.ifLE 55 56 (.ifLE 2 9 (traceHit 53 55) (traceHit 56 2)) (traceHit 53 55))

theorem traceSelect_safe : ClockSafe traceSelect := by unfold ClockSafe; decide +kernel

theorem traceSelect_det : ClockDeterministic traceSelect := by unfold ClockDeterministic; decide +kernel

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem hit_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : ℕ → Option ℕ) (k a u v prev : ℕ)
    (base : Base n s) (h : Witness f (s.reg 63) prev)
    (prevReg : s.reg 57 = prev) (key : s.reg k = u) (ans : s.reg a = v)
    (good : encode (f u) = v) (hk : k≠4) (hv : v≠0)
    (ku : u < radix P n) (av : v < radix P n) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape (traceHit k a) s t z ∧ z.mem=s.mem ∧
      (∀ j, j≠4 → j≠63 → z.reg j = s.reg j) ∧ Witness f (z.reg 63) (max prev (v-1)) := by
  let y := s.write (radix P n) 4 (s.reg a + radix P n - s.reg 1)
  have init : Exec P X Y tape (.bin 4 .sub a 1) s 1 y := .prim _
  have reg (j : ℕ) (hj : j≠4) : y.reg j=s.reg j := if_neg hj
  have r4 : y.reg 4 = v-1 := by
    change (s.reg a + radix P n - s.reg 1) % radix P n = _
    rw [ans,base.2.1,show v+radix P n-1=radix P n+(v-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have r57 : y.reg 57=prev := prevReg
  by_cases le : v-1 ≤ prev
  · exact ⟨2,by decide,y,.seq init (.ifTrue (by omega) .skip),rfl,
      fun j hj _ => reg j hj,by rw [max_eq_left le]; exact h⟩
  refine ⟨4,by decide,_,.seq init (.ifFalse (by omega) (.prim _)),rfl,?_,?_⟩
  · intro j hj hj'
    simp only [Prim.eval,Data.write,hj',if_false,reg j hj]
  · right
    change f ((y.reg k+y.reg 9)%radix P n) = _
    rw [reg k hk,key,reg 9 (by decide),base.2.2,Nat.add_zero,Nat.mod_eq_of_lt ku,
        max_eq_right (by omega : prev ≤ v-1)]
    cases e : f u with
    | none => simp [e,encode] at good; omega
    | some x => simp [e,encode] at good; congr 1; omega

theorem traceSelect_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (f : ℕ → Option ℕ) (left stop prev : ℕ)
    (base : Base n s) (h : Witness f (s.reg 63) prev)
    (r53 : s.reg 53=left) (r56 : s.reg 56=stop) (r57 : s.reg 57=prev)
    (rl : s.reg 55=encode (f left)) (rr : s.reg 2=encode (f stop))
    (hl : left < radix P n) (hs : stop < radix P n)
    (hfl : encode (f left)<radix P n) (hfs : encode (f stop)<radix P n) :
    ∃ t ≤ 10, ∃ z, Exec P X Y tape traceSelect s t z ∧ z.mem=s.mem ∧
      (∀ j, j≠4 → j≠63 → z.reg j = s.reg j) ∧
      Witness f (z.reg 63) (max prev (depth (encode (f left)) (encode (f stop)) stop)) := by
  have zero := base.2.2
  by_cases l : encode (f left) = 0
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,rfl,fun _ _ _ => rfl,?_⟩
    simpa [depth,l] using h
  let t1 := dropTape tape 1
  let t2 := dropTape t1 1
  let t3 := dropTape t2 1
  by_cases ge : stop < encode (f left)
  · obtain ⟨u,hu,z,ez,mz,sz,hz⟩ := hit_correct P X Y t2 s f 53 55 left _ prev
      base h r57 r53 rl rfl (by decide) l hl hfl
    exact ⟨1+(1+u+1)+1,by omega,z,.ifFalse (by omega) (.ifFalse (by omega) ez),mz,sz,
      by simpa [depth,l,ge] using hz⟩
  by_cases r : encode (f stop) = 0
  · obtain ⟨u,hu,z,ez,mz,sz,hz⟩ := hit_correct P X Y t3 s f 53 55 left _ prev
      base h r57 r53 rl rfl (by decide) l hl hfl
    exact ⟨1+(1+(1+u))+1,by omega,z,.ifFalse (by omega) (.ifTrue (by omega)
      (.ifTrue (by omega) ez)),mz,sz,by simpa [depth,l,ge,r] using hz⟩
  · obtain ⟨u,hu,z,ez,mz,sz,hz⟩ := hit_correct P X Y t3 s f 56 2 stop _ prev
      base h r57 r56 rr rfl (by decide) r hs hfs
    exact ⟨1+(1+(1+u+1))+1,by omega,z,.ifFalse (by omega) (.ifTrue (by omega)
      (.ifFalse (by omega) ez)),mz,sz,by simpa [depth,l,ge,r] using hz⟩

end XYSort.RAM.WT
end

-- Solutions.TraceNode
section
namespace XYSort.RAM.WT
open MS
def TraceNodeStep (body : Cmd) (f : ℕ → Option ℕ) (s : Data) :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (v : Data)
    (a node left stop prev : ℕ),
    120000000 ≤ n → 70 ≤ P.factor → Base n s → TraceFixed s v →
    a+2*node+1 < radix P n → 3*node+3 < radix P n →
    left < radix P n → stop < radix P n → encode (f left)<radix P n → encode (f stop)<radix P n →
    Witness f (v.reg 63) prev → v.reg 57=prev → v.reg 58=node → v.reg 59=a →
    v.mem (a+2*node)=left → v.mem (a+2*node+1)=stop →
    ∃ t ≤ 450, ∃ z, Exec P X Y tape body v t z ∧ TraceFixed s z ∧ z.reg 38=v.reg 38 ∧ z.reg 39=v.reg 39 ∧
      z.reg 57=max prev (depth (encode (f left)) (encode (f stop)) stop) ∧
      z.reg 58=3*node+1+branch (encode (f left)) (encode (f stop)) stop ∧
      Witness f (z.reg 63) (z.reg 57)

def traceNode (ask : Cmd) :=
  Cmd.seq planReadCmd (.seq ask (.seq planNextCmd (.seq ask (.seq planReadCmd (.seq traceSelect stepCmd)))))

theorem traceNode_safe {ask : Cmd} (h : ClockSafe ask) : ClockSafe (traceNode ask) := by
  exact Bool.and_eq_true_iff.mpr ⟨planRead_safe,Bool.and_eq_true_iff.mpr ⟨h,
    Bool.and_eq_true_iff.mpr ⟨planNext_safe,Bool.and_eq_true_iff.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨planRead_safe,Bool.and_eq_true_iff.mpr ⟨traceSelect_safe,step_safe⟩⟩⟩⟩⟩⟩

theorem traceNode_det {ask : Cmd} (h : ClockDeterministic ask) : ClockDeterministic (traceNode ask) := by
  exact Bool.and_eq_true_iff.mpr ⟨planRead_det,Bool.and_eq_true_iff.mpr ⟨h,
    Bool.and_eq_true_iff.mpr ⟨planNext_det,Bool.and_eq_true_iff.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨planRead_det,Bool.and_eq_true_iff.mpr ⟨traceSelect_det,step_det⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 1300000 in
theorem traceNode_correct {ask : Cmd} {f : ℕ → Option ℕ} {s : Data} (h : AskSpec ask f s) :
    TraceNodeStep (traceNode ask) f s := by
  intro n P X Y tape v a node left stop prev hn hf base same fit small hl hs hfl hfs
    witness r57 r58 r59 m1 m2
  obtain ⟨t1,h1,w,e1,mw,sw,lw,bw⟩ := planRead_correct P X Y tape v a node left stop fit hl hs
    (same.base base) r58 r59 m1 m2
  have fw : TraceFixed s w := ⟨mw.trans same.1,fun j hj => (sw j (by omega)).trans (same.2 j hj)⟩
  let τ := dropTape tape t1
  obtain ⟨t2,h2,y,e2,my,sy,ly⟩ := h P X Y τ w hn hf (fw.base base).1 fw.1
    (fun j hj => fw.2 j (by omega))
  rw [lw] at ly
  have fy : TraceFixed s y := ⟨my.trans fw.1,fun j hj => (sy j (by omega)).trans (fw.2 j hj)⟩
  have by' := (sy 56 (by decide)).trans bw
  let υ := dropTape τ t2
  obtain ⟨t3,h3,d,e3,md,sd,bd,ld⟩ := planNext_correct P X Y υ y (encode (f left)) stop
    hfl hs (fy.base base) ly by'
  have fd : TraceFixed s d := ⟨md.trans fy.1,fun j hj => (sd j (by omega)).trans (fy.2 j hj)⟩
  let ρ := dropTape υ t3
  obtain ⟨t4,h4,u,e4,mu,su,ru⟩ := h P X Y ρ d hn hf (fd.base base).1 fd.1
    (fun j hj => fd.2 j (by omega))
  rw [bd] at ru
  have fu : TraceFixed s u := ⟨mu.trans fd.1,fun j hj => (su j (by omega)).trans (fd.2 j hj)⟩
  have keep (j : ℕ) (hj : 37<j ∧ j≠53 ∧ j≠55 ∧ j≠56) : u.reg j=v.reg j :=
    (su j (by omega)).trans ((sd j (by omega)).trans ((sy j (by omega)).trans (sw j (by omega))))
  let μ := dropTape ρ t4
  have u58 := (keep 58 (by decide)).trans r58
  obtain ⟨t5,h5,c,e5,mc,sc,lc,bc⟩ := planRead_correct P X Y μ u a node left stop fit hl hs
    (fu.base base) u58 ((keep 59 (by decide)).trans r59)
    (by rw [fu.1,← same.1]; exact m1) (by rw [fu.1,← same.1]; exact m2)
  have fc : TraceFixed s c := ⟨mc.trans fu.1,fun j hj => (sc j (by omega)).trans (fu.2 j hj)⟩
  have prv : c.reg 57=prev := (sc 57 (by decide)).trans ((keep 57 (by decide)).trans r57)
  have prevHit : Witness f (c.reg 63) prev := by
    rw [sc 63 (by decide),keep 63 (by decide)]
    exact witness
  have cl := (sc 55 (by decide)).trans ((su 55 (by decide)).trans ld)
  have cr := (reg_unchanged (j:=2) e5 (by decide +kernel)).trans ru
  let θ := dropTape μ t5
  obtain ⟨t6,h6,m,e6,mm,sm,mh⟩ := traceSelect_correct P X Y θ c f left stop prev
    (fc.base base) prevHit lc bc prv cl cr hl hs hfl hfs
  have fm : TraceFixed s m := ⟨mm.trans fc.1,fun j hj => (sm j (by omega) (by omega)).trans (fc.2 j hj)⟩
  obtain ⟨t7,h7,z,e7,mz,sz,best,index⟩ := step_correct P X Y (dropTape θ t6)
    m (encode (f left)) (encode (f stop)) stop prev node small hfl hfs (fm.base base)
    ((sm 55 (by decide) (by decide)).trans cl) ((sm 2 (by decide) (by decide)).trans cr)
    ((sm 56 (by decide) (by decide)).trans bc) ((sm 57 (by decide) (by decide)).trans prv)
    ((sm 58 (by decide) (by decide)).trans ((sc 58 (by decide)).trans u58))
  have eq (j : ℕ) (hj : 38≤j ∧ j≤39) : z.reg j=v.reg j :=
    (sz j (by omega)).trans ((sm j (by omega) (by omega)).trans
      ((sc j (by omega)).trans (keep j (by omega))))
  refine ⟨t1+(t2+(t3+(t4+(t5+(t6+t7))))),by omega,z,
    .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 e7))))),
    ⟨mz.trans fm.1,fun j hj => (sz j (by omega)).trans (fm.2 j hj)⟩,
    eq 38 (by decide),eq 39 (by decide),best,index,?_⟩
  rw [sz 63 (by decide),best]
  exact mh

end XYSort.RAM.WT
end

-- Solutions.TraceLoop
section
namespace XYSort.RAM.WT
open MS
def traceInit : List Prim := [.const 63 0, .const 57 0, .const 58 0, .const 38 1]

def tracePlan (body : Cmd) : Cmd := .seq (straight traceInit) (rangeLoop 38 39 1 body)

theorem tracePlan_safe {body : Cmd} (safe : ClockSafe body) : ClockSafe (tracePlan body) := by
  change (true && (body.clockSafe && true)) = true
  simp [show body.clockSafe = true from safe]

theorem tracePlan_det {body : Cmd} (det : ClockDeterministic body) :
    ClockDeterministic (tracePlan body) := by
  change (true && (true && (body.clockDeterministic && true))) = true
  simp [show body.clockDeterministic = true from det]

private theorem plan_init_xyTraceLoop {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (one : 1 < radix P n) :
    ∃ u, Exec P X Y tape (straight traceInit) s 4 u ∧ TraceFixed s u ∧
      u.reg 38 = 1 ∧ u.reg 39 = s.reg 39 ∧ u.reg 57 = 0 ∧ u.reg 58 = 0 ∧ u.reg 63 = 0 := by
  refine ⟨_,straight_exec P X Y traceInit tape s,⟨rfl,?_⟩,Nat.mod_eq_of_lt one,rfl,?_⟩
  · intro j hj
    simp only [traceInit,calculate,Prim.eval,Data.write,show j ≠ 38 by omega,
      show j ≠ 57 by omega,show j ≠ 63 by omega, show j ≠ 58 by omega,if_false]
  · simp [traceInit,calculate,Prim.eval,Data.write]

private theorem fixed_inc_xyTraceLoop {s v : Data} (h : TraceFixed s v) (R k : ℕ) :
    TraceFixed s (v.write R 38 k) := by
  refine ⟨h.1,?_⟩
  intro j hj
  simp only [Data.write,show j ≠ 38 by omega,if_false,h.2 j hj]

private theorem plan_address_xyTraceLoop {base node t R : ℕ}
    (fit : base+2*3^(t+2)+3 < R) (idx : node < 3^(t+1)) :
    base+2*node+1 < R ∧ 3*node+3 < R := by
  rw [show t+2 = (t+1)+1 by omega,Nat.pow_succ] at fit
  omega

theorem tracePlan_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (D : ℕ) (Q : Finset ℕ)
    (f : ℕ → Option ℕ) (body : Cmd) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (base : Base n s) (step : TraceNodeStep body f s) (plan : Plan s D Q)
    (r39 : s.reg 39 = treeRounds Q) (bound : ∀ j ∈ Q, j ≤ D)
    (above : ∀ j, D < j → f j = none) (small : ∀ j, encode (f j) < radix P n)
    (hd : 2*(D+1) < radix P n) (fit : s.reg 59+2*3^(treeRounds Q+2)+3 < radix P n)
    (rounds : treeRounds Q+1 < radix P n) :
    ∃ u ≤ 460*(treeRounds Q+1), ∃ z, Exec P X Y tape (tracePlan body) s u z ∧
      TraceFixed s z ∧ z.reg 57 = (Trie.search f Q).1 ∧ Witness f (z.reg 63) (z.reg 57) := by
  let I (i : ℕ) (u : Data) := TraceFixed s u ∧ PlanInv D Q f i (u.reg 58) (u.reg 57) ∧
    Witness f (u.reg 63) (u.reg 57)
  obtain ⟨u,setup,keep,u38,u39,u57,u58,u63⟩ := plan_init_xyTraceLoop P X Y tape s (by omega)
  have init : I 0 u := ⟨keep,by rw [u58,u57]; exact PlanInv.init D Q f, .inl ⟨u63,u57⟩⟩
  have body_ok (i : ℕ) (hi : i < treeRounds Q) (v : Data) (w : ℕ → Fin (radix P n))
      (v38 : v.reg 38 = 1+i) (v39 : v.reg 39 = 1+treeRounds Q-1)
      (_v1 : v.reg 1 = 1) (inv : I i v) :
      ∃ t z, Exec P X Y w body v t z ∧ 0 ≤ t ∧ t ≤ 450 ∧
        z.reg 38 = 1+i ∧ z.reg 39 = 1+treeRounds Q-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 38 (1+i+1)) := by
    obtain ⟨fix,h,wit⟩ := inv
    have idx : v.reg 58 < 3^(treeRounds Q+1) := h.node_lt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨fa,fn⟩ := plan_address_xyTraceLoop fit idx
    obtain ⟨lo,up⟩ := plan_bounds bound (v.reg 58)
    obtain ⟨ml,mr⟩ := plan (v.reg 58) idx
    obtain ⟨t,ht,z,run,zf,z38,z39,z57,z58,hit⟩ :=
      step P X Y w v (s.reg 59) (v.reg 58) _ _ (v.reg 57) hn hf base fix fa fn
        (lo.trans_lt hd) (up.trans_lt hd) (small _) (small _) wit rfl rfl (fix.2 59 (by decide))
        (by rw [fix.1,ml]) (by rw [fix.1,mr])
    refine ⟨t,z,run,Nat.zero_le _,ht,z38.trans v38,z39.trans v39,
      (zf.base base).2.1,fixed_inc_xyTraceLoop zf _ _,?_,hit⟩
    change PlanInv D Q f (i+1) (z.reg 58) (z.reg 57)
    rw [z58,z57]
    exact h.step above rfl rfl rfl
  obtain ⟨t,z,run,_,cost,_,_,_,zf,h,wit⟩ :=
    exec_range_bounds P X Y (dropTape tape 4) u body I (fun _ => 0) (fun _ => 450)
      (cur := 38) (last := 39) (one := 1) (base := 1) (m := treeRounds Q)
      (by decide) (by decide) (by omega) (by omega) u38 (by omega) (keep.base base).2.1
      init body_ok
  rw [rangeCost_const] at cost
  exact ⟨4+t,by omega,z,.seq setup run,zf,PlanInv.finish h,wit⟩

end XYSort.RAM.WT
end

-- Solutions.TraceSeek
section
namespace XYSort.RAM.WT
open Filter
def traceSeek (b : Bool) := tracePlan (traceNode (askCmd b))

theorem traceSeek_safe (b : Bool) : ClockSafe (traceSeek b) :=
  tracePlan_safe (traceNode_safe (ask_safe b))

theorem traceSeek_det (b : Bool) : ClockDeterministic (traceSeek b) :=
  tracePlan_det (traceNode_det (ask_det b))

theorem traceSeek_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ) (A B : Fin n → ℕ),
      a ≤ n^5 → Ready s a q A B →
      ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ),
      H.card ≤ 72*(Lpar n)^22 → s.reg 51=p.1.val → s.reg 52=p.2.val →
      SearchTables s q A B b S H →
      let f := Trie.reprValues (sums A B) (modelBits n+3) b
      ∃ t ≤ 101000*(Nat.log 2 (Nat.log 2 n)+1), ∃ z, Exec P X Y tape (traceSeek b) s t z ∧
        TraceFixed s z ∧ z.reg 57=(Trie.seek (S.image f) (modelBits n+3) (f p) H).1 ∧
        Witness (Trie.ask (S.image f) (modelBits n+3) (f p)) (z.reg 63) (z.reg 57) := by
  filter_upwards [eventually_plan_size,modelBits_eventually,eventually_ge_atTop 120000000]
    with n hp bits hn
  intro P hf X Y tape s a q A B ha ready b S p H hH ri rj input f
  obtain ⟨small,bound,r39,dict,plan⟩ := input
  have ask : AskSpec (askCmd b) (Trie.ask (S.image f) (modelBits n+3) (f p)) s := ready.ask ha b S p ri rj small dict
  obtain ⟨size,steps,depths⟩ := hp H hH
  let Q := choiceSet n H
  change 3^(treeRounds Q+2) ≤ n at size
  change treeRounds Q ≤ 201*(Nat.log 2 (Nat.log 2 n)+1) at steps
  have room := radix_power_lt P n (a := 70) (by omega)
  have wide : 2*(modelBits n+3+1)<radix P n := by
    have h2 : 3*n^2 ≤ n^70 := by
      rw [show 70=68+2 by decide,Nat.pow_add]
      exact Nat.mul_le_mul_right _ ((show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
    have big : 9 ≤ n^2 := by exact Nat.pow_le_pow_left (by omega : 3 ≤ n) 2
    have := bits.1
    omega
  have rounds : treeRounds Q+1<radix P n := by
    have two := Nat.lt_two_pow_self (n := treeRounds Q+2)
    have three : 2^(treeRounds Q+2) ≤ 3^(treeRounds Q+2) := Nat.pow_le_pow_left (by decide) _
    omega
  obtain ⟨u,hu,z,run,fixed,val,witness⟩ := tracePlan_correct P X Y tape s (modelBits n+3) Q
    (Trie.ask (S.image f) (modelBits n+3) (f p)) _ hn hf ready.base (traceNode_correct ask)
    plan r39 depths (fun k hk => ask_none _ _ hk)
    (fun k => (encode_ask_le _ _ _ k).trans_lt (by omega)) wide (by omega) rounds
  exact ⟨u,by omega,z,run,fixed,val,witness⟩

open Finset Trie in
theorem witness_hit {S : Finset ℕ} {D x k r : ℕ}
    (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) (ne : S.Nonempty)
    (h : Witness (ask S D x) k r) : ask S D x k = some r := by
  rcases h with ⟨rfl,rfl⟩ | h
  · obtain ⟨z,hz,best⟩ := exists_max_image S (lcp D x) ne
    rw [ask_eq bound hx hz best,lookup_eq_some]
    have h0 : 0 ∈ nodes S D z := by simp [nodes]
    have hd : D ∈ nodes S D z := by simp [nodes]
    obtain ⟨p,_,_⟩ := path_spec _ h0 hd (fun _ h => node_bound h)
    obtain ⟨j,k,hp,hk⟩ := p.cover 0 (Nat.zero_le _)
    refine ⟨Nat.zero_le _,⟨j,k,hp,?_⟩,h0,le_rfl,fun _ _ _ => Nat.zero_le _⟩
    have le := (mem_Ico.mp hk).1
    omega
  · exact h

theorem traceSeek_hit :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ) (A B : Fin n → ℕ),
      a ≤ n^5 → Ready s a q A B →
      ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ),
      H.card ≤ 72*(Lpar n)^22 → s.reg 51=p.1.val → s.reg 52=p.2.val →
      SearchTables s q A B b S H → (∀ p, sums A B p < 2^modelBits n) → S.Nonempty →
      let f := Trie.reprValues (sums A B) (modelBits n+3) b
      ∃ t ≤ 101000*(Nat.log 2 (Nat.log 2 n)+1), ∃ z, Exec P X Y tape (traceSeek b) s t z ∧
        TraceFixed s z ∧ z.reg 57=(Trie.seek (S.image f) (modelBits n+3) (f p) H).1 ∧
        Trie.ask (S.image f) (modelBits n+3) (f p) (z.reg 63)=some (z.reg 57) ∧
        z.reg 63 ≤ z.reg 57 ∧ z.reg 57 ≤ modelBits n+3 := by
  filter_upwards [traceSeek_correct] with n run
  intro P hf X Y tape s a q A B ha ready b S p H hH ri rj input sz ne f
  obtain ⟨t,ht,z,ex,fixed,dep,w⟩ := run P hf X Y tape s a q A B ha ready b S p H hH ri rj input
  have fits (y : Cell n) : f y < 2^(modelBits n+3) := by
    unfold f Trie.reprValues
    cases b
    · exact (sz y).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact shifted_fits (sz y)
  have bound (y : ℕ) (hy : y ∈ S.image f) : y < 2^(modelBits n+3) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact fits i
  have hit := witness_hit bound (fits p) (ne.image f) w
  have lim := encode_ask_le (S.image f) (modelBits n+3) (f p) (z.reg 63)
  rw [hit,encode] at lim
  exact ⟨t,ht,z,ex,fixed,dep,hit,(Trie.ask_laws bound (fits p)).above _ _ hit,
    Nat.le_of_succ_le_succ lim⟩

end XYSort.RAM.WT
end

-- Solutions.FourRanks
section
namespace XYSort.RAM.WT
def copy4Ops : List Prim :=
  [.load 2 65, .bin 6 .add 65 1, .load 3 6, .bin 6 .add 6 1, .load 4 6,
   .bin 6 .add 6 1, .load 5 6, .store 70 2, .bin 6 .add 70 1, .store 6 3,
   .bin 6 .add 6 1, .store 6 4, .bin 6 .add 6 1, .store 6 5]

def copy4 : Cmd := straight copy4Ops

theorem copy4_safe : ClockSafe copy4 := by rfl

theorem copy4_det : ClockDeterministic copy4 := by rfl

theorem copy4_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src dst : ℕ)
    (regs : s.reg 65=src ∧ s.reg 70=dst) (base : MS.Base n s)
    (rs : src+4 < radix P n) (rd : dst+4 < radix P n)
    (fit : ∀ j<4, s.mem (src+j)<radix P n) :
    ∃ t ≤ 30, ∃ z, Exec P X Y tape copy4 s t z ∧ MS.Stable s z 37 ∧ MS.Frame s z dst 4 ∧
      ∀ j<4, z.mem (dst+j) = s.mem (src+j) := by
  let z := calculate P X Y tape s copy4Ops
  have f0 : s.mem src<radix P n := fit 0 (by decide)
  have f1 := fit 1 (by decide)
  have f2 : s.mem (src+1+1)<radix P n := fit 2 (by decide)
  have f3 : s.mem (src+1+1+1)<radix P n := fit 3 (by decide)
  have writes (i : ℕ) : z.mem i =
      if i=dst+1+1+1 then s.mem (src+1+1+1)
      else if i=dst+1+1 then s.mem (src+1+1)
      else if i=dst+1 then s.mem (src+1)
      else if i=dst then s.mem src else s.mem i := by
    simp (config := {decide := true}) only [z,copy4Ops,calculate,Prim.eval,
      Data.store,Data.write,Op.eval,if_true,if_false,regs.1,regs.2,base.2.1,
      Nat.mod_eq_of_lt (show src+1<radix P n by omega),
      Nat.mod_eq_of_lt (show src+1+1<radix P n by omega),
      Nat.mod_eq_of_lt (show src+1+1+1<radix P n by omega),
      Nat.mod_eq_of_lt (show dst+1<radix P n by omega),
      Nat.mod_eq_of_lt (show dst+1+1<radix P n by omega),
      Nat.mod_eq_of_lt (show dst+1+1+1<radix P n by omega),
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3]
  refine ⟨14,by decide,z,straight_exec P X Y copy4Ops tape s,?_,?_,?_⟩
  · intro j hj
    simp only [z,copy4Ops,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
      show j≠6 by omega]
  · intro i hi
    rw [writes,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · intro j hj
    rw [writes]
    split_ifs <;> congr 1 <;> omega

end XYSort.RAM.WT
end

-- Solutions.LabelSort
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
theorem sample_size_bound (x : Cell n → Fin d) : sampleSize x ≤ n^2 := by
  simpa [sampleSize,Cell,Fintype.card_prod,pow_two] using
    card_le_univ (univ.filter fun p => x p = 0)

end XYSort.RAM.Label
end

-- Solutions.GuessedProbes
section
namespace XYSort.RAM.Locate
open Bucket
variable {n d : ℕ} [NeZero d]
/-- The sorted sample already in RAM is the canonical sample array indexed
by the number of preceding sample entries. -/
theorem sample_mem {s : ℕ} (X Y : Fin n → ℝ) (x : Cell n → Fin d) (E : Fin s → Cell n)
    (z : Data) (b : ℕ) (mono : StrictMono (trueRank X Y ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (mem : ∀ i, z.mem (b+i.val) = (indexCell n (E i)).val) :
    Sample X Y x z b ∧ sampleSize x = s := by
  have size := (enum_size mono all).symm
  refine ⟨?_,size⟩
  intro i
  let j := Fin.cast size i
  obtain ⟨hs,hr⟩ := sampleEntry_spec x (trueRank X Y) (trueRank_inj X Y) i
  have eq : E j = sampleEntry x (trueRank X Y) (trueRank_inj X Y) i := by
    apply sampleRank_inj (trueRank_inj X Y) ((all _).mpr ⟨j,rfl⟩) hs
    rw [enum_rank mono all,hr]
    rfl
  rw [← eq]
  exact mem j

end XYSort.RAM.Locate
end

-- Solutions.FuelSetup
section
namespace XYSort.RAM
variable {n : ℕ}
private theorem ceil_succ (hn : 0 < n) : Nat.clog 2 (n+1) = Nat.log 2 n + 1 := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  · exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn.ne'))

theorem fuelTime_bound (hn : 0 < n) : fuelTime n ≤ 100*n^2 := by
  have le : Nat.clog 2 (Nat.log 2 n + 1) ≤ Nat.clog 2 (n+1) :=
    Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.log_le_self _ _))
  rw [ceil_succ hn] at le
  have lt := Nat.log_lt_self 2 hn.ne'
  have sq : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hn
  unfold fuelTime logTime
  rw [ceil_succ hn]
  omega

variable (P : Program)
private theorem fuel_space (C : ℕ) (hn : 0 < n) (hf : 15 ≤ P.factor)
    (hc : 0 < C) (hC : 100*C < 2^(P.factor-5)) :
    2*n+1 < radix P n ∧ C < radix P n ∧ C*budget n+1 < radix P n := by
  have cap : 100*C*n^3 < radix P n := by
    calc
      _ ≤ (n+1)^(P.factor-5) * (n+1)^3 := Nat.mul_le_mul
        (hC.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+1) _))
        (Nat.pow_le_pow_left (Nat.le_succ n) _)
      _ = (n+1)^(P.factor-5+3) := (pow_add _ _ _).symm
      _ ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ < _ := radix_lower P n
  have b : budget n ≤ n^3 := by
    rw [budget,pow_succ n 2]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt
      ((Nat.log_le_self 2 (Nat.log 2 n)).trans_lt (Nat.log_lt_self 2 hn.ne')))
  have bc := Nat.mul_le_mul_left C b
  have l₁ : C ≤ C * n^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)
  have l₂ : n ≤ C * n^3 :=
    (show n ≤ n^3 by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 3)).trans
      (Nat.le_mul_of_pos_left _ hc)
  rw [Nat.mul_assoc] at cap
  omega

variable (X Y : Fin n → ℝ)
private theorem exec_fuelFloor (tape : ℕ → Fin (radix P n)) (s : Data)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1)
    (h5 : s.reg 5 = Nat.clog 2 (Nat.log 2 n + 1)) (one : 1 < radix P n) :
    ∃ z, Exec P X Y tape fuelFloor s 2 z ∧ z.reg 0 = n ∧ z.reg 3 = 1 ∧
      z.reg 5 = Nat.log 2 (Nat.log 2 n) + 1 ∧ z.mem = s.mem := by
  have eq : max 1 (s.reg 5) = Nat.log 2 (Nat.log 2 n) + 1 := by
    rw [h5]
    by_cases h : Nat.log 2 n = 0
    · rw [h]; decide
    · rw [ceil_succ (Nat.pos_of_ne_zero h)]
      omega
  by_cases h : s.reg 5 ≤ s.reg 3
  · refine ⟨s.write (radix P n) 5 1,.ifTrue h (.prim _),h0,h3,?_,rfl⟩
    change 1 % radix P n = _
    rw [Nat.mod_eq_of_lt one]
    omega
  · exact ⟨s,.ifFalse h .skip,h0,h3,by omega,rfl⟩

private theorem exec_fuelFinish (tape : ℕ → Fin (radix P n)) (s : Data) (C : ℕ)
    (hc : 0 < C) (fit : C < radix P n) (space : C*budget n+1 < radix P n)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = Nat.log 2 (Nat.log 2 n) + 1) :
    ∃ z, Exec P X Y tape (straight (fuelFinish C)) s 6 z ∧ z.reg 0 = n ∧
      z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧ z.mem = s.mem ∧
      z.reg 41+1 < radix P n := by
  have one : 1 < radix P n := by omega
  have inp : n < radix P n := input_fits P
  have hb : budget n < radix P n :=
    (Nat.le_mul_of_pos_left _ hc).trans_lt (by omega)
  have sq : n*n < radix P n := by
    rw [← pow_two]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt hb
  have total : C*budget n < radix P n := by omega
  rw [budget,pow_two] at hb total space ⊢
  refine ⟨_,straight_exec P X Y (fuelFinish C) tape s,?_⟩
  simp (config := {decide := true}) only [fuelFinish,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,h3,h5,mul_one,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt inp,
    Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt sq,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt total,
    space,and_self]

/-- The allowance is exact for every positive input length. Neither the
execution time nor the output registers depend on the tape. -/
theorem exec_fuelSetup (tape : ℕ → Fin (radix P n)) (C : ℕ)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C) (hC : 100*C < 2^(P.factor-5)) :
    ∃ z, Exec P X Y tape (fuelSetup C) (initial n) (fuelTime n) z ∧
      z.reg 0 = n ∧ z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧
      z.mem = (initial n).mem ∧ z.reg 41+1 < radix P n ∧ fuelTime n ≤ 100*n^2 := by
  obtain ⟨cap,fit,space⟩ := fuel_space P C hn hf hc hC
  have one : 1 < radix P n := by omega
  have arg : n+1 < radix P n := by omega
  have s₁ : 2^(Nat.clog 2 (n+1))+1 < radix P n := by
    rw [ceil_succ hn,pow_succ']
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn.ne')) 1).trans_lt cap
  have s₂ : 2^(Nat.clog 2 (Nat.log 2 n+1))+1 < radix P n :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.log_le_self 2 n)))) 1).trans_lt s₁
  let r := calculate P X Y tape (initial n) fuelInit
  have r0 : r.reg 0 = n := rfl
  have r1 : r.reg 1 = n+1 := by
    simp [r,fuelInit,calculate,Prim.eval,Data.write,Op.eval,initial,start,
      Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt arg]
  have r3 : r.reg 3 = 1 := Nat.mod_eq_of_lt one
  let t₁ := dropTape tape 2
  obtain ⟨a,log₁,a5,areg,am⟩ := exec_logSetup P X Y t₁ r r1 r3 s₁
  have a0 := (areg 0 (by decide) (by decide)).trans r0
  have a3 := (areg 3 (by decide) (by decide)).trans r3
  let t₂ := dropTape t₁ (logTime (n+1))
  let b := a.write (radix P n) 1 (a.reg 5 * a.reg 3)
  have mov : Exec P X Y t₂ (.bin 1 .mul 5 3) a 1 b := .prim _
  have b1 : b.reg 1 = Nat.log 2 n + 1 := by
    have le : Nat.log 2 n + 1 < radix P n :=
      (Nat.succ_le_succ (Nat.log_le_self _ _)).trans_lt arg
    simp [b,Data.write,a5,a3,ceil_succ hn,Nat.mod_eq_of_lt le]
  let t₃ := dropTape t₂ 1
  obtain ⟨u,log₂,u5,ureg,um⟩ := exec_logSetup P X Y t₃ b b1 a3 s₂
  let t₄ := dropTape t₃ (logTime (Nat.log 2 n+1))
  obtain ⟨v,adj,v0,v3,v5,vm⟩ := exec_fuelFloor P X Y t₄ u
    ((ureg 0 (by decide) (by decide)).trans a0)
    ((ureg 3 (by decide) (by decide)).trans a3) u5 one
  obtain ⟨z,fin,z0,z40,z41,z42,zm,zfit⟩ :=
    exec_fuelFinish P X Y (dropTape t₄ 2) v C hc fit space v0 v3 v5
  exact ⟨z,.seq (straight_exec P X Y fuelInit tape (initial n))
    (.seq log₁ (.seq mov (.seq log₂ (.seq adj fin)))),z0,z40,z41,z42,
    zm.trans (vm.trans (um.trans am)),zfit,fuelTime_bound hn⟩

end XYSort.RAM
end

-- Solutions.ReplayFixed
section
namespace XYSort.RAM
def Prim.fixed : Prim → Bool
  | .random _ => false
  | _ => true

def Cmd.fixed : Cmd → Bool
  | .skip => true
  | .prim p => p.fixed
  | .seq a b | .ifLE _ _ a b => a.fixed && b.fixed
  | .whileLE _ _ a => a.fixed

variable {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a : Data}
theorem Exec.replayFixed (h : Exec P X Y tape body s t a) (det : body.fixed = true)
    (other : ℕ → Fin (radix P n)) : Exec P X Y other body s t a := by
  induction h generalizing other with
  | skip => exact .skip
  | prim p =>
    cases p <;> first | contradiction | exact .prim _
  | seq _ _ first second =>
    exact .seq (first (Bool.and_eq_true_iff.mp det).1 other)
      (second (Bool.and_eq_true_iff.mp det).2 _)
  | ifTrue h _ ih =>
    exact .ifTrue h (ih (Bool.and_eq_true_iff.mp det).1 _)
  | ifFalse h _ ih =>
    exact .ifFalse h (ih (Bool.and_eq_true_iff.mp det).2 _)
  | whileFalse h => exact .whileFalse h
  | whileTrue h _ _ ih loop =>
    exact .whileTrue h (ih det _) (loop det _)

theorem clock_fixed (h : ClockDeterministic body) : (clockCore body).fixed = true := by
  induction body with
  | skip => rfl
  | prim p => cases p <;> first | contradiction | rfl
  | seq a b ah bh =>
    exact Bool.and_eq_true_iff.mpr ⟨ah (Bool.and_eq_true_iff.mp h).1,bh (Bool.and_eq_true_iff.mp h).2⟩
  | ifLE _ _ a b ah bh =>
    have d := (Bool.and_eq_true_iff.mp h).2
    exact Bool.and_eq_true_iff.mpr ⟨ah (Bool.and_eq_true_iff.mp d).1,bh (Bool.and_eq_true_iff.mp d).2⟩
  | whileLE _ _ a ah =>
    simp [clockCore,clockLoop,Cmd.fixed,Prim.fixed,ah (Bool.and_eq_true_iff.mp h).2]

end XYSort.RAM
end

-- Solutions.RestartAfter
section
namespace XYSort.RAM
namespace Restart
/-- Registers whose values are known after a command. Across a branch or
loop, retain only those already defined on entry. -/
private def known : Cmd → List ℕ → List ℕ
  | .prim (.const d _), J | .prim (.bin d _ _ _), J => d :: J
  | .seq a b, J => known b (known a J)
  | _, J => J

private theorem kept {i : ℕ} (c : Cmd) (J : List ℕ) (h : i ∈ J) : i ∈ known c J := by
  induction c generalizing J with
  | prim p => cases p <;> simp [known,h]
  | seq a b ia ib => exact ib _ (ia J h)
  | _ => exact h

/-- Check that all source registers are initialized and that no
instruction touches the stored samples or their two metadata registers. -/
private def localCode : Cmd → List ℕ → Bool
  | .skip, _ => true
  | .prim (.const d _), _ => d != 32 && d != 33
  | .prim (.bin d _ x y), J => (d != 32 && d != 33) && (decide (x ∈ J) && decide (y ∈ J))
  | .prim _, _ => false
  | .seq a b, J => localCode a J && localCode b (known a J)
  | .ifLE x y a b, J =>
    (decide (x ∈ J) && decide (y ∈ J)) && (localCode a J && localCode b J)
  | .whileLE x y a, J => (decide (x ∈ J) && decide (y ∈ J)) && localCode a J

private def Match (J : List ℕ) (s a : Data) := ∀ j ∈ J, a.reg j = s.reg j

private def Saved (a b : Data) :=
  b.mem = a.mem ∧ b.reg 32 = a.reg 32 ∧ b.reg 33 = a.reg 33

private theorem Saved.trans {a b c : Data} (h : Saved a b) (g : Saved b c) : Saved a c :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.trans h.2.2⟩

private theorem match_write {J : List ℕ} {s a : Data} (h : Match J s a) (d B v : ℕ)
    (hd : d ≠ 32 ∧ d ≠ 33) :
    Match (d :: J) (s.write B d v) (a.write B d v) ∧ Saved a (a.write B d v) := by
  refine ⟨?_,rfl,if_neg hd.1.symm,if_neg hd.2.symm⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · simp [Data.write]
  · simp [Data.write,h i hi]

private theorem transfer {n t : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {cmd : Cmd} {s z a : Data} {J : List ℕ}
    (e : Exec P X Y tape cmd s t z) (good : localCode cmd J = true) (h : Match J s a) :
    ∃ b, Exec P X Y tape cmd a t b ∧ Match (known cmd J) z b ∧ Saved a b := by
  induction e generalizing a J with
  | skip => exact ⟨_,.skip,h,rfl,rfl,rfl⟩
  | prim p =>
    refine ⟨_,.prim p,?_⟩
    cases p <;> simp only [localCode,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,
      Bool.false_eq_true] at good
    case const => exact match_write h _ _ _ good
    case bin d op i j =>
      simp only [Prim.eval,h i good.2.1,h j good.2.2]
      exact match_write h _ _ _ good.1
  | seq _ _ first rest =>
    obtain ⟨g₁,g₂⟩ := (Bool.and_eq_true _ _).mp good
    obtain ⟨b,eb,hb,sb⟩ := first g₁ h
    obtain ⟨c,ec,hc,sc⟩ := rest g₂ hb
    exact ⟨_,.seq eb ec,hc,sb.trans sc⟩
  | @ifTrue _ x y yes no _ _ _ guard _ ih =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨b,eb,hb,sb⟩ := ih good.2.1 h
    have g : a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.ifTrue g eb,fun j hj => hb j (kept yes J hj),sb⟩
  | @ifFalse _ x y yes no _ _ _ guard _ ih =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨b,eb,hb,sb⟩ := ih good.2.2 h
    have g : ¬a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.ifFalse g eb,fun j hj => hb j (kept no J hj),sb⟩
  | @whileFalse _ x y _ _ guard =>
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at good
    have g : ¬a.reg x ≤ a.reg y := by rw [h x good.1.1,h y good.1.2]; exact guard
    exact ⟨_,.whileFalse g,h,rfl,rfl,rfl⟩
  | @whileTrue _ x y body _ _ _ _ _ guard _ _ first rest =>
    have ok := good
    simp only [localCode,Bool.and_eq_true,decide_eq_true_eq] at ok
    have g : a.reg x ≤ a.reg y := by rw [h x ok.1.1,h y ok.1.2]; exact guard
    obtain ⟨b,eb,hb,sb⟩ := first ok.2 h
    obtain ⟨c,ec,hc,sc⟩ := rest (a := b) good (fun j hj => hb j (kept body J hj))
    exact ⟨_,.whileTrue g eb ec,hc,sb.trans sc⟩

end Restart
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
/-- Reuse the exact allowance calculation starting in any state of the
sampling program with its input length still available. -/
theorem exec_fuel_after (tape : ℕ → Fin (radix P n)) (s : Data) (C : ℕ)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (hc : 0 < C) (hC : 100*C < 2^(P.factor-5))
    (hs : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (fuelSetup C) s (fuelTime n) z ∧
      z.reg 0 = n ∧ z.reg 40 = n ∧ z.reg 41 = C*budget n ∧ z.reg 42 = 1 ∧
      z.mem = s.mem ∧ z.reg 41+1 < radix P n ∧ fuelTime n ≤ 100*n^2 ∧
      z.reg 32 = s.reg 32 ∧ z.reg 33 = s.reg 33 := by
  obtain ⟨a,run,a0,a40,a41,a42,_,space,bound⟩ := exec_fuelSetup P X Y tape C hn hf hc hC
  have init : Restart.Match [0] (initial n) s := by
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact hs
  obtain ⟨z,run',agree,mem,r32,r33⟩ := Restart.transfer run rfl init
  have eq := agree 41 (of_decide_eq_true rfl)
  exact ⟨z,run',(agree 0 (of_decide_eq_true rfl)).trans a0,(agree 40 (of_decide_eq_true rfl)).trans a40,
    eq.trans a41,(agree 42 (of_decide_eq_true rfl)).trans a42,mem,by rwa [eq],bound,r32,r33⟩

end XYSort.RAM
end

-- Solutions.WholeMachine
section
namespace XYSort.RAM
open Finset Filter
variable {n : ℕ}
theorem Analyzed.regs {X Y : Fin n → ℝ} {k : ℕ} {s : Data} (h : Analyzed X Y k s) :
    s.reg 0 = n ∧ s.reg 32 = sampleLength n ∧ s.reg 33 = scales n := by
  obtain ⟨_,h0,h32,h33,_⟩ := h
  exact ⟨h0,h32,h33⟩

end XYSort.RAM
end

-- Solutions.IndexedTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
theorem Model.length_nat {X Y : Fin n → ℝ} {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (h : Model X Y x A B) (p : Cell n) :
    WT.sums (toListNat A) (toListNat B) p < 2^modelBits n := by
  have u := (h.pos p.1).1
  have v := (h.pos p.2).2
  have w := h.length p
  unfold intVals val at w
  unfold WT.sums toListNat
  omega

theorem index_below {n a : ℕ} (hn : 120000000 ≤ n) (ha : a ≤ n^5) :
    WT.nextFree n a ≤ n^6 := by
  have h : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 3000000000≤2000^3).trans (Nat.pow_le_pow_left (by omega : 2000≤n) 3))
  have v : 2*n^5 ≤ n^6 := by rw [pow_succ' n 5]; exact Nat.mul_le_mul_right _ (by omega)
  have := WT.dual_space (a:=a) hn
  omega

end XYSort.RAM.Endpt
end

-- Solutions.BlockIndex
section
namespace XYSort.RAM.Endpt
open Finset Filter Signed Cross
variable {n d M : ℕ} [NeZero d]
theorem Model.sums {X Y : Fin n → ℝ} {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (h : Model X Y x A B) : WT.sums (toListNat A) (toListNat B) = intVals A B := by
  funext p
  have u := (h.pos p.1).1
  have v := (h.pos p.2).2
  unfold WT.sums toListNat intVals val
  omega

end XYSort.RAM.Endpt
end

-- Solutions.RankCover
section
namespace XYSort.RAM.Endpt
open Finset
variable {n d : ℕ} [NeZero d]
def dst (n : ℕ) (p : Cell n) (b col : Bool) :=
  1+37*n^2+16*(indexCell n p).val+(if col then 8 else 0)+(if b then 4 else 0)

noncomputable def partGuesses (x : Cell n → Fin d) (X Y : Fin n → ℝ) (A B : Fin n → ℤ)
    (p : Cell n) (b col : Bool) :=
  oneSearch (chosenCells x) (Trie.reprValues (intVals A B) (modelBits n+3) b)
    (modelBits n+3) (Trie.reprValues (intVals A B) (modelBits n+3) b p)
      (selectedScales x X Y A B col p)

theorem Cover4.mono {s : Data} {a : ℕ} {G H : Finset (Cell n)} {rank : Cell n → ℕ}
    (h : Cover4 s a n G rank) (sub : H ⊆ G) : Cover4 s a n H rank :=
  ⟨h.1, fun i hi => h.2 i (sub hi)⟩

theorem Cover4.move {s z : Data} {a : ℕ} {G : Finset (Cell n)} {rank : Cell n → ℕ}
    (h : Cover4 s a n G rank) (same : ∀ j < 4, z.mem (a+j) = s.mem (a+j)) :
    Cover4 z a n G rank := by
  refine ⟨fun j hj => (same _ hj).trans_lt (h.1 _ hj),?_⟩
  intro i hi
  obtain ⟨j,hj,eq⟩ := h.2 _ hi
  exact ⟨j,hj,(same j hj).trans eq⟩

theorem partGuesses_union (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (p : Cell n) :
    guesses x A B (modelBits n)
      (scaleRecords x (trueRank X Y) A B (Lpar n) (modelBits n)) (Lpar n) p =
      (partGuesses x X Y A B p false false ∪ partGuesses x X Y A B p true false) ∪
      (partGuesses x X Y A B p false true ∪ partGuesses x X Y A B p true true) := rfl

theorem rankData_of_cover (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (s : Data) (h0 : s.reg 0=n) (h32 : s.reg 32=sampleSize x)
    (sample : Locate.Sample X Y x s (1+4*n^2)) (model : Model X Y x A B)
    (cover : ∀ p b col, Cover4 s (dst n p b col) n (partGuesses x X Y A B p b col)
      (sampleRank x (trueRank X Y))) : RankData X Y s := by
  obtain ⟨_,_,E,exc,near⟩ := model.guess
  let g := fun j => s.mem (1+37*n^2+j)
  refine ⟨d,inferInstance,x,E,g,h0,h32,sample,fun _ _ => rfl,?_,exc,?_,model.small⟩
  · intro i hi
    let p := (indexCell n).symm ⟨i/16,by omega⟩
    have eq : 16*(indexCell n p).val + i%16 = i := by
      simp only [p,Equiv.apply_symm_apply]
      omega
    have locate : ∃ b col, ∃ j < 4, 1+37*n^2+i = dst n p b col+j := by
      rcases lt_or_ge (i%16) 8 with h|h
      · rcases lt_or_ge (i%16) 4 with h'|h'
        · exact ⟨false,false,i%16,h',by simp only [dst,Bool.false_eq_true,if_false]; omega⟩
        · exact ⟨true,false,i%16-4,by omega,by simp only [dst,Bool.false_eq_true,if_false,if_true]; omega⟩
      · rcases lt_or_ge (i%16) 12 with h'|h'
        · exact ⟨false,true,i%16-8,by omega,by simp only [dst,Bool.false_eq_true,if_false,if_true]; omega⟩
        · exact ⟨true,true,i%16-12,by omega,by simp only [dst,if_true]; omega⟩
    obtain ⟨b,col,j,hj,addr⟩ := locate
    unfold g
    rw [addr]
    exact (cover p b col).1 j hj
  · intro p hp
    obtain ⟨q,hq,low,high⟩ := near p hp
    rw [partGuesses_union] at hq
    have occur : ∃ b col, q ∈ partGuesses x X Y A B p b col := by
      simp only [mem_union] at hq
      rcases hq with ((h|h)|(h|h))
      · exact ⟨false,false,h⟩
      · exact ⟨true,false,h⟩
      · exact ⟨false,true,h⟩
      · exact ⟨true,true,h⟩
    obtain ⟨b,col,h⟩ := occur
    obtain ⟨j,hj,read⟩ := (cover p b col).2 q h
    let k := (if col then 8 else 0)+(if b then 4 else 0)+j
    have hk : k < 16 := by unfold k; split_ifs <;> omega
    have location : 1+37*n^2+(16*(indexCell n p).val+k) = dst n p b col+j := by
      simp only [dst,k,Nat.add_assoc]
    refine ⟨k,hk,?_⟩
    dsimp only [g]
    rw [location,read]
    exact ⟨low,high⟩

end XYSort.RAM.Endpt
end

-- Solutions.PacketPass
section
namespace XYSort.RAM.Endpt
open MS WT Filter
variable {n : ℕ}
def Keep (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 74≤j → z.reg j=s.reg j

theorem Keep.trans {s y z : Data} (h : Keep s y) (g : Keep y z) : Keep s z :=
  fun i hi => (g i hi).trans (h i hi)

def emitPacket (b : Bool) := Cmd.seq (traceSeek b) (.seq (readPacket b) copy4)

theorem emitPacket_safe (b : Bool) : ClockSafe (emitPacket b) :=
  Bool.and_eq_true_iff.mpr ⟨traceSeek_safe b,Bool.and_eq_true_iff.mpr ⟨readPacket_safe b,copy4_safe⟩⟩

theorem emitPacket_det (b : Bool) : ClockDeterministic (emitPacket b) :=
  Bool.and_eq_true_iff.mpr ⟨traceSeek_det b,Bool.and_eq_true_iff.mpr ⟨readPacket_det b,copy4_det⟩⟩

theorem record_bound {base q D k v : ℕ} (hk : k ≤ D) (hq : 0<q) :
    recordBase base q k (v%q)+13 ≤ base+13*((D+1)*q) := by
  have h := Nat.mul_le_mul_right q (show k+1 ≤ D+1 by omega)
  rw [Nat.succ_mul k] at h
  have := Nat.mod_lt v hq
  unfold recordBase
  omega

set_option maxHeartbeats 1200000 in
theorem emitPacket_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ) (A B : Fin n → ℕ),
      a ≤ n^5 → WT.Ready s a q A B →
      ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ) (rank : Cell n → ℕ),
      H.card ≤ 72*(Lpar n)^22 → s.reg 51=p.1.val → s.reg 52=p.2.val →
      SearchTables s q A B b S H → (∀ p, sums A B p < 2^modelBits n) → S.Nonempty →
      let D := modelBits n+3
      let f := Trie.reprValues (sums A B) D b
      s.reg 64+13*((D+1)*q)<n^70 → s.reg 70+4<n^70 → Payload s (s.reg 64) q D S f rank →
      ∃ t ≤ 101540*(Nat.log 2 (Nat.log 2 n)+1), ∃ z,
        Exec P X Y tape (emitPacket b) s t z ∧ Keep s z ∧ Frame s z (s.reg 70) 4 ∧
        Cover4 z (s.reg 70) n (oneSearch S f D (f p) H) rank := by
  filter_upwards [traceSeek_hit,eventually_ge_atTop 120000000] with n search hn
  intro P hf X Y tape s a q A B ha ok b S p H rank hH ri rj tbl sz ne D f space output payload
  have room := radix_power_lt P n (a:=70) (by omega)
  have nr := (Nat.pow_le_pow_right (by omega : 0<n) (show 2≤70 by decide)).trans_lt room
  obtain ⟨u,hu,w,ew,sw,dep,hit,kr,hr⟩ :=
    search P hf X Y tape s a q A B ha ok b S p H hH ri rj tbl sz ne
  let k := w.reg 63
  let r := w.reg 57
  have hk : k ≤ D := kr.trans hr
  let v := prefixBits D k (f p)
  obtain ⟨y,hy,hy',ey⟩ := Trie.ask_witness hit
  have record : ((k,v),r) ∈ Trie.dictionary (S.image f) D :=
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨y,hy,rfl⟩,Finset.mem_biUnion.mpr ⟨r,hy',ey⟩⟩
  obtain ⟨j,hj,node,edge,mem,slots⟩ := payload k hk v r record
  have rw64 := sw.2 64 (by decide)
  have rw70 := sw.2 70 (by decide)
  have size : recordBase (s.reg 64) q k (v%q)+13 < radix P n :=
    (record_bound hk ok.pos).trans_lt (space.trans room)
  have rw : WT.Ready w a q A B := ok.move (fun i _ => congrFun sw.1 i) (fun i hi => sw.2 i (by omega))
  obtain ⟨t,ht,d,ed,sd,src⟩ := rw.resolve P X Y (dropTape tape u) hn hf ha b p j k r hk hr
    ((sw.2 51 (by decide)).trans ri) ((sw.2 52 (by decide)).trans rj) rfl rfl
    (by rw [rw64]; exact size) (by rw [rw64,sw.1]; exact mem)
  rw [rw64] at src
  let code := Trie.packetCode D r (f j) (f p)
  let ptr := recordBase (s.reg 64) q k (v%q)
  have bound (i : Cell n) (_hi : i∈S) : f i < 2^D := by
    cases b
    · exact (sz i).trans_le (Nat.pow_le_pow_right (by decide) (by unfold D; omega))
    · exact shifted_fits (sz i)
  have sub : oneSearch S f D (f p) H ⊆ Trie.packet S f D r (f j) code := by
    unfold oneSearch requestDepth
    change r = (Trie.seek (S.image f) D (f p) H).1 at dep
    rw [← dep]
    exact Trie.packet_cover bound hj node edge
  have hc : code<3 := Trie.packetCode_bound _ _ _ _
  have valid : r<D ∨ code=2 := by
    unfold code Trie.packetCode
    split
    · exact Or.inl (by tauto)
    · exact Or.inr rfl
  have result := (slots code hc valid).mono sub
  have limit : recordSlot ptr code+4<radix P n := by
    change ptr+13 < radix P n at size
    unfold recordSlot; omega
  have eq : d.mem=s.mem := sd.1.trans sw.1
  obtain ⟨l,hl,z,ez,stable,frame,copy⟩ := copy4_correct P X Y (dropTape (dropTape tape u) t)
    d (recordSlot ptr code) (s.reg 70) ⟨src,(sd.2 70 (by decide)).trans rw70⟩
    (sd.base rw.base) limit (output.trans room) (fun i hi => by rw [eq]; exact (result.1 i hi).trans nr)
  refine ⟨u+(t+l),by omega,z,.seq ew (.seq ed ez),?_,?_,?_⟩
  · intro i hi
    exact (stable i (by omega)).trans ((sd.2 i (by omega)).trans (sw.2 i (by omega)))
  · intro i hi; rw [frame i hi,eq]
  · refine ⟨fun i hi => ?_,?_⟩
    · rw [copy i hi,eq]; exact result.1 i hi
    intro i hi
    obtain ⟨k,hk,match'⟩ := result.2 i hi
    exact ⟨k,hk,(copy k hk).trans ((congrFun eq _).trans match')⟩

end XYSort.RAM.Endpt
end

-- Solutions.IndexSampleOrder
section
namespace XYSort.RAM.WT.CSort
open Bucket MS Endpt Trie
variable {n d a q : ℕ} [NeZero d] {P : Program} {X Y : Fin n → ℝ}
  {s z : Data} {x : Cell n → Fin d}
theorem model_cfg {A B : Fin n → ℤ} (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (hd : modelBits n+3 ≤ n^2) (h : Model X Y x A B) (ha : a ≤ n^5) :
    Cfg P a (toListNat A) (toListNat B) := by
  refine ⟨hn,hf,ha,hd,h.length_nat,?_⟩
  rw [h.sums]
  intro i j e
  apply h.inj
  have pos (p : Cell n) : 0≤val A B p := add_nonneg (h.pos p.1).1 (h.pos p.2).2
  have := pos i
  have := pos j
  unfold intVals at e
  omega

noncomputable def entries (x : Cell n → Fin d) (X Y : Fin n → ℝ) :=
  List.ofFn (sampleEntry x (trueRank X Y) (trueRank_inj X Y))

theorem entries_len (x : Cell n → Fin d) (X Y : Fin n → ℝ) :
    (entries x X Y).length=sampleSize x := List.length_ofFn

theorem entries_inj (x : Cell n → Fin d) (X Y : Fin n → ℝ) :
    Function.Injective (sampleEntry x (trueRank X Y) (trueRank_inj X Y)) := by
  intro i j eq
  exact Fin.ext ((sampleEntry_spec x _ (trueRank_inj X Y) i).2.symm.trans
    ((congrArg (sampleRank x (trueRank X Y)) eq).trans
      (sampleEntry_spec x _ (trueRank_inj X Y) j).2))

theorem entries_mem (p : Cell n) : p ∈ entries x X Y ↔ p ∈ chosenCells x := by
  simp only [entries,List.mem_ofFn,chosenCells,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (sampleEntry_spec x _ (trueRank_inj X Y) i).1
  · intro h
    let i : Fin (sampleSize x) := ⟨sampleRank x (trueRank X Y) p,sampleRank_lt_size _ h⟩
    exact ⟨i,sampleRank_inj (trueRank_inj X Y) (sampleEntry_spec x _ (trueRank_inj X Y) i).1 h
      (sampleEntry_spec x _ (trueRank_inj X Y) i).2⟩

theorem keys_of_sorted {A B : Fin n → ℕ} {l : List (Cell n)} (cfg : Cfg P a A B)
    (perm : l.Perm (entries x X Y)) (ord : Sorted (reals A) (reals B) l)
    (arr : Arr z (n^13) l) :
    ∃ y : ℕ → Cell n, (∀ b, SortedKeys (chosenCells x)
      (reprValues (sums A B) (modelBits n+3) b) (sampleSize x) y) ∧
      ∀ i < sampleSize x, z.mem (n^13+i)=(indexCell n (y i)).val := by
  have hn := cfg.big
  let zero : Fin n := ⟨0,by omega⟩
  let y (i : ℕ) := l.getD i (zero,zero)
  have eq (i : ℕ) (hi : i<l.length) : y i=l[i] := by
    simp only [y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have len := perm.length_eq.trans (entries_len x X Y)
  have distinct : l.Nodup := perm.symm.nodup (List.nodup_ofFn.mpr (entries_inj x X Y))
  refine ⟨y,?_,fun i hi => by rw [eq i (by omega)]; exact arr i _⟩
  intro b
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [eq i (by omega),←entries_mem (X:=X) (Y:=Y),←perm.mem_iff]
    exact List.getElem_mem _
  · intro p hp
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr ((entries_mem _).mpr hp))
    exact ⟨i,by omega,(eq i hi).trans e⟩
  intro i j ij hj
  have il : i<l.length := by omega
  have jl : j<l.length := by omega
  have le := (List.pairwise_iff_getElem.mp ord) i j il jl ij
  have ne : l[i]≠l[j] := fun h => ij.ne (distinct.getElem_inj_iff.mp h)
  have lt := (cfg.lt l[i] l[j]).mp (lt_of_le_of_ne le ((trueRank_inj _ _).ne ne))
  rw [eq i il,eq j jl]
  cases b
  · exact lt
  · exact Nat.add_lt_add_right lt _

def inverse (n : ℕ) := n^14+n^2+2

structure Room (n R : ℕ) : Prop where
  big : 120000000 ≤ n
  src : 1+53*n^2 < n^13
  index : n^6 ≤ n^13
  left : n^13+n^2 < n^14
  right : inverse n+n^2 < n^15
  top : n^15+n^2<n^16
  fit : n^16 < R

theorem room (P : Program) (n : ℕ) (hn : 120000000 ≤ n) (hf : 70≤P.factor) :
    Room n (radix P n) := by
  have mono (k : ℕ) (hk : 2≤k) : n^k+54*n^2 < n^(k+1) := by
    have m := Nat.pow_le_pow_right (show 0<n by omega) hk
    have le : 56*n^k ≤ n^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    have nn : n ≤ n^2 := Nat.le_self_pow (by decide) _
    omega
  have low := mono 12 (by decide)
  have l := mono 13 (by decide)
  have r := mono 14 (by decide)
  have t := mono 15 (by decide)
  have nn : n ≤ n^2 := Nat.le_self_pow (by decide) _
  norm_num at low l r t
  exact ⟨hn,by omega,Nat.pow_le_pow_right (by omega) (by decide),by omega,
    by unfold inverse; omega,by omega,radix_power_lt P n (by omega)⟩

theorem time_bound {m : ℕ} (hn : 120000000≤n) (hm : m=sampleLength n) :
    (2*((1000*ell n+248)*m)+16)*(Nat.log 2 m+1)+2+100*m+200 ≤ 20000*n^2 := by
  have hp := (width hn).1
  have h : ell n < 4*n := lt_trans Nat.lt_two_pow_self (width hn).2.1
  have hn' : n≤n^2 := Nat.le_self_pow (by decide) _
  have den : (ell n)^2 ≤ sampleDenom n := Nat.le_self_pow (by decide) _
  have le' : m ≤ n^2+1 := by rw [hm]; exact Nat.div_le_self _ _
  have le : m*(ell n)^2 ≤ n^2+1 := (Nat.mul_le_mul_left _ den).trans
    (by rw [hm]; exact Nat.div_mul_le_self _ _)
  have lg : Nat.log 2 m + 1 ≤ 2*ell n := by
    by_cases hz : m=0
    · simp [hz]; omega
    apply Nat.log_lt_of_lt_pow hz
    rw [mul_comm,pow_mul]
    have pow : 2*n≤2^(ell n) := Nat.le_pow_clog (by decide) _
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left pow _)
    rw [Nat.mul_pow]; omega
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m
      (show 1000*ell n+248 ≤ 1248*ell n by omega))) lg
  rw [show 2*(1248*ell n*m)*(2*ell n)=4992*(m*(ell n)^2) by ring] at h1
  rw [Nat.add_mul]
  omega

end XYSort.RAM.WT.CSort
end

-- Solutions.GapSort
section
namespace XYSort.RAM.Gap
open MS IDSort
variable {n m b C : ℕ} {ε : ℝ} {X Y : Fin n → ℝ} {E : Fin m → Cell n}
    {y : Fin m → Query b} {s z : Data} {P : Program}
def sortCmd := Cmd.seq compact (.seq (sortKey cmpCmd) (.bin 34 .add 24 9))

theorem sort_safe : ClockSafe sortCmd :=
  Bool.and_eq_true_iff.mpr ⟨compact_safe,Bool.and_eq_true_iff.mpr ⟨sortKey_safe cmp_safe,rfl⟩⟩

theorem sort_det : ClockDeterministic sortCmd :=
  Bool.and_eq_true_iff.mpr ⟨compact_det,Bool.and_eq_true_iff.mpr ⟨sortKey_det cmp_det,rfl⟩⟩

theorem Input.move (h : Input s E y) (hm : m≤n^2)
    (mem : ∀ j<1+5*n^2, z.mem j=s.mem j) : Input z E y := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [mem _ (by omega),h.dest]
  · rw [mem _ (by omega),h.cells]

theorem cmp_spec (cfg : Cfg P X Y ε C m) (E : Fin m → Cell n) (y : Fin m → Query b) :
    CmpSpec P X Y cmpCmd (@value n m b y X Y ε E) srcCode (1+5*n^2) 33 (fun s => Input s E y) := by
  refine ⟨fun i => i.val.isLt.trans_le cfg.size,fun h => h.move cfg.size,?_⟩
  intro tape s base input i j id jd
  let v := calculate P X Y tape s [.load 11 3,.load 12 2]
  have r (k : ℕ) (hk : keepReg k) : v.reg k=s.reg k := by
    unfold keepReg at hk
    simp only [v,calculate,Prim.eval,Data.write,show k≠11 by omega,show k≠12 by omega,if_false]
  have vb : Base n v := ⟨(r 0 (by unfold keepReg; decide)).trans base.1,
    (r 1 (by unfold keepReg; decide)).trans base.2.1,(r 9 (by unfold keepReg; decide)).trans base.2.2⟩
  have vin : Input v E y := ⟨input.dest,input.cells⟩
  have hi : v.reg 11=srcCode i := by
    change (s.mem (s.reg 3))%radix P n=_
    rw [id]
    exact Nat.mod_eq_of_lt (i.val.isLt.trans_le (cfg.size.trans
      (show n^2 ≤ radix P n by have := cfg.space; omega)))
  have hj : v.reg 12=srcCode j := by
    change (s.mem (s.reg 2))%radix P n=_
    rw [jd]
    exact Nat.mod_eq_of_lt (j.val.isLt.trans_le (cfg.size.trans
      (show n^2 ≤ radix P n by have := cfg.space; omega)))
  obtain ⟨z,ez,mz,sz,cmp⟩ := compareGaps_correct P X Y (dropTape tape 2) v cfg vb vin i j hi hj
  exact ⟨33,le_rfl,z,.seq (straight_exec P X Y [.load 11 3,.load 12 2] tape s) ez,mz,
    fun k hk => (sz k hk).trans (r k hk),cmp⟩

theorem gap_space (hn : 120000000≤n) (hf : 70≤P.factor) (hm : m=sampleLength n) : Space P n m := by
  have low : 8*n^2 ≤ n^3 := by rw [pow_succ' n 2]; exact Nat.mul_le_mul_right _ (by omega)
  have big : 2*n^3 ≤ n^4 := by rw [pow_succ' n 3]; exact Nat.mul_le_mul_right _ (by omega)
  have rad := radix_power_lt P n (a:=4) (by omega)
  have pos : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
  exact ⟨hm.trans_le (sampleLength_le (by omega)),by omega,by omega,by omega⟩

set_option maxHeartbeats 1000000 in
theorem sorted_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (hc : 4 ≤ C) (pert : Perturbation X Y C ε)
    (hm : m=sampleLength n) (base : MS.Base n s) (input : Input s E y)
    (fits : ∀ j, s.mem j<radix P n) (r32 : s.reg 32=m) :
    ∃ t ≤ 20000*n^2, ∃ z, Exec P X Y tape sortCmd s t z ∧ Persist s z ∧
      MS.Frame s z (n^3) (2*n^2) ∧ ∃ xs : List (Src y), xs.Nodup ∧ (∀ v, v∈xs) ∧
      xs.Pairwise (fun i j => value X Y ε E i ≤ value X Y ε E j) ∧
      (∀ i (hi : i<xs.length), z.mem (n^3+i)=xs[i].val.val) ∧ z.reg 34=xs.length := by
  have space := gap_space hn hf hm
  obtain ⟨k,hk,v,ev,sv,fv,xs,len,nd,mem,reg,arr⟩ :=
    compact_correct P X Y tape s base space input fits r32
  obtain ⟨sz,lo,lim,span⟩ := space
  have cfg : Cfg P X Y ε C m := ⟨pert,hc,sz,by omega,by omega⟩
  have cfg' := cmp_spec cfg E y
  have inp := input.move (z:=v) sz (fun j hj => fv j (Or.inl (by omega)))
  have vb : Base n v := ⟨(sv 0 (by decide)).trans base.1,(sv 1 (by decide)).trans base.2.1,
    (sv 9 (by decide)).trans base.2.2⟩
  obtain ⟨u,hu,w,ys,ew,sw,fw,out,perm,sorted⟩ :=
    IDSort.sort_run P X Y cfg' (dropTape tape k) v xs (n^3) (n^3+n^2)
      (by omega) (by omega) (by omega) lo (by omega) inp (by omega)
      (Or.inl (by omega)) vb reg arr
  have time := WT.CSort.time_bound hn hm
  have lg := Nat.log_mono_right (b:=2) len
  have clocks : (2*((33+48)*xs.length)+16)*(Nat.log 2 xs.length+1) ≤
      (2*((1000*ell n+248)*m)+16)*(Nat.log 2 m+1) := by
    apply Nat.mul_le_mul
    · have h := Nat.mul_le_mul (show 33+48 ≤ 1000*ell n+248 by omega) len
      omega
    · omega
  have length := perm.length_eq
  refine ⟨k+(u+1),?_,_,.seq ev (.seq ew (.prim (.bin 34 .add 24 9))),?_,?_,
    ys,perm.nodup_iff.mpr nd,fun i => perm.mem_iff.mpr (mem i),sorted,out,?_⟩
  · omega
  · intro j hj
    simp only [Prim.eval,Data.write,if_neg (show j≠34 by omega)]
    exact (sw j (by omega)).trans (sv j hj)
  · intro j hj
    exact (fw _ (by omega) (by omega)).trans (fv _ (by omega))
  · change (w.reg 24+w.reg 9)%radix P n=_
    rw [sw 24 (by decide),reg.2.2.1,sw 9 (by decide),vb.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (by omega),length]

end XYSort.RAM.Gap
end

-- Solutions.TagMatch
section
namespace XYSort.RAM.Gap
open Finset
variable {n m b q : ℕ} {y : Fin m → Query b} {E : Fin m → Cell n}
def toIdx (y : Fin m → Query b) (i : Fin m) := destination i (y i)

def incoming (y : Fin m → Query b) (l : ℕ) (j : Fin m) :=
  univ.filter (fun i : Fin m => l ≤ i.val ∧ toIdx y i = j.val)

def skipOut (out c : ℕ) := if out=0 then c else if out ≤ c then c+1 else c

theorem toIdx_gt (y : Fin m → Query b) (i : Fin m) : i.val < toIdx y i := by
  unfold toIdx destination;omega

theorem in_step (y : Fin m → Query b) (i j : Fin m) :
    (incoming y i.val j).card = (incoming y (i.val+1) j).card +
      if toIdx y i=j.val then 1 else 0 := by
  have h : i ∉ incoming y (i.val+1) j := by simp [incoming]
  by_cases eq : toIdx y i=j.val
  · rw [if_pos eq,← card_insert_of_notMem h]
    congr 1
    ext k
    simp only [incoming,mem_filter,mem_univ,true_and,mem_insert]
    by_cases e : k=i
    · subst k;simp [eq]
    · have ne : k.val≠i.val := fun v => e (Fin.ext v)
      omega
  · rw [if_neg eq,Nat.add_zero]
    congr 1
    ext k
    simp only [incoming,mem_filter,mem_univ,true_and]
    by_cases e : k=i
    · subst k;simp [eq]
    · have ne : k.val≠i.val := fun v => e (Fin.ext v)
      omega

theorem in_mono (y : Fin m → Query b) (j : Fin m) {u v : ℕ} (h : u ≤ v) :
    incoming y v j ⊆ incoming y u j := by
  intro i hi
  obtain ⟨e,l,r⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨e,h.trans l,r⟩

theorem pos_in {i j : Fin m} (h : toIdx y i=j.val) :
    0 < (incoming y i.val j).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl,h⟩⟩

theorem in_order {i j k : Fin m} (lt : i < k) (hi : toIdx y i=j.val) :
    (incoming y k.val j).card < (incoming y i.val j).card := by
  have h := card_le_card (in_mono y j (show i.val+1≤k.val from lt))
  have hk' := in_step y i j
  rw [if_pos hi] at hk';omega

def Tags (y : Fin m → Query b) (c : Fin m → ℕ) :=
  (∀ i, m ≤ toIdx y i → c i=0) ∧
  (∀ i j, toIdx y i=j.val → c i=skipOut (c j) (incoming y i.val j).card)

theorem skip_bounds (out k : ℕ) (pos : 0 < k) :
    0 < skipOut out k ∧ skipOut out k ≠ out ∧ skipOut out k ≤ k+1 := by
  unfold skipOut;split_ifs <;> omega

theorem skip_inj {out k l : ℕ} (eq : skipOut out k = skipOut out l) : k=l := by
  unfold skipOut at eq;split_ifs at eq <;> omega

variable {c : Fin m → ℕ}
theorem Tags.pos (h : Tags y c) {i j : Fin m} (e : toIdx y i=j.val) : 0 < c i := by
  rw [h.2 i j e]
  exact (skip_bounds _ _ (pos_in e)).1

theorem Tags.unique (h : Tags y c) {i k j : Fin m}
    (ei : toIdx y i=j.val) (ek : toIdx y k=j.val) (eq : c i=c k) : i=k := by
  rw [h.2 _ _ ei,h.2 _ _ ek] at eq
  have e := skip_inj eq
  rcases lt_trichotomy i k with lt|same|gt
  · exact ((in_order lt ei).ne e.symm).elim
  · exact same
  · exact ((in_order gt ek).ne e).elim

theorem incident_bound {a : Cell n → ℕ} {R : Fin (q+1) → Finset (Cell n × Cell n)}
    (mono : StrictMono (a ∘ E)) (part : QueryPartition a E y R) (j : Fin m) :
    (incoming y 0 j).card + (if toIdx y j<m then 1 else 0) ≤ q+1 := by
  have he : Function.Injective E := Function.Injective.of_comp mono.injective
  have choose (i : Fin m) : ∃ t, ∀ k : Fin m, toIdx y i=k.val → (E i,E k) ∈ R t := by
    by_cases lt : toIdx y i<m
    · let k : Fin m := ⟨_,lt⟩
      have cover : (E i,E k) ∈ univ.biUnion R := by
        rw [part.cover]
        exact mem_image_of_mem _ ((mem_queryEdges y (i,k)).mpr rfl)
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp cover
      refine ⟨t,fun l hl => ?_⟩
      rw [show l=k from Fin.ext hl.symm];exact ht
    exact ⟨0,fun k h => by omega⟩
  choose tag htag using choose
  have inj : Set.InjOn tag ↑(incoming y 0 j) := by
    intro i hi k hk eq
    have a' := htag i j (mem_filter.mp hi).2.2
    have b' := htag k j (mem_filter.mp hk).2.2
    rw [eq] at a'
    by_contra ne
    have diff : (E i,E j) ≠ (E k,E j) := fun h => ne (he (congrArg Prod.fst h))
    exact ((part.matching _).2 _ a' _ b' diff).2.2.2 rfl
  rw [← card_image_iff.mpr inj]
  by_cases ht : toIdx y j<m
  · have absent : tag j ∉ (incoming y 0 j).image tag := by
      intro bad
      obtain ⟨i,hi,eq⟩ := mem_image.mp bad
      have dest := (mem_filter.mp hi).2.2
      have lt := toIdx_gt y i
      have i' := htag i j dest
      rw [eq] at i'
      let k : Fin m := ⟨_,ht⟩
      have j' := htag j k rfl
      have diff : (E i,E j) ≠ (E j,E k) := fun h => (show i≠j by omega) (he (congrArg Prod.fst h))
      exact ((part.matching _).2 _ i' _ j' diff).2.2.1 rfl
    rw [if_pos ht,←card_insert_of_notMem absent]
    simpa using card_le_univ (insert (tag j) ((incoming y 0 j).image tag))
  · rw [if_neg ht,Nat.add_zero]
    simpa using card_le_univ ((incoming y 0 j).image tag)

theorem Tags.bound {a : Cell n → ℕ} {R : Fin (q+1) → Finset (Cell n × Cell n)}
    (h : Tags y c) (mono : StrictMono (a ∘ E)) (part : QueryPartition a E y R) (i : Fin m) :
    c i ≤ q+1 := by
  by_cases lt : toIdx y i<m
  · let j : Fin m := ⟨_,lt⟩
    have e : toIdx y i=j.val := rfl
    have bound := incident_bound mono part j
    have le := card_le_card (in_mono y j (Nat.zero_le i.val))
    rw [h.2 i j e]
    have := (skip_bounds (c j) _ (pos_in e)).2.2
    by_cases g : toIdx y j<m
    · rw [if_pos g] at bound;omega
    · rw [if_neg g] at bound
      rw [h.1 j (by omega),skipOut,if_pos rfl];omega
  rw [h.1 i (by omega)];omega

end XYSort.RAM.Gap
end

-- Solutions.TagStore
section
namespace XYSort.RAM.Gap
open MS Finset
variable {n m b i d a j : ℕ} {s : Data}
def tagBase (n : ℕ) := 1+21*n^2

def countBase (n : ℕ) := 1+20*n^2

def destBase (n : ℕ) := 1+2*n^2

def tagInit : List Prim :=
  [.bin 3 .mul 0 0,.bin 22 .add 3 3,.bin 22 .add 22 1,.const 23 20,
    .bin 23 .mul 23 3,.bin 23 .add 23 1,.bin 24 .add 23 3]

def tagHead : List Prim := [.bin 3 .add 22 2,.load 3 3]

def tagHit : List Prim :=
  [.bin 4 .add 23 3, .load 5 4, .bin 5 .add 5 1,
   .bin 6 .add 24 3, .load 6 6, .bin 7 .div 5 6, .bin 7 .div 7 7,
   .bin 8 .add 5 7, .bin 10 .add 24 2, .store 4 5, .store 10 8]

def tagMiss : List Prim := List.replicate 12 (.const 3 0)

def tagBody := Cmd.seq (straight tagHead) (.ifLE 32 3 (straight tagMiss) (straight tagHit))

def tagCmd := Cmd.seq (straight tagInit) (Count.descend 32 tagBody)

theorem tag_safe : ClockSafe tagCmd := by rfl

theorem tag_det : ClockDeterministic tagCmd := by rfl

theorem skip_eq (out c : ℕ) :
    c+(c/out)/(c/out)=skipOut out c := by
  unfold skipOut
  by_cases hz : out=0
  · simp [hz]
  rw [if_neg hz]
  split
  next h => rw [Nat.div_self (Nat.div_pos h (by omega))]
  next h => simp [Nat.div_eq_of_lt (not_le.mp h)]

def TagRegs (n : ℕ) (s : Data) :=
  s.reg 22=destBase n ∧ s.reg 23=countBase n ∧ s.reg 24=tagBase n

theorem TagRegs.move {z : Data} (h : TagRegs n s) (k : Stable s z 21) :
    TagRegs n z :=
  ⟨(k _ (by decide)).trans h.1,(k _ (by decide)).trans h.2.1,(k _ (by decide)).trans h.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem tag_init (base : Base n s) (lim : 1+22*n^2 < radix P n) (hn : 0<n) :
    ∃ z, Exec P X Y tape (straight tagInit) s 7 z ∧ Stable s z 25 ∧ z.mem=s.mem ∧ TagRegs n z := by
  have h2 : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  have a : n*n<radix P n := by rw [←sq]; omega
  have b : n*n+n*n<radix P n := by rw [←sq];omega
  have c : n*n+n*n+1<radix P n := by rw [←sq];omega
  have d : 20<radix P n := by omega
  have e : 20*(n*n)<radix P n := by rw [←sq];omega
  have g : 20*(n*n)+1<radix P n := by rw [←sq];omega
  have h : 20*(n*n)+1+n*n<radix P n := by rw [←sq];omega
  refine ⟨_,straight_exec P X Y tagInit tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [tagInit,calculate,Prim.eval,Data.write,show j≠3 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,if_false]
  · simp (config:={decide:=true}) only [TagRegs,tagInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
      Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt h,
      destBase,countBase,tagBase]
    rw [←sq]; omega

theorem tag_head (regs : TagRegs n s) (idx : s.reg 2=i) (hi : i<n^2)
    (lim : 1+22*n^2 < radix P n) (read : s.mem (destBase n+i)=j) (fit : j<radix P n) :
    ∃ z, Exec P X Y tape (straight tagHead) s 2 z ∧ Stable s z 21 ∧
      z.reg 2=i ∧ z.reg 3=j ∧ z.mem=s.mem := by
  have a : destBase n+i < radix P n := by unfold destBase;omega
  refine ⟨_,straight_exec P X Y tagHead tape s,?_,idx,?_,rfl⟩
  · intro k hk
    simp only [tagHead,calculate,Prim.eval,Data.write,show k ≠ 3 by omega,if_false]
  · simp (config:={decide:=true}) only [tagHead,calculate,Prim.eval,Data.write,Op.eval,if_true,
      idx,regs.1,Nat.mod_eq_of_lt a,read,Nat.mod_eq_of_lt fit]

theorem tag_miss :
    ∃ z, Exec P X Y tape (straight tagMiss) s 12 z ∧ Stable s z 21 ∧ z.reg 2=s.reg 2 ∧ z.mem=s.mem := by
  refine ⟨_,straight_exec P X Y tagMiss tape s,?_,rfl,rfl⟩
  intro k hk
  change (calculate P X Y tape s (List.replicate 12 (.const 3 0))).reg k=_
  have aux (l : ℕ) (v : Data) (w : ℕ → Fin (radix P n)) :
      (calculate P X Y w v (List.replicate l (.const 3 0))).reg k=v.reg k := by
    induction l generalizing v w with
    | zero => rfl
    | succ l ih =>
      rw [List.replicate_succ,calculate,ih]
      exact if_neg (by omega)
  exact aux 12 s tape

set_option maxHeartbeats 700000 in
theorem tag_hit (regs : TagRegs n s) (one : s.reg 1=1) (idx : s.reg 2=i) (dst : s.reg 3=j)
    (hi : i<n^2) (hj : j<n^2) (lim : 1+22*n^2<radix P n)
    (fit : s.mem (countBase n+j)+2<radix P n) (fit' : s.mem (tagBase n+j)<radix P n) :
    ∃ z, Exec P X Y tape (straight tagHit) s 11 z ∧ Stable s z 21 ∧ z.reg 2=i ∧
      ∀ k, z.mem k =
        if k=tagBase n+i then skipOut (s.mem (tagBase n+j)) (s.mem (countBase n+j)+1)
        else if k=countBase n+j then s.mem (countBase n+j)+1 else s.mem k := by
  have a : countBase n+j<radix P n := by unfold countBase;omega
  have b : tagBase n+j<radix P n := by unfold tagBase;omega
  have c : tagBase n+i<radix P n := by unfold tagBase;omega
  have d : s.mem (countBase n+j)<radix P n := by omega
  have e : s.mem (countBase n+j)+1<radix P n := by omega
  let u := s.mem (tagBase n+j)
  let v := s.mem (countBase n+j)+1
  have g : v/u<radix P n := (Nat.div_le_self _ _).trans_lt e
  have l : (v/u)/(v/u)<radix P n := (Nat.div_le_self _ _).trans_lt g
  have h : v+(v/u)/(v/u)<radix P n := by
    rw [skip_eq]; have := (skip_bounds u v (Nat.succ_pos _)).2.2
    unfold v at *;omega
  refine ⟨_,straight_exec P X Y tagHit tape s,?_,idx,?_⟩
  · intro k hk
    simp only [tagHit,calculate,Prim.eval,Data.write,Data.store,show k≠4 by omega,
      show k≠5 by omega,show k≠6 by omega,show k≠7 by omega,show k≠8 by omega,show k≠10 by omega,if_false]
  · intro k
    unfold v u at g l h
    simp (config:={decide:=true}) only [tagHit,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,one,idx,dst,regs.2.1,regs.2.2,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
      Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt fit',
      Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt h]
    rw [skip_eq]

end XYSort.RAM.Gap
end

-- Solutions.TagState
section
namespace XYSort.RAM.Gap
open MS Finset
variable {n m b : ℕ} {y : Fin m → Query b} {i j : Fin m}
  {s : Data} {f g : ℕ → ℕ}
def readTags (n : ℕ) (f : ℕ → ℕ) (i : Fin m) := f (tagBase n+i.val)

structure TagState (s : Data) (n : ℕ) (y : Fin m → Query b) (l : ℕ) (f : ℕ → ℕ) : Prop where
  frame : ∀ k, k<countBase n ∨ countBase n+2*n^2 ≤ k → f k=s.mem k
  count : ∀ j, f (countBase n+j.val)=(incoming y l j).card
  before : ∀ j : Fin m, j.val<l → readTags n f j=0
  invalid : ∀ j, l ≤ j.val → m ≤ toIdx y j → readTags n f j=0
  valid : ∀ j k, l ≤ j.val → toIdx y j=k.val →
    readTags n f j=skipOut (readTags n f k) (incoming y j.val k).card

theorem TagState.size {l : ℕ} (h : TagState s n y l f) (j : Fin m) : readTags n f j ≤ m+1 := by
  rcases lt_or_ge j.val l with small|large
  · rw [h.before j small]; omega
  rcases lt_or_ge (toIdx y j) m with less|more
  · let k : Fin m := ⟨_,less⟩
    have e : toIdx y j = k.val := rfl
    rw [h.valid j k large e]
    have := (skip_bounds (readTags n f k) _ (pos_in e)).2.2
    have bound : (incoming y j.val k).card ≤ m := by simpa using card_le_univ (incoming y j.val k)
    omega
  · rw [h.invalid j large more];omega

theorem TagState.init (hm : m ≤ n^2)
    (zero : ∀ k, 1+20*n^2 ≤ k → k<1+22*n^2 → s.mem k=0) : TagState s n y m s.mem := by
  refine ⟨fun _ _ => rfl, ?_,?_,fun j hj => by omega,fun j k hj => by omega⟩
  · intro j
    have none : incoming y m j=∅ := by
      ext i; simp [incoming,not_le.mpr i.isLt]
    rw [none,card_empty]
    unfold countBase; exact zero _ (by omega) (by omega)
  · intro j hj; unfold readTags tagBase; exact zero _ (by omega) (by omega)

theorem TagState.miss (h : TagState s n y (i.val+1) f)
    (bad : m ≤ toIdx y i) : TagState s n y i.val f := by
  refine ⟨h.frame,?_,fun j hj => h.before j (by omega),?_,?_⟩
  · intro k
    rw [in_step,h.count,if_neg (by omega),Nat.add_zero]; omega
  · intro k hk e
    rcases eq_or_lt_of_le hk with e'|lt
    · exact h.before _ (by omega)
    · exact h.invalid _ lt e
  · intro k j hk e
    have ne : i.val≠k.val := by
      intro he
      rw [←Fin.ext he] at e
      omega
    exact h.valid _ _ (by omega) e

set_option maxHeartbeats 900000 in
theorem TagState.hit (h : TagState s n y (i.val+1) f) (hm : m ≤ n^2)
    (e : toIdx y i=j.val)
    (write : ∀ k, g k =
      if k=tagBase n+i.val then skipOut (f (tagBase n+j.val)) (f (countBase n+j.val)+1)
      else if k=countBase n+j.val then f (countBase n+j.val)+1 else f k) :
    TagState s n y i.val g := by
  have lim : countBase n + n^2 = tagBase n := by unfold countBase tagBase;omega
  have keep (u : Fin m) (lt : u.val≠i.val) : readTags n g u=readTags n f u := by
    unfold readTags
    rw [write,if_neg (by omega),if_neg (by omega)]
  refine ⟨?_,?_,fun k hk => (keep k (by omega)).trans (h.before _ (by omega)),?_,?_⟩
  · intro k hk
    rw [write,if_neg (by omega),if_neg (by omega),h.frame _ hk]
  · intro k
    rw [write,if_neg (by omega),in_step]
    by_cases eq : j=k
    · subst k; rw [if_pos rfl,h.count,if_pos e]
    · have : j.val≠k.val := fun he => eq (Fin.ext he)
      rw [if_neg (by omega),h.count,if_neg (by omega),Nat.add_zero]; omega
  · intro k hk invalid
    have ne : i.val≠k.val := by
      intro he
      rw [← Fin.ext he] at invalid
      omega
    rw [keep _ (by omega),h.invalid _ (by omega) invalid]
  · intro k u hk dest
    have lt := toIdx_gt y k
    rw [keep u (by omega)]
    by_cases eq : k=i
    · subst k
      have same : u=j := Fin.ext (dest.symm.trans e)
      subst u
      unfold readTags
      rw [write,if_pos rfl,in_step,if_pos e,h.count]
    · have : k.val≠i.val := fun he => eq (Fin.ext he)
      rw [keep k this,h.valid _ _ (by omega) dest]

end XYSort.RAM.Gap
end

-- Solutions.TagMachine
section
namespace XYSort.RAM.Gap
open MS Finset
variable {n m b : ℕ} {y : Fin m → Query b} {E : Fin m → Cell n}
  {v : Data} {i : Fin m}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 950000 in
private theorem tag_step (inp : Input s E y) (hm : m ≤ n^2) (lim : 1+22*n^2<radix P n)
    (valid : ∀ k, destination k (y k) < radix P n) (regs : TagRegs n v)
    (idx : v.reg 2=i.val) (one : v.reg 1=1) (r32 : v.reg 32=m)
    (h : TagState s n y (i.val+1) v.mem) :
    ∃ z, Exec P X Y tape tagBody v 15 z ∧ z.reg 2=i.val ∧
      Stable v z 21 ∧ TagState s n y i.val z.mem := by
  have hi := i.isLt.trans_le hm
  have read : v.mem (destBase n+i.val)=toIdx y i :=
    (h.frame _ (Or.inl (by unfold countBase destBase; omega))).trans (inp.dest i)
  obtain ⟨u,eu,su,ui,uj,mu⟩ := tag_head P X Y tape regs idx hi lim read (valid i)
  have u32 := (su 32 (by decide)).trans r32
  by_cases bad : m ≤ toIdx y i
  · obtain ⟨z,ez,sz,zi,mz⟩ := tag_miss (s:=u) P X Y (dropTape (dropTape tape 2) 1)
    refine ⟨z,.seq eu (.ifTrue (by omega) ez),zi.trans ui,
      fun k hk => (sz k hk).trans (su k hk),?_⟩
    rw [mz,mu]; exact h.miss bad
  let j : Fin m := ⟨_,Nat.lt_of_not_ge bad⟩
  have fit : u.mem (countBase n+j.val)+2<radix P n := by
    rw [mu,h.count]
    have le : (incoming y (i.val+1) j).card ≤ m := by simpa using card_le_univ (incoming y (i.val+1) j)
    omega
  have fit' : u.mem (tagBase n+j.val)<radix P n := by
    rw [mu]; have := h.size j;unfold readTags at this;omega
  obtain ⟨z,ez,sz,zi,mz⟩ := tag_hit P X Y (dropTape (dropTape tape 2) 1) (regs.move su)
    ((su 1 (by decide)).trans one) ui (j:=j.val) uj hi (j.isLt.trans_le hm) lim fit fit'
  refine ⟨z,.seq eu (.ifFalse (by omega) ez),zi,fun k hk => (sz k hk).trans (su k hk),?_⟩
  rw [mu] at mz
  exact h.hit (j:=j) hm rfl mz

theorem tag_correct (base : Base n s) (inp : Input s E y) (r32 : s.reg 32=m)
    (hn : 0<n) (size : m ≤ n^2) (lim : 1+22*n^2 < radix P n)
    (valid : ∀ i, destination i (y i)<radix P n)
    (zero : ∀ i, 1+20*n^2 ≤ i → i<1+22*n^2 → s.mem i=0) :
    ∃ t≤100*m+100, ∃ z, Exec P X Y tape tagCmd s t z ∧ Stable s z 25 ∧
      Frame s z (1+20*n^2) (2*n^2) ∧ Tags y (fun i => z.mem (1+21*n^2+i.val)) := by
  obtain ⟨u,eu,su,mu,regs⟩ := tag_init P X Y tape base lim hn
  have one := (su 1 (by decide)).trans base.2.1
  have idx := (su 32 (by decide)).trans r32
  have init : TagState s n y m u.mem := by rw [mu]; exact TagState.init size zero
  obtain ⟨z,ez,sz,hz⟩ := Count.exec_descend P X Y (dropTape tape 7) u 32 m tagBody 15
    (TagState s n y) one ((su 9 (by decide)).trans base.2.2) idx (by omega) init
    (fun i hi a w ii sa h => tag_step (i:=⟨i,hi⟩) P X Y w s inp size lim valid
      (regs.move sa) ii ((sa 1 (by decide)).trans one) ((sa 32 (by decide)).trans idx) h)
  exact ⟨_,by omega,z,.seq eu ez,fun i hi => (sz i (by omega)).trans (su i hi),hz.frame,
    fun i => hz.invalid i (Nat.zero_le _),fun i j => hz.valid i j (Nat.zero_le _)⟩

end XYSort.RAM.Gap
end

-- Solutions.TagOrder
section
namespace XYSort.RAM.Gap
open Finset
variable {n m b q C : ℕ} {y : Fin m → Query b} {E : Fin m → Cell n} {c : Fin m → ℕ}
    {R : Fin (q+1) → Finset (Cell n × Cell n)} {a : Cell n → ℕ}
    {X Y : Fin n → ℝ} {ε : ℝ} {xs : List (Src y)}
def colors (h : Tags y c) (mono : StrictMono (a ∘ E)) (part : QueryPartition a E y R)
    (i : Fin m) : Fin (q+1) := ⟨c i-1,by have := h.bound mono part i;omega⟩

def edgeOf (xs : List (Src y)) (i : Fin xs.length) :=
  ((xs.get i).val, target (xs.get i))

theorem source_inj (nd : xs.Nodup) : Function.Injective (fun i => (xs.get i).val) := by
  intro i j eq
  have e : xs[i.val]=xs[j.val] := Subtype.ext eq
  exact Fin.ext (List.Nodup.getElem_inj_iff nd |>.mp e)

theorem edge_image (all : ∀ v, v∈xs) : queryEdges y = univ.image (edgeOf xs) := by
  ext ⟨i,j⟩
  constructor
  · intro h
    have e : destination i (y i) = j.val := (mem_queryEdges y _).mp h
    let v : Src y := ⟨i,e.trans_lt j.isLt⟩
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (all v)
    refine mem_image.mpr ⟨k,mem_univ _,?_⟩
    rw [edgeOf,hk];exact Prod.ext rfl (Fin.ext e)
  · intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    rw [←e];exact (mem_queryEdges _ _).mpr rfl

theorem size_sources (mono : StrictMono (a ∘ E)) (part : QueryPartition a E y R)
    (nd : xs.Nodup) (all : ∀ v,v∈xs) : (∑ t, (R t).card)=xs.length := by
  have he : Function.Injective E := Function.Injective.of_comp mono.injective
  have hf : Function.Injective (Prod.map E E) := by
    intro i j eq; exact Prod.ext (he (congrArg Prod.fst eq)) (he (congrArg Prod.snd eq))
  have inj : Function.Injective (edgeOf xs) := fun _ _ eq => source_inj nd (congrArg Prod.fst eq)
  rw [←card_biUnion part.disjoint,part.cover,card_image_of_injective _ hf,edge_image all,
    card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem Tags.ordered (h : Tags y c) (pert : Perturbation X Y C ε)
    (mono : StrictMono (trueRank X Y ∘ E)) (part : QueryPartition (trueRank X Y) E y R)
    (nd : xs.Nodup) (all : ∀ v,v∈xs)
    (sorted : xs.Pairwise (fun i j => value X Y ε E i ≤ value X Y ε E j)) :
    let vals := fun t : Signed.Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
    (∑ t,(R t).card)=xs.length ∧
    ∃ (tag : Fin xs.length → Fin (q+1)) (P Q : Fin xs.length → IndexPair n),
      (∀ i, c (xs.get i).val = (tag i).val+1) ∧
      (∀ i, P i=E (target (xs.get i))) ∧ (∀ i, Q i=E (xs.get i).val) ∧
      (∀ i j, tag i=tag j → P i=P j → i=j) ∧ (∀ i j, tag i=tag j → Q i=Q j → i=j) ∧
      (∀ i, 0 < Signed.gap P Q vals i) ∧ Monotone (Signed.gap P Q vals) ∧
      ∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
        (univ.filter fun i => r (P i) < r (Q i)).card := by
  intro vals
  let tag := fun i => colors h mono part (xs.get i).val
  have he : Function.Injective E := Function.Injective.of_comp mono.injective
  have eq (i : Fin xs.length) : c (xs.get i).val = (tag i).val+1 := by
    have pos := h.pos (i:=(xs.get i).val) (j:=target (xs.get i)) rfl
    exact (Nat.sub_add_cancel pos).symm
  refine ⟨size_sources mono part nd all,tag,fun i => E (target (xs.get i)),
    fun i => E (xs.get i).val,eq,fun _ => rfl,fun _ => rfl,?_,?_,fun i =>
      value_pos pert mono (xs.get i),?_,?_⟩
  · intro i j ht hp
    apply source_inj nd
    apply h.unique (j:=target (xs.get i)) rfl (congrArg Fin.val (he hp).symm)
    rw [eq,eq,ht]
  · exact fun i j _ e => source_inj nd (he e)
  · intro i j hij
    rcases lt_or_eq_of_le hij with lt|rfl
    · exact List.pairwise_iff_get.mp sorted _ _ lt
    · exact le_rfl
  · intro r
    have inj : Function.Injective (edgeOf xs) := fun _ _ e => source_inj nd (congrArg Prod.fst e)
    rw [←part.count,misses_eq_count,edge_image all,filter_image,card_image_of_injective _ inj]
    rfl

end XYSort.RAM.Gap
end

-- Solutions.OrderedTags
section
namespace XYSort.RAM.Gap
open Finset
variable {n m C : ℕ} {X Y : Fin n → ℝ} {ε : ℝ} {z : Data}
    {R : Fin (matchingCount n) → Finset (Cell n × Cell n)}
def Ordered (X Y : Fin n → ℝ) (ε : ℝ)
    (R : Fin (matchingCount n) → Finset (Cell n × Cell n)) (z : Data) : Prop :=
  let M := ∑ t,(R t).card
  let vals := fun t : Signed.Input n => if t.1 then perturbY Y ε t.2 else perturbX X ε t.2
  z.reg 34=M ∧ ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
    Links z tag P Q ∧
    (∀ i j, tag i=tag j → P i=P j → i=j) ∧ (∀ i j, tag i=tag j → Q i=Q j → i=j) ∧
    (∀ i, 0 < Signed.gap P Q vals i) ∧ Monotone (Signed.gap P Q vals) ∧
    ∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
      (univ.filter fun i => r (P i) < r (Q i)).card

variable {b : ℕ} {y : Fin m → Query b} {E : Fin m → Cell n}
theorem ordered_of_tags (pert : Perturbation X Y C ε) (hm : m=sampleLength n)
    (mono : StrictMono (trueRank X Y ∘ E)) (part : QueryPartition (trueRank X Y) E y R)
    (input : Input z E y) (tags : Tags y (fun i => z.mem (1+21*n^2+i.val)))
    (xs : List (Src y)) (nd : xs.Nodup) (all : ∀ v, v∈xs)
    (sorted : xs.Pairwise (fun i j => value X Y ε E i ≤ value X Y ε E j))
    (arr : ∀ i (hi : i<xs.length), z.mem (n^3+i)=xs[i].val.val) (r34 : z.reg 34=xs.length) :
    Ordered X Y ε R z := by
  obtain ⟨len,tag,P,Q,tg,p,q,ap,aq,pos,ord,count⟩ :=
    Tags.ordered (q:=28*ell n) tags pert mono part nd all sorted
  change (∑ t : Fin (matchingCount n), (R t).card) = xs.length at len
  dsimp only [Ordered]
  rw [len]
  refine ⟨r34,tag,P,Q,?_,ap,aq,pos,ord,count⟩
  intro i
  dsimp only
  rw [arr i.val i.isLt]
  change (xs.get i).val.val < _ ∧ z.mem (1+2*n^2+(xs.get i).val.val)<_ ∧ _
  rw [input.dest]
  refine ⟨(xs.get i).val.isLt.trans_eq hm,(xs.get i).property.trans_eq hm,tg i,?_,?_⟩
  · rw [p,input.dest];exact input.cells (target (xs.get i))
  · rw [q]; exact input.cells (xs.get i).val

end XYSort.RAM.Gap
end

-- Solutions.GapChronology
section
namespace XYSort.RAM.Gap
open MS Finset
variable {n m b C : ℕ} {ε : ℝ} {E : Fin m → Cell n} {y : Fin m → Query b}
    {R : Fin (matchingCount n) → Finset (Cell n × Cell n)}
def orderCmd := Cmd.seq sortCmd tagCmd

theorem order_safe : ClockSafe orderCmd := Bool.and_eq_true_iff.mpr ⟨sort_safe,tag_safe⟩

theorem order_det : ClockDeterministic orderCmd := Bool.and_eq_true_iff.mpr ⟨sort_det,tag_det⟩

set_option maxHeartbeats 1200000 in
theorem order_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (hc : 4 ≤ C) (pert : Perturbation X Y C ε)
    (hm : m=sampleLength n) (base : Base n s) (input : Input s E y)
    (fits : ∀ j, s.mem j<radix P n) (r32 : s.reg 32=m)
    (zero : ∀ i, 1+7*n^2 ≤ i → i<n^3 → s.mem i=0)
    (mono : StrictMono (trueRank X Y ∘ E)) (part : QueryPartition (trueRank X Y) E y R) :
    ∃ t ≤ 20200*n^2, ∃ z, Exec P X Y tape orderCmd s t z ∧ Persist s z ∧
      (∀ j, (j<1+20*n^2 ∨ 1+22*n^2 ≤ j) → (j<n^3 ∨ n^3+2*n^2≤j) → z.mem j=s.mem j) ∧
      Input z E y ∧ Ordered X Y ε R z := by
  have size := hm.trans_le (sampleLength_le (by omega))
  have big : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have sep : 1+22*n^2 ≤ n^3 := by
    have h : 23*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
    omega
  have lim := sep.trans_lt (radix_power_lt P n (a:=3) (by omega))
  obtain ⟨t,ht,v,ev,rv,fv,xs,nd,all,sorted,arr,v34⟩ :=
    sorted_correct P X Y tape s hn hf hc pert hm base input fits r32
  have vb : Base n v :=
    ⟨(rv _ (by decide)).trans base.1,(rv _ (by decide)).trans base.2.1,(rv _ (by decide)).trans base.2.2⟩
  have vi := input.move (z:=v) size (fun j hj => fv _ (by omega))
  obtain ⟨u,hu,z,ez,sz,fz,tags⟩ :=
    tag_correct P X Y (dropTape tape t) v vb vi ((rv _ (by decide)).trans r32) (by omega) size lim
      (fun i => (input.dest i).symm.trans_lt (fits _))
      (fun i hi lt => (fv _ (by omega)).trans (zero _ (by omega) (by omega)))
  have zi := vi.move (z:=z) size (fun j hj => fz _ (by omega))
  refine ⟨t+u,by omega,z,.seq ev ez,fun j hj => (sz j (by omega)).trans (rv j hj),
    fun j hj lj => (fz _ (by omega)).trans (fv _ lj),zi,?_⟩
  exact ordered_of_tags pert hm mono part zi tags xs nd all sorted
    (fun i hi => (fz _ (Or.inr (by omega))).trans (arr i hi)) ((sz _ (by decide)).trans v34)

end XYSort.RAM.Gap
end

-- Solutions.AfterOrder
section
namespace XYSort.RAM.Gap
open MS Finset Filter
variable {n C : ℕ}
def AfterOrder (X Y : Fin n → ℝ) (C : ℕ) (z : Data) :=
  Base n z ∧ z.reg 32=sampleLength n ∧ z.reg 33=scales n ∧
  ∃ inst : NeZero (sampleDenom n), ∃ (ε : ℝ) (x : Cell n → Fin (sampleDenom n))
    (R : Fin (matchingCount n) → Finset (Cell n × Cell n)),
    Perturbation X Y C ε ∧ x ∈ @samples n (sampleDenom n) inst ∧
    Locate.Sample X Y x z (1+4*n^2) ∧ sampleSize x=sampleLength n ∧
    (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
    GoodSample x (trueRank X Y) (Lpar n) ∧
    (∑ t,(R t).card) ≤ sampleLength n ∧ AcceptsModel X Y R ∧ Ordered X Y ε R z

set_option maxHeartbeats 950000 in
theorem from_analyzed (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (hc : 4 ≤ C)
    (h : Analyzed X Y C s) (u : Data) (base : Base n u)
    (r32 : u.reg 32=s.reg 32) (r33 : u.reg 33=s.reg 33)
    (fits : ∀ i, u.mem i < radix P n) (low : ∀ i < n^3, u.mem i=s.mem i) :
    ∃ t≤20200*n^2, ∃ z, Exec P X Y tape orderCmd u t z ∧ Persist u z ∧
      (∀ i, n^3+2*n^2 ≤ i → z.mem i=u.mem i) ∧ AfterOrder X Y C z := by
  obtain ⟨inst,_,s32,s33,zero,ε,pert,x,E,y,mem,mono,all,dest,cells,small,
    gs,R,part,accept,_⟩ := h
  have size := sampleLength_le (by omega : 2 ≤ n)
  have sep : 1+22*n^2 ≤ n^3 := by
    have h : 23*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have inp : Input u E y := ⟨fun i => (low _ (by have := i.isLt;omega)).trans (dest i),
    fun i => (low _ (by have := i.isLt;omega)).trans (cells i)⟩
  obtain ⟨t,ht,z,ez,keep,frame,zi,ord⟩ := order_correct P X Y tape u hn hf hc pert
    rfl base inp fits (r32.trans s32) (fun i hi lt => (low i lt).trans (zero i hi)) mono part
  obtain ⟨sample,length⟩ := Locate.sample_mem X Y x E z (1+4*n^2) mono all zi.cells
  have zb : Base n z := ⟨(keep _ (by decide)).trans base.1,
    (keep _ (by decide)).trans base.2.1,(keep _ (by decide)).trans base.2.2⟩
  exact ⟨t,ht,z,ez,keep,fun j hj => frame j (Or.inr (by omega)) (Or.inr hj),
    zb,(keep _ (by decide)).trans (r32.trans s32),(keep _ (by decide)).trans (r33.trans s33),
    inst,ε,x,R,pert,mem,sample,length,small,gs,part.size,accept,ord⟩

end XYSort.RAM.Gap
end

-- Solutions.IndexRegion
section
namespace XYSort.RAM.WT
open MS
variable {n : ℕ}
theorem Built.region {s z : Data} {n a w t q : ℕ} {x : ℕ → ℕ} (h : Built s n a w t q x)
    (hf : ∀ i, a ≤ i → i < after n a w t → z.mem i = s.mem i) : Built z n a w t q x := by
  have pow := Nat.two_pow_pos w
  have r := h.2.2.1
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at le
    rw [hf _ (by omega) (by unfold after workAddr rankAddr resAddr; omega),h.1 _ hk _ hj]
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold resAddr; omega) (by unfold after workAddr rankAddr; rw [Nat.succ_mul t]; omega),h.2.1 _ hk _ hj]
  · intro k hk
    obtain ⟨xs,perm,ord,ind⟩ := r k hk
    refine ⟨xs,perm,ord,?_⟩
    intro j hj
    have lim : xs[j] < 3*n := List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj))
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold rankAddr resAddr; omega) (by unfold after workAddr; rw [Nat.succ_mul t]; omega),ind j hj]

theorem Ready.region {s z : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (mem : ∀ i, a ≤ i → i < nextFree n a → z.mem i = s.mem i)
    (reg : ∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤49 → z.reg j=s.reg j) : Ready z a q A B := by
  have le : after n a (ell n) (blocks n) ≤ nextFree n a :=
    (Nat.le_add_right _ (blocks n)).trans ((Nat.le_add_right (second n a) _).trans
      (start_le n (second n a) (ell n) (blocks n)))
  have al : a ≤ second n a :=
    (Nat.le_add_right a _).trans ((start_le n a (ell n) (blocks n)).trans (Nat.le_add_right _ _))
  exact ⟨⟨(reg 0 (by decide)).trans ok.base.1,(reg 1 (by decide)).trans ok.base.2.1,
    (reg 9 (by decide)).trans ok.base.2.2⟩,(reg 43 (by decide)).trans ok.r43,
    (reg 44 (by decide)).trans ok.r44,(reg 45 (by decide)).trans ok.r45,
    (reg 46 (by decide)).trans ok.r46,(reg 47 (by decide)).trans ok.r47,
    (reg 49 (by decide)).trans ok.r49,ok.pos,ok.small,
    ok.first.region (fun i lo hi => mem i lo (hi.trans_le le)),
    ok.shifted.region (fun i lo hi => mem i (al.trans lo) hi),ok.exactKeys⟩

end XYSort.RAM.WT
end

-- Solutions.LiveIndex
section
namespace XYSort.RAM.Endpt
open MS WT
variable {n d a q : ℕ} [NeZero d] {s z : Data}
structure Live (n : ℕ) (s z : Data) : Prop where
  mem : Frame s z (1+37*n^2) (16*n^2)
  reg : ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j

theorem Live.refl (s : Data) : Live n s s := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Live.step {y : Data} {p : Cell n} {b col : Bool} (h : Live n s y)
    (k : Keep y z) (m : Frame y z (dst n p b col) 4) : Live n s z := by
  refine ⟨fun i hi => (m _ ?_).trans (h.mem i hi),fun j hj => (k j (by omega)).trans (h.reg j hj)⟩
  have := (indexCell n p).isLt
  unfold dst; split_ifs <;> omega

theorem Live.upd (h : Live n s z) (B j : ℕ) (hj : j=74 ∨ j=75 ∨ j=32) (k : ℕ) :
    Live n s (z.write B j k) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  simp only [Data.write,if_neg (show i≠j by omega),h.reg _ hi]

theorem Live.hi (h : Live n s z) (i : ℕ) (lo : 1+53*n^2 ≤ i) : z.mem i=s.mem i :=
  h.mem i (by omega)

theorem Live.ready {A B : Fin n → ℕ} (h : Live n s z) (lo : 1+53*n^2 ≤ a)
    (ready : WT.Ready s a q A B) : WT.Ready z a q A B :=
  ready.region (fun i l _ => h.hi i (lo.trans l)) (fun i hi => h.reg i (by omega))

theorem Live.sample {X Y : Fin n → ℝ} {x : Cell n → Fin d} (h : Live n s z)
    (sm : Locate.Sample X Y x s (1+4*n^2)) : Locate.Sample X Y x z (1+4*n^2) := by
  intro i
  have len := Label.sample_size_bound x
  have ii := i.isLt
  rw [h.mem _ (Or.inl (by omega)),sm]

theorem Live.payload {base D : ℕ} {S : Finset (Cell n)} {f rank : Cell n → ℕ}
    (h : Live n s z) (lo : 1+53*n^2 ≤ base) (pl : Payload s base q D S f rank) :
    Payload z base q D S f rank := by
  intro k hk v r hr
  obtain ⟨y,hy,node,edge,val,all⟩ := pl k hk v r hr
  refine ⟨y,hy,node,edge,(h.hi _ (by unfold recordBase; omega)).trans val,fun j hj valid =>
    (all j hj valid).move (fun i _ => h.hi _ (by unfold recordSlot recordBase; omega))⟩

theorem Live.dict {base D : ℕ} {S : Finset ℕ} (h : Live n s z)
    (lo : 1+53*n^2 ≤ base) (dct : AtDict s base q D S) (r54 : z.reg 54=base) :
    Dict z q D S := by
  intro k hk c hc
  rw [r54,h.hi _ (by omega)]
  exact dct k hk c hc

theorem Live.plan {base D : ℕ} {Q : Finset ℕ} (h : Live n s z)
    (lo : 1+53*n^2 ≤ base) (pl : AtPlan s base D Q) (r59 : z.reg 59=base) :
    Plan z D Q := by
  intro i hi
  rw [r59,h.hi _ (by omega),h.hi _ (by omega)]
  exact pl i hi

end XYSort.RAM.Endpt
end

-- Solutions.RecordSetup
section
namespace XYSort.RAM.Endpt
variable {n : ℕ}
def recordSetupCode (b col : Bool) : List Prim :=
  [.bin 51 .div 74 0, .bin 52 .rem 74 0,
   .const 53 2, .bin 53 .mul 53 (if col then 52 else 51),
   .bin 53 .add (dir col) 53, .load 39 53, .bin 53 .add 53 1, .load 59 53,
   .bin 54 .add (di b) 9, .bin 64 .add (pay b) 9,
   .bin 70 .mul 0 0, .const 53 37, .bin 70 .mul 53 70, .bin 70 .add 1 70,
   .const 53 16, .bin 53 .mul 53 74, .bin 70 .add 70 53,
   .const 53 (if col then 8 else 0), .bin 70 .add 70 53,
   .const 53 (if b then 4 else 0), .bin 70 .add 70 53]

def recordSetup (b col : Bool) : Cmd := straight (recordSetupCode b col)

theorem recordSetup_safe (b col : Bool) : ClockSafe (recordSetup b col) := by
  cases b <;> cases col <;> rfl

theorem recordSetup_det (b col : Bool) : ClockDeterministic (recordSetup b col) := by
  cases b <;> cases col <;> rfl

set_option maxHeartbeats 2000000 in
theorem recordSetup_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (p : Cell n) (b col : Bool) (base : MS.Base n s)
    (h74 : s.reg 74=(indexCell n p).val) (space : 1+53*n^2 < radix P n)
    (addr : s.reg (dir col)+2*coord p col+1 < radix P n)
    (rounds : s.mem (s.reg (dir col)+2*coord p col) < radix P n)
    (plan : s.mem (s.reg (dir col)+2*coord p col+1) < radix P n)
    (dict : s.reg (di b)<radix P n) (payload : s.reg (pay b)<radix P n) :
    ∃ t ≤ 30, ∃ z, Exec P X Y tape (recordSetup b col) s t z ∧ z.mem=s.mem ∧ Keep s z ∧
      z.reg 51=p.1.val ∧ z.reg 52=p.2.val ∧ z.reg 39=s.mem (s.reg (dir col)+2*coord p col) ∧
      z.reg 59=s.mem (s.reg (dir col)+2*coord p col+1) ∧
      z.reg 54=s.reg (di b) ∧ z.reg 64=s.reg (pay b) ∧ z.reg 70=dst n p b col := by
  refine ⟨21,by decide,_,straight_exec P X Y (recordSetupCode b col) tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [recordSetupCode, calculate, Prim.eval, Data.write,
      show j ≠ 51 by omega, show j ≠ 52 by omega, show j ≠ 53 by omega,
      show j ≠ 39 by omega, show j ≠ 59 by omega, show j ≠ 54 by omega,
      show j ≠ 64 by omega, show j ≠ 70 by omega, if_false]
  have ix := (indexCell n p).isLt
  have np : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have nn : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_of_pos_right n np
  have i : p.1.val < radix P n := p.1.isLt.trans (by omega)
  have j : p.2.val < radix P n := p.2.isLt.trans (by omega)
  have c2 : 2 < radix P n := by omega
  have c37 : 37 < radix P n := by omega
  have c16 : 16 < radix P n := by omega
  have c8 : 8 < radix P n := by omega
  have c4 : 4 < radix P n := by omega
  have dbl : 2*coord p col < radix P n := by omega
  have ptr : s.reg (dir col)+2*coord p col < radix P n := by omega
  have n2 : n^2 < radix P n := by omega
  have m37 : 37*n^2 < radix P n := by omega
  have a37 : 1+37*n^2 < radix P n := by omega
  have m16 : 16*(indexCell n p).val < radix P n := by omega
  have a16 : 1+37*n^2+16*(indexCell n p).val < radix P n := by omega
  have a8 : 1+37*n^2+16*(indexCell n p).val+8 < radix P n := by omega
  have a4 : 1+37*n^2+16*(indexCell n p).val+4 < radix P n := by omega
  have a84 : 1+37*n^2+16*(indexCell n p).val+8+4 < radix P n := by omega
  cases b <;> cases col <;>
    simp (config := {decide := true}) only [di,pay,coord,dir,if_true,if_false]
      at addr rounds plan dict payload dbl ptr <;>
    simp (config := {decide := true}) only [recordSetupCode,calculate,Prim.eval,Op.eval,Data.write,
      dst,dir,coord,di,pay,if_false,if_true,h74,base.1,base.2.1,base.2.2,indexCell_div,indexCell_rem,
      Nat.add_zero,Nat.zero_mod,← sq,Nat.mod_eq_of_lt i,Nat.mod_eq_of_lt j,
      Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c37,Nat.mod_eq_of_lt c16,Nat.mod_eq_of_lt c8,
      Nat.mod_eq_of_lt c4,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt ptr,Nat.mod_eq_of_lt addr,
      Nat.mod_eq_of_lt rounds,Nat.mod_eq_of_lt plan,Nat.mod_eq_of_lt dict,Nat.mod_eq_of_lt payload,
      Nat.mod_eq_of_lt n2,Nat.mod_eq_of_lt m37,Nat.mod_eq_of_lt a37,Nat.mod_eq_of_lt m16,
      Nat.mod_eq_of_lt a16,Nat.mod_eq_of_lt a8,Nat.mod_eq_of_lt a4,Nat.mod_eq_of_lt a84,
      and_self]

end XYSort.RAM.Endpt
end

-- Solutions.AllRecords
section
namespace XYSort.RAM.Endpt
variable {n : ℕ}
def GoodCell (P : Program) (X Y : Fin n → ℝ) (Live : Data → Prop) (cmd : Bool → Bool → Cmd)
    (G : Cell n → Bool → Bool → Finset (Cell n)) (rank : Cell n → ℕ) :=
  ∀ (s : Data) (p : Cell n) (b col : Bool) (tape : ℕ → Fin (radix P n)),
    Live s → s.reg 74 = (indexCell n p).val →
    ∃ u ≤ 110000 * (Nat.log 2 (Nat.log 2 n)+1), ∃ z,
      Exec P X Y tape (cmd b col) s u z ∧ Live z ∧ z.reg 74 = s.reg 74 ∧ z.reg 75 = s.reg 75 ∧
      MS.Frame s z (dst n p b col) 4 ∧ Cover4 z (dst n p b col) n (G p b col) rank

def oneRecord (cmd : Bool → Bool → Cmd) : Cmd :=
  .seq (cmd false false) (.seq (cmd true false) (.seq (cmd false true) (cmd true true)))

def recordsInit : List Prim := [.const 74 0, .bin 75 .mul 0 0, .bin 75 .sub 75 1]

def allRecords (cmd : Bool → Bool → Cmd) : Cmd :=
  .seq (straight recordsInit) (rangeLoop 74 75 1 (oneRecord cmd))

theorem allRecords_safe {cmd : Bool → Bool → Cmd} (safe : ∀ b col, ClockSafe (cmd b col)) :
    ClockSafe (allRecords cmd) := by
  change (true && ((oneRecord cmd).clockSafe && true)) = true
  unfold ClockSafe at safe
  simp [oneRecord, Cmd.clockSafe, safe]

theorem allRecords_det {cmd : Bool → Bool → Cmd} (det : ∀ b col, ClockDeterministic (cmd b col)) :
    ClockDeterministic (allRecords cmd) := by
  change (true && (true && ((oneRecord cmd).clockDeterministic && true))) = true
  unfold ClockDeterministic at det
  simp [oneRecord, Cmd.clockDeterministic, det]

private theorem oneRecord_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (p : Cell n)
    (Live : Data → Prop) (cmd : Bool → Bool → Cmd)
    (G : Cell n → Bool → Bool → Finset (Cell n)) (rank : Cell n → ℕ)
    (live : Live s) (good : GoodCell P X Y Live cmd G rank) (h74 : s.reg 74 = (indexCell n p).val) :
    ∃ u ≤ 440000 * (Nat.log 2 (Nat.log 2 n)+1), ∃ z,
      Exec P X Y tape (oneRecord cmd) s u z ∧ Live z ∧ z.reg 74 = s.reg 74 ∧ z.reg 75 = s.reg 75 ∧
      MS.Frame s z (1+37*n^2+16*(indexCell n p).val) 16 ∧
      ∀ b col, Cover4 z (dst n p b col) n (G p b col) rank := by
  obtain ⟨t₁,h₁,s₁,e₁,l₁,r₁,u₁,f₁,c₁⟩ := good s p false false tape live h74
  obtain ⟨t₂,h₂,s₂,e₂,l₂,r₂,u₂,f₂,c₂⟩ :=
    good s₁ p true false (dropTape tape t₁) l₁ (r₁.trans h74)
  obtain ⟨t₃,h₃,s₃,e₃,l₃,r₃,u₃,f₃,c₃⟩ :=
    good s₂ p false true (dropTape (dropTape tape t₁) t₂) l₂ (r₂.trans (r₁.trans h74))
  obtain ⟨t₄,h₄,s₄,e₄,l₄,r₄,u₄,f₄,c₄⟩ :=
    good s₃ p true true (dropTape (dropTape (dropTape tape t₁) t₂) t₃) l₃
      (r₃.trans (r₂.trans (r₁.trans h74)))
  refine ⟨t₁+(t₂+(t₃+t₄)), by omega, s₄, .seq e₁ (.seq e₂ (.seq e₃ e₄)), l₄,
    by rw [r₄,r₃,r₂,r₁], by rw [u₄,u₃,u₂,u₁], ?_, ?_⟩
  · simp [dst] at f₁ f₂ f₃ f₄
    intro i hi
    rw [f₄ i (by omega), f₃ i (by omega), f₂ i (by omega), f₁ i (by omega)]
  · simp [dst] at f₂ f₃ f₄
    intro b col
    cases b <;> cases col
    · apply c₁.move
      intro j hj
      simp [dst]
      rw [f₄ _ (by omega), f₃ _ (by omega), f₂ _ (by omega)]
    · apply c₃.move
      intro j hj
      simp [dst]
      rw [f₄ _ (by omega)]
    · apply c₂.move
      intro j hj
      simp [dst]
      rw [f₄ _ (by omega), f₃ _ (by omega)]
    · exact c₄

private theorem records_init (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (Live : Data → Prop) (hn : 0 < n) (space : n^2 < radix P n)
    (base : MS.Base n s)
    (upd : ∀ v, Live v → ∀ j, j=74 ∨ j=75 → ∀ k, Live (v.write (radix P n) j k))
    (live : Live s) :
    ∃ z, Exec P X Y tape (straight recordsInit) s 3 z ∧ Live z ∧
      z.reg 74 = 0 ∧ z.reg 75 = n^2-1 := by
  refine ⟨_,straight_exec P X Y recordsInit tape s,?_,?_,?_⟩
  · simp only [recordsInit, calculate, Prim.eval]
    exact upd _ (upd _ (upd _ live 74 (.inl rfl) _) 75 (.inr rfl) _) 75 (.inr rfl) _
  · simp [recordsInit, calculate, Prim.eval, Data.write]
  · have h : 0 < n^2 := pow_pos hn _
    simp (config := {decide := true}) only [recordsInit, calculate, Prim.eval, Op.eval, Data.write,
      if_false, if_true, base.1, base.2.1, ← sq, Nat.mod_eq_of_lt space,
      show n^2 + radix P n - 1 = n^2 - 1 + radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show n^2 - 1 < radix P n by omega)]

theorem allRecords_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (Live : Data → Prop) (cmd : Bool → Bool → Cmd)
    (G : Cell n → Bool → Bool → Finset (Cell n)) (rank : Cell n → ℕ)
    (hn : 0 < n) (space : n^2 < radix P n) (base : ∀ v, Live v → MS.Base n v)
    (upd : ∀ v, Live v → ∀ j, j=74 ∨ j=75 → ∀ k, Live (v.write (radix P n) j k))
    (live : Live s) (good : GoodCell P X Y Live cmd G rank) :
    ∃ t ≤ 500000*budget n, ∃ z, Exec P X Y tape (allRecords cmd) s t z ∧ Live z ∧
      ∀ p b col, Cover4 z (dst n p b col) n (G p b col) rank := by
  obtain ⟨y,setup,ly,y74,y75⟩ := records_init P X Y tape s Live hn space (base _ live) upd live
  let I (i : ℕ) (a : Data) := Live a ∧
    ∀ p : Cell n, (indexCell n p).val < i → ∀ b col, Cover4 a (dst n p b col) n (G p b col) rank
  have init : I 0 y := ⟨ly,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have body_ok (i : ℕ) (hi : i < n^2) (a : Data) (w : ℕ → Fin (radix P n))
      (a74 : a.reg 74 = 0+i) (a75 : a.reg 75 = 0+n^2-1) (_a1 : a.reg 1 = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (oneRecord cmd) a t z ∧ 0 ≤ t ∧
        t ≤ 440000 * (Nat.log 2 (Nat.log 2 n)+1) ∧
        z.reg 74 = 0+i ∧ z.reg 75 = 0+n^2-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 74 (0+i+1)) := by
    let p := (indexCell n).symm ⟨i,hi⟩
    have hp : (indexCell n p).val = i := by simp [p]
    obtain ⟨t,ht,z,run,lz,z74,z75,frame,cover⟩ :=
      oneRecord_correct P X Y w a p Live cmd G rank inv.1 good (by omega)
    refine ⟨t,z,run,Nat.zero_le _,ht,z74.trans a74,z75.trans a75,(base _ lz).2.1,
      upd _ lz 74 (.inl rfl) _,?_⟩
    intro q hq b col
    by_cases e : (indexCell n q).val = i
    · have eq : q = p := (indexCell n).injective (Fin.ext (e.trans hp.symm))
      subst q
      exact (cover b col).move (fun _ _ => rfl)
    · apply (inv.2 q (by omega) b col).move
      intro j hj
      exact frame _ (Or.inl (by unfold dst; split_ifs <;> omega))
  have hn2 : 0 < n^2 := pow_pos hn _
  obtain ⟨t,z,run,_,cost,_,_,_,lz,cover⟩ :=
    exec_range_bounds P X Y (dropTape tape 3) y (oneRecord cmd) I (fun _ => 0)
      (fun _ => 440000 * (Nat.log 2 (Nat.log 2 n)+1))
      (cur := 74) (last := 75) (one := 1) (base := 0) (m := n^2)
      (by decide) (by decide) (by omega) (by omega) y74 (by omega) (base _ ly).2.1 init body_ok
  refine ⟨3+t,?_,z,.seq setup run,lz,fun p => cover p (indexCell n p).isLt⟩
  rw [rangeCost_const, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (Nat.log 2 (Nat.log 2 n)+1)] at cost
  have nl : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (by omega)
  unfold budget at nl ⊢
  omega

end XYSort.RAM.Endpt
end

-- Solutions.RankCatalog
section
namespace XYSort.RAM.Endpt
open MS WT Filter
variable {n d a q : ℕ} [NeZero d] {X Y : Fin n → ℝ} {x : Cell n → Fin d}
  {A B : Fin n → ℤ} {s : Data}
def collectRanks (b col : Bool) := Cmd.seq (recordSetup b col) (emitPacket b)

theorem collect_safe (b col : Bool) : ClockSafe (collectRanks b col) :=
  Bool.and_eq_true_iff.mpr ⟨recordSetup_safe b col,emitPacket_safe b⟩

theorem collect_det (b col : Bool) : ClockDeterministic (collectRanks b col) :=
  Bool.and_eq_true_iff.mpr ⟨recordSetup_det b col,emitPacket_det b⟩

theorem catalog_space (hn : 120000000 ≤ n) : 1+53*n^2 < n^70 := by
  have h : 55*n^2 ≤ n^70 := by
    rw [show 70=68+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 55 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have : 9 ≤ n^2 := by exact Nat.pow_le_pow_left (by omega : 3 ≤ n) 2
  omega

set_option maxHeartbeats 1600000 in
theorem catalog_cell :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d)
        (A B : Fin n → ℤ) (a q : ℕ) (s : Data),
      Model X Y x A B → Catalog X Y x A B a q s →
      GoodCell P X Y (Live n s) collectRanks (partGuesses x X Y A B)
        (sampleRank x (trueRank X Y)) := by
  filter_upwards [emitPacket_correct,eventually_ge_atTop 120000000] with n ask hn
  intro P hf X Y d inst x A B a q s model cat v p b col tape live idx
  have high := catalog_space hn
  have room := radix_power_lt P n (a:=70) (by omega)
  have guide := cat.guides p col
  have grid := cat.grids b
  let u := directory s p col
  have hu : 1+53*n^2 ≤ u := guide.start
  have ad : v.reg (dir col)+2*coord p col = u := by
    unfold u directory; rw [live.reg _ (by unfold dir; split <;> omega)]
  have dct := live.reg (di b) (by unfold di; split <;> omega)
  have pay' := live.reg (pay b) (by unfold pay; split <;> omega)
  have rds : v.mem (v.reg (dir col)+2*coord p col)=s.mem u := by rw [ad,live.hi _ hu]
  have ptr : v.mem (v.reg (dir col)+2*coord p col+1)=s.mem (u+1) := by
    rw [ad,live.hi _ (by omega)]
  have ok := live.ready cat.space cat.ready
  obtain ⟨l,hl,w,ew,mw,kw,ri,rj,rd,pp,dd,py,out⟩ :=
    recordSetup_correct P X Y tape v p b col ok.base idx (high.trans room)
      (by rw [ad]; exact guide.bound.trans room)
      (by rw [rds]; exact guide.small.trans room)
      (by rw [ptr]; have h : s.mem (u+1)+2*n+3<n^70 := guide.hi; omega)
      (by rw [dct]; exact (Nat.le_add_right _ _).trans_lt (grid.hiD.trans room))
      (by rw [pay']; exact (Nat.le_add_right _ _).trans_lt (grid.hiP.trans room))
  have lw : Live n s w :=
    ⟨fun i hi => (congrFun mw i).trans (live.mem i hi),fun i hi =>
      (kw i (by omega)).trans (live.reg i hi)⟩
  let H := selectedScales x X Y A B col p
  have hH : H.card ≤ 72*(Lpar n)^22 := by
    cases col
    · exact (model.guess.1 p.1).1
    · exact (model.guess.1 p.2).2
  have tables : SearchTables w q (toListNat A) (toListNat B) b (chosenCells x) H := by
    refine ⟨by rw [dd,dct]; exact grid.hiD,by rw [pp,ptr]; exact guide.hi,
      rd.trans (rds.trans guide.rounds),?_,lw.plan guide.lo guide.plan (pp.trans ptr)⟩
    rw [model.sums]
    exact lw.dict grid.loD grid.dict (dd.trans dct)
  have lim : w.reg 70+4 < n^70 := by
    have := (indexCell n p).isLt
    rw [out]; unfold dst; split_ifs <;> omega
  have run' := ask P hf X Y (dropTape tape l) w a q _ _ cat.limit (lw.ready cat.space cat.ready)
    b (chosenCells x) p H (sampleRank x (trueRank X Y)) hH ri rj tables model.length_nat cat.nonempty
  rw [model.sums,py,pay'] at run'
  obtain ⟨t,ht,z,ez,kz,mz,cover⟩ := run' grid.hiP lim (lw.payload grid.loP grid.payload)
  rw [out] at mz cover
  have keep := kw.trans kz
  refine ⟨l+t,by omega,z,.seq ew ez,lw.step kz mz,keep 74 (by decide),keep 75 (by decide),
    fun i hi => (mz i hi).trans (congrFun mw i),cover⟩

end XYSort.RAM.Endpt
end

-- Solutions.RankPass
section
namespace XYSort.RAM.Endpt
open MS WT Filter
def rankPass := Cmd.seq (allRecords collectRanks) (.bin 32 .add 80 9)

theorem rankPass_safe : ClockSafe rankPass :=
  Bool.and_eq_true_iff.mpr ⟨allRecords_safe collect_safe,rfl⟩

theorem rankPass_det : ClockDeterministic rankPass :=
  Bool.and_eq_true_iff.mpr ⟨allRecords_det collect_det,rfl⟩

theorem rankPass_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d)
        (A B : Fin n → ℤ) (a q : ℕ) (s : Data),
      Model X Y x A B → Catalog X Y x A B a q s → ∀ tape,
      ∃ t ≤ 500001*budget n, ∃ z, Exec P X Y tape rankPass s t z ∧ RankData X Y z := by
  filter_upwards [catalog_cell,eventually_ge_atTop 120000000] with n cell hn
  intro P hf X Y d inst x A B a q s model cat tape
  have room := radix_power_lt P n (a:=70) (by omega)
  have fine := catalog_space hn
  have space : n^2 < radix P n := by omega
  have base (z : Data) (h : Live n s z) := (h.ready cat.space cat.ready).base
  obtain ⟨u,hu,w,ew,lw,cover⟩ := allRecords_correct P X Y tape s _ _ _ _ (by omega) space base
    (fun v hv j hj k => hv.upd _ _ (by omega) k) (Live.refl s) (cell P hf X Y x A B a q s model cat)
  have ls := lw.upd (radix P n) 32 (by decide) (w.reg 80+w.reg 9)
  have size := Label.sample_size_bound x
  have len : sampleSize x < radix P n := by omega
  have pos : 0 < budget n := by
    unfold budget
    have nh : 0 < n := by omega
    positivity
  refine ⟨u+1,by omega,_,.seq ew (.prim (.bin 32 .add 80 9)),?_⟩
  apply rankData_of_cover X Y x A B _ (base _ ls).1 _ (ls.sample cat.sample) model
  · exact cover
  · change (w.reg 80+w.reg 9)%radix P n = _
    rw [lw.reg 80 (by decide),cat.size,(base _ lw).2.2,Nat.add_zero,Nat.mod_eq_of_lt len]

theorem TableBuilder.ranks {cmd : Cmd} {K : ℕ} (build : TableBuilder cmd K) :
    RanksFromIndex (.seq cmd rankPass) (K+500001) := by
  obtain ⟨safe,det,b⟩ := build
  refine ⟨Bool.and_eq_true_iff.mpr ⟨safe,rankPass_safe⟩,
    Bool.and_eq_true_iff.mpr ⟨det,rankPass_det⟩,?_⟩
  filter_upwards [b,rankPass_correct] with n init pass
  intro P hf X Y d inst x A B model counts tape s a q ha lo zero sample ok
  obtain ⟨u,hu,w,ew,cat⟩ := init P hf X Y x A B model counts tape s a q ha lo zero sample ok
  obtain ⟨v,hv,z,ez,endp⟩ := pass P hf X Y x A B a q w model cat (dropTape tape u)
  exact ⟨u+v,by rw [Nat.add_mul]; omega,z,.seq ew ez,endp⟩

end XYSort.RAM.Endpt
end

-- Solutions.IndexSampleMove
section
namespace XYSort.RAM.WT.CSort
open MS
variable {n m : ℕ} {s z : Data}
def setup : List Prim :=
  [.bin 2 .mul 0 0, .bin 3 .mul 2 2, .bin 4 .mul 3 3, .bin 4 .mul 4 3,
   .bin 33 .mul 4 0, .bin 34 .mul 33 0, .bin 35 .mul 34 0,
   .bin 36 .add 34 2, .const 3 2, .bin 36 .add 36 3,
   .const 3 4, .bin 32 .mul 3 2, .bin 32 .add 1 32,
   .const 30 1, .bin 31 .add 80 9]

def forward : List Prim :=
  [.bin 2 .sub 30 1,.bin 3 .add 32 2,.load 4 3,
   .bin 5 .add 33 2,.store 5 4,.bin 6 .add 36 4,.store 6 2]

def backward : List Prim :=
  [.bin 2 .sub 30 1,.bin 3 .add 33 2,.load 4 3,
   .bin 5 .add 36 4,.load 5 5,.bin 6 .add 34 30,.store 6 5]

def pad : List Prim :=
  [.store 34 9,.bin 2 .add 34 80,.bin 2 .add 2 1,.store 2 9]

def copyIn := Cmd.seq (straight setup) (rangeLoop 30 31 1 (straight forward))

def copyOut := Cmd.seq (straight setup)
    (.seq (rangeLoop 30 31 1 (straight backward)) (straight pad))

structure Regs (n : ℕ) (s : Data) : Prop where
  base : Base n s
  r32 : s.reg 32=1+4*n^2
  r33 : s.reg 33=n^13
  r34 : s.reg 34=n^14
  r35 : s.reg 35=n^15
  r36 : s.reg 36=inverse n

theorem Regs.move (h : Regs n s) (k : Stable s z 31) : Regs n z :=
  ⟨⟨(k _ (by decide)).trans h.base.1,(k _ (by decide)).trans h.base.2.1,
    (k _ (by decide)).trans h.base.2.2⟩,(k _ (by decide)).trans h.r32,
    (k _ (by decide)).trans h.r33,(k _ (by decide)).trans h.r34,
    (k _ (by decide)).trans h.r35,(k _ (by decide)).trans h.r36⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
set_option maxHeartbeats 900000 in
theorem setup_run (h : Room n (radix P n)) (hm : m ≤ n^2) (base : Base n s)
    (m80 : s.reg 80=m) :
    ∃ z, Exec P X Y tape (straight setup) s 15 z ∧ z.mem=s.mem ∧ Stable s z 36 ∧
      Regs n z ∧ z.reg 30=1 ∧ z.reg 31=m := by
  obtain ⟨hn,lo,_,l,r,t,c⟩ := h
  unfold inverse at r
  have cap (k : ℕ) (hk : k≤16) := (Nat.pow_le_pow_right (by omega : 0<n) hk).trans_lt c
  have fit := input_fits (n:=n) P
  refine ⟨_,straight_exec P X Y setup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,
      show j≠30 by omega,show j≠31 by omega,show j≠32 by omega,show j≠33 by omega,
      show j≠34 by omega,show j≠35 by omega,show j≠36 by omega,if_false]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals
    simp (config := {decide := true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,Base,base.1,base.2.1,base.2.2,m80,Nat.add_zero,
      show n*n=n^2 by ring,Nat.mod_eq_of_lt (cap 2 (by decide)),
      show n^2*n^2=n^4 by ring,Nat.mod_eq_of_lt (cap 4 (by decide)),
      show n^4*n^4=n^8 by ring,Nat.mod_eq_of_lt (cap 8 (by decide)),
      show n^8*n^4=n^12 by ring,Nat.mod_eq_of_lt (cap 12 (by decide)),
      show n^12*n=n^13 by ring,Nat.mod_eq_of_lt (cap 13 (by decide)),
      show n^13*n=n^14 by ring,Nat.mod_eq_of_lt (cap 14 (by decide)),
      show n^14*n=n^15 by ring,Nat.mod_eq_of_lt (cap 15 (by decide)),
      Nat.mod_eq_of_lt (show n^14+n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show n^14+n^2+2<radix P n by omega),
      Nat.mod_eq_of_lt (show 4*n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show 2<radix P n by omega),
      Nat.mod_eq_of_lt (show 4<radix P n by omega),
      Nat.mod_eq_of_lt (show m<radix P n by omega),inverse,and_self]

private theorem sub1 {R i : ℕ} (lt : i<R) : (1+i+R-1)%R=i := by
  rw [show 1+i+R-1=i+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lt]

theorem forward_run (h : Room n (radix P n)) (r : Regs n s) (i p : ℕ)
    (hi : i<n^2) (hp : p<n^2) (cur : s.reg 30=1+i) (load : s.mem (1+4*n^2+i)=p) :
    ∃ z, Exec P X Y tape (straight forward) s 7 z ∧ Stable s z 6 ∧
      (∀ j, z.mem j=if j=inverse n+p then i else if j=n^13+i then p else s.mem j) := by
  obtain ⟨_,lo,_,l,u,t,c⟩ := h
  have up : n^14≤ inverse n := by unfold inverse; omega
  refine ⟨_,straight_exec P X Y forward tape s,?_,?_⟩
  · intro j hj
    simp only [forward,calculate,Prim.eval,Data.store,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,if_false]
  intro j
  simp (config := {decide := true}) only [forward,calculate,Prim.eval,Data.write,Data.store,
    Op.eval,if_true,if_false,r.base.2.1,r.r32,r.r33,r.r36,cur,
    sub1 (by omega : i<radix P n),Nat.mod_eq_of_lt (show 1+4*n^2+i<radix P n by omega),
    load,Nat.mod_eq_of_lt (show p<radix P n by omega),
    Nat.mod_eq_of_lt (show n^13+i<radix P n by omega),
    Nat.mod_eq_of_lt (show inverse n+p<radix P n by omega)]

theorem backward_run (h : Room n (radix P n)) (r : Regs n s) (i p v : ℕ)
    (hi : i<n^2) (hp : p<n^2) (hv : v<n^2) (cur : s.reg 30=1+i)
    (load : s.mem (n^13+i)=p) (rank : s.mem (inverse n+p)=v) :
    ∃ z, Exec P X Y tape (straight backward) s 7 z ∧ Stable s z 6 ∧
      (∀ j, z.mem j=if j=n^14+(i+1) then v else s.mem j) := by
  obtain ⟨_,lo,_,l,u,t,c⟩ := h
  have up : n^14+n^2+2=inverse n := rfl
  refine ⟨_,straight_exec P X Y backward tape s,?_,?_⟩
  · intro j hj
    simp only [backward,calculate,Prim.eval,Data.store,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,if_false]
  intro j
  simp (config := {decide := true}) only [backward,calculate,Prim.eval,Data.write,Data.store,
    Op.eval,if_true,if_false,r.base.2.1,r.r33,r.r34,r.r36,cur,
    sub1 (by omega : i<radix P n),Nat.mod_eq_of_lt (show n^13+i<radix P n by omega),
    load,Nat.mod_eq_of_lt (show p<radix P n by omega),
    Nat.mod_eq_of_lt (show inverse n+p<radix P n by omega),rank,
    Nat.mod_eq_of_lt (show v<radix P n by omega) ,
    Nat.mod_eq_of_lt (show n^14+(1+i)<radix P n by omega)]
  rw [Nat.add_comm 1 i]

theorem pad_run (h : Room n (radix P n)) (r : Regs n s) (hm : m≤n^2) (m80 : s.reg 80=m) :
    ∃ z, Exec P X Y tape (straight pad) s 4 z ∧ Stable s z 2 ∧
      (∀ j, z.mem j=if j=n^14+(m+1) then 0 else if j=n^14 then 0 else s.mem j) := by
  obtain ⟨_,lo,_,l,u,t,c⟩ := h
  unfold inverse at u
  refine ⟨_,straight_exec P X Y pad tape s,?_,?_⟩
  · intro j hj
    simp only [pad,calculate,Prim.eval,Data.store,Data.write,show j≠2 by omega,if_false]
  intro j
  simp (config := {decide := true}) only [pad,calculate,Prim.eval,Data.write,Data.store,
    Op.eval,if_true,if_false,r.base.2.1,r.base.2.2,r.r34,m80,
    Nat.mod_eq_of_lt (show n^14+m<radix P n by omega),Nat.add_assoc,
    Nat.mod_eq_of_lt (show n^14+(m+1)<radix P n by omega)]

end XYSort.RAM.WT.CSort
end

-- Solutions.IndexSampleLoop
section
namespace XYSort.RAM.WT.CSort
open MS Bucket Trie Endpt
variable {n d : ℕ} [NeZero d] {s z : Data} {x : Cell n → Fin d}
def Far (n : ℕ) (s z : Data) :=
  ∀ j, j<n^13 ∨ n^16 ≤ j → z.mem j=s.mem j

noncomputable def ID (x : Cell n → Fin d) (X Y : Fin n → ℝ) (i : Fin (sampleSize x)) :=
  (indexCell n (sampleEntry x (trueRank X Y) (trueRank_inj X Y) i)).val

private theorem id_inj (x : Cell n → Fin d) (X Y : Fin n → ℝ) :
    Function.Injective (ID x X Y) :=
  fun _ _ eq => entries_inj x X Y ((indexCell n).injective (Fin.ext eq))

private theorem id_lt (x : Cell n → Fin d) (X Y : Fin n → ℝ) (i : Fin (sampleSize x)) :
    ID x X Y i < n^2 := (indexCell n _).isLt

def Copied (x : Cell n → Fin d) (X Y : Fin n → ℝ) (t : ℕ) (z : Data) :=
  ∀ i : Fin (sampleSize x), i.val<t →
    z.mem (n^13+i.val)=ID x X Y i ∧ z.mem (inverse n + ID x X Y i)=i.val

def Ranks (x : Cell n → Fin d) (X Y : Fin n → ℝ) (s : Data) :=
  ∀ p ∈ chosenCells x, s.mem (inverse n+(indexCell n p).val)=sampleRank x (trueRank X Y) p

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem copyIn_run (h : Room n (radix P n)) (base : Base n s) (m80 : s.reg 80=sampleSize x)
    (sample : Locate.Sample X Y x s (1+4*n^2)) :
    ∃ z, Exec P X Y tape copyIn s (15+(10*sampleSize x+2)) z ∧
      Stable s z 36 ∧ Far n s z ∧ Regs n z ∧ Arr z (n^13) (entries x X Y) ∧ Ranks x X Y z := by
  have hm := Label.sample_size_bound x
  obtain ⟨u,eu,mu,su,ru,u30,u31⟩ := setup_run P X Y tape h hm base m80
  have src := h.src
  have l := h.left
  have r := h.right
  have top := h.top
  have cap := h.fit
  have inv : inverse n=n^14+n^2+2 := rfl
  let I := fun t z => Stable s z 36 ∧ Far n s z ∧ Regs n z ∧ Copied x X Y t z
  have init : I 0 u := ⟨su,fun j _ => congrFun mu j,ru,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have step (t) (ht : t<sampleSize x) (v : Data) (w : ℕ → Fin (radix P n))
      (cur : v.reg 30=1+t) (last : v.reg 31=1+sampleSize x-1)
      (one : v.reg 1=1) (iv : I t v) :
      ∃ z, Exec P X Y w (straight forward) v 7 z ∧
        z.reg 30=1+t ∧ z.reg 31=1+sampleSize x-1 ∧ z.reg 1=1 ∧
        I (t+1) (z.write (radix P n) 30 (1+t+1)) := by
    let i : Fin (sampleSize x) := ⟨t,ht⟩
    have capi := id_lt x X Y i
    have load : v.mem (1+4*n^2+t)=ID x X Y i :=
      (iv.2.1 _ (by omega)).trans (sample i)
    obtain ⟨z,ez,sz,mz⟩ := forward_run P X Y w h iv.2.2.1 t _ (by omega) capi cur load
    let y := z.write (radix P n) 30 (1+t+1)
    have sy : Stable v y 31 := fun j hj =>
      (show y.reg j=z.reg j from if_neg (by omega)).trans (sz j (by omega))
    refine ⟨z,ez,(sz 30 (by decide)).trans cur,(sz 31 (by decide)).trans last,
      (sz 1 (by decide)).trans one,fun j hj => (sy _ (by omega)).trans (iv.1 j hj),
      ?_,iv.2.2.1.move sy,?_⟩
    · intro j hj
      exact (show z.mem j=v.mem j by rw [mz,if_neg (by omega),if_neg (by omega)]).trans (iv.2.1 _ hj)
    change Copied x X Y (t+1) z
    intro j hj
    have capj := id_lt x X Y j
    rw [mz,mz,if_neg (show n^13+j.val ≠ inverse n+ID x X Y i by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|e
    · have ne : ID x X Y j ≠ ID x X Y i :=
        (id_inj x X Y).ne (fun e => lt.ne (congrArg Fin.val e))
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact iv.2.2.2 j lt
    · have je : j=i := Fin.ext e
      rw [je,if_pos rfl,if_pos rfl]
      exact ⟨rfl,rfl⟩
  obtain ⟨z,ez,_,_,_,sz,fz,rz,out⟩ := exec_range (m:=sampleSize x) (base:=1)
    (cur:=30) (last:=31) (one:=1) P X Y (dropTape tape 15) u (straight forward) I 7
    (by decide) (by decide) (by omega) (by omega) u30 (by omega) ru.base.2.1 init step
  refine ⟨z,.seq eu ez,sz,fz,rz,?_,?_⟩
  · intro j hj
    have hi : j<sampleSize x := by rwa [entries_len] at hj
    simp only [entries,List.getElem_ofFn]
    exact (out ⟨j,hi⟩ hi).1
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ((entries_mem (X:=X) (Y:=Y) _).mpr hp)
  exact (out i i.isLt).2.trans (sampleEntry_spec _ _ (trueRank_inj X Y) i).2.symm

theorem copyOut_run {y : ℕ → Cell n} (h : Room n (radix P n)) (base : Base n s)
    (m80 : s.reg 80=sampleSize x) (ranks : Ranks x X Y s)
    (cells : ∀ i<sampleSize x, s.mem (n^13+i)=(indexCell n (y i)).val)
    (valid : ∀ i<sampleSize x, y i ∈ chosenCells x) :
    ∃ z, Exec P X Y tape copyOut s (15+((10*sampleSize x+2)+4)) z ∧
      Stable s z 36 ∧ Far n s z ∧
      (∀ i<sampleSize x, z.mem (n^13+i)=(indexCell n (y i)).val) ∧
      ∃ R : ℕ → ℕ, PaddedRanks (sampleSize x) y (sampleRank x (trueRank X Y)) R ∧
        ∀ i≤sampleSize x+1, z.mem (n^14+i)=R i := by
  have hm := Label.sample_size_bound x
  obtain ⟨u,eu,mu,su,ru,u30,u31⟩ := setup_run P X Y tape h hm base m80
  have src := h.src
  have l := h.left
  have r := h.right
  have top := h.top
  have cap := h.fit
  have inv : inverse n=n^14+n^2+2 := rfl
  let rank := sampleRank x (trueRank X Y)
  have rank_lt (i) (hi : i<sampleSize x) : rank (y i)<n^2 :=
    (sampleRank_lt_size _ (Finset.mem_filter.mp (valid i hi)).2).trans_le hm
  let I := fun t z => Stable s z 36 ∧ Frame s z (n^14+1) t ∧ Regs n z ∧
    ∀ i<t, z.mem (n^14+(i+1))=rank (y i)
  have init : I 0 u := ⟨su,fun j _ => congrFun mu j,ru,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have step (t) (ht : t<sampleSize x) (v : Data) (w : ℕ → Fin (radix P n))
      (cur : v.reg 30=1+t) (last : v.reg 31=1+sampleSize x-1)
      (one : v.reg 1=1) (iv : I t v) :
      ∃ z, Exec P X Y w (straight backward) v 7 z ∧
        z.reg 30=1+t ∧ z.reg 31=1+sampleSize x-1 ∧ z.reg 1=1 ∧
        I (t+1) (z.write (radix P n) 30 (1+t+1)) := by
    obtain ⟨z,ez,sz,mz⟩ := backward_run P X Y w h iv.2.2.1 t _ _ (by omega)
      (indexCell n (y t)).isLt (rank_lt t ht) cur
      ((iv.2.1 _ (by omega)).trans (cells t ht))
      ((iv.2.1 _ (by omega)).trans (ranks _ (valid t ht)))
    have sy : Stable v (z.write (radix P n) 30 (1+t+1)) 31 := fun j hj =>
      (show _=z.reg j from if_neg (by omega)).trans (sz j (by omega))
    refine ⟨z,ez,(sz 30 (by decide)).trans cur,(sz 31 (by decide)).trans last,
      (sz 1 (by decide)).trans one,fun j hj => (sy _ (by omega)).trans (iv.1 j hj),
      ?_,iv.2.2.1.move sy,?_⟩
    · intro j hj
      exact (show z.mem j=v.mem j by rw [mz,if_neg (by omega)]).trans (iv.2.1 _ (by omega))
    intro j hj
    change z.mem _=_
    rw [mz]
    split
    next e => rw [show j=t by omega]
    next e => exact iv.2.2.2 j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,rz,out⟩ := exec_range (m:=sampleSize x) (base:=1)
    (cur:=30) (last:=31) (one:=1) P X Y (dropTape tape 15) u (straight backward) I 7
    (by decide) (by decide) (by omega) (by omega) u30 (by omega) ru.base.2.1 init step
  obtain ⟨v,ev,sv,mv⟩ := pad_run P X Y (dropTape (dropTape tape 15) (10*sampleSize x+2)) h rz
    hm ((sz 80 (by decide)).trans m80)
  refine ⟨v,.seq eu (.seq ez ev),fun j hj => (sv _ (by omega)).trans (sz _ hj),
    ?_,?_,fun i => v.mem (n^14+i),⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro j hj
    rw [mv,if_neg (by omega),if_neg (by omega),fz _ (by omega)]
  · intro j hj
    rw [mv,if_neg (by omega),if_neg (by omega),fz _ (by omega),cells _ hj]
  · intro j hj
    have hn := h.big
    have pos : 0<n^2 := by positivity
    dsimp only
    rw [mv]
    split
    · exact pos
    split
    · exact pos
    have e : j-1<sampleSize x := by omega
    rw [show j=j-1+1 by omega,out _ e]
    exact rank_lt _ e
  · intro j hj
    dsimp only
    rw [mv,if_neg (by omega),if_neg (by omega),out _ hj]

end XYSort.RAM.WT.CSort
end

-- Solutions.IndexSampleSort
section
namespace XYSort.RAM.WT.CSort
open MS Bucket Trie Endpt
def sortInit : List Prim :=
  [.const 2 0,.const 3 0,.const 4 0,.const 5 0,.const 6 0,.const 7 0,.const 8 0,
   .const 18 0,.const 19 0,.const 20 0,.const 21 0,
   .bin 22 .add 33 9,.bin 23 .add 35 9,.bin 24 .add 80 9,.const 25 1]

def prepare : Cmd := .seq copyIn (.seq (straight sortInit) (.seq sortKey copyOut))

theorem prepare_safe : ClockSafe prepare := by unfold ClockSafe; decide +kernel

theorem prepare_det : ClockDeterministic prepare := by unfold ClockDeterministic; decide +kernel

variable {n d a q m : ℕ} [NeZero d] {s : Data} {x : Cell n → Fin d}
  {A B : Fin n → ℤ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
set_option maxHeartbeats 1400000 in
private theorem sortInit_run (h : Room n (radix P n)) (r : Regs n s)
    (hm : m≤n^2) (h80 : s.reg 80=m) :
    ∃ z, Exec P X Y tape (straight sortInit) s 15 z ∧ z.mem=s.mem ∧ Stable s z 25 ∧
      Limited (radix P n) z ∧ RoundRegs z (n^13) (n^15) m 1 := by
  obtain ⟨hn,src,_,l,b,t,c⟩ := h
  unfold inverse at b
  have fit := input_fits (n:=n) P
  refine ⟨_,straight_exec P X Y sortInit tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [sortInit,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,
      show j≠18 by omega,show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  have pos := radix_pos P n
  constructor
  · intro j hj
    rcases hj with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> interval_cases j <;> exact Nat.mod_lt _ pos
  simp (config := {decide := true}) only [RoundRegs,sortInit,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r.r33,r.r35,h80,r.base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (show 1<radix P n by omega),
    Nat.mod_eq_of_lt (show n^13<radix P n by omega),Nat.mod_eq_of_lt (show n^15<radix P n by omega),
    Nat.mod_eq_of_lt (show m<radix P n by omega),and_self]

set_option maxHeartbeats 900000 in
theorem prepare_correct (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (hd : modelBits n+3 ≤ n^2) (model : Model X Y x A B) (ha : a ≤ n^5)
    (ok : Ready s a q (toListNat A) (toListNat B))
    (sample : Locate.Sample X Y x s (1+4*n^2)) (r80 : s.reg 80=sampleSize x) :
    ∃ t ≤ 20000*n^2, ∃ z, Exec P X Y tape prepare s t z ∧
      Ready z a q (toListNat A) (toListNat B) ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j) ∧
      (∀ i, i<n^13 ∨ n^16 ≤ i → z.mem i=s.mem i) ∧
      ∃ (y : ℕ → Cell n) (R : ℕ → ℕ),
        (∀ b, SortedKeys (chosenCells x)
          (reprValues (sums (toListNat A) (toListNat B)) (modelBits n+3) b) (sampleSize x) y) ∧
        PaddedRanks (sampleSize x) y (sampleRank x (trueRank X Y)) R ∧
        (∀ i<sampleSize x, z.mem (n^13+i)=(indexCell n (y i)).val) ∧
        (∀ i≤sampleSize x+1, z.mem (n^14+i)=R i) := by
  have cfg := model_cfg hn hf hd model ha
  have h := room P n hn hf
  have below := (index_below hn ha).trans h.index
  have hm := Label.sample_size_bound x
  obtain ⟨u,eu,su,fu,ru,arr,ranks⟩ := copyIn_run P X Y tape h ok.base r80 sample
  let w := dropTape tape (15+(10*sampleSize x+2))
  obtain ⟨v,ev,mv,sv,lim,rv⟩ := sortInit_run P X Y w h ru hm ((su _ (by decide)).trans r80)
  have ready := ok.move (z:=v) (fun i hi => (congrFun mv i).trans (fu _ (by omega)))
    (fun j hj => (sv _ (by omega)).trans (su _ (by omega)))
  have inp : Arr v (n^13) (entries x X Y) := fun i hi => (congrFun mv _).trans (arr _ hi)
  have len := entries_len x X Y
  have l := h.left
  have r := h.right
  have top := h.top
  have cap := h.fit
  have src := h.src
  have inv : inverse n=n^14+n^2+2 := rfl
  let w' := dropTape w 15
  obtain ⟨t,ht,f,ys,ef,sf,ff,out,perm,ord⟩ := sort_run P X Y cfg w' v (entries x X Y)
    (n^13) (n^15) (by omega) (by omega) (by omega) below (by omega)
    ⟨ready,lim⟩ (by omega) (by unfold Apart; omega) ready.base (by rw [len]; exact rv) inp
  rw [len] at ht ff
  obtain ⟨y,sorted,cells⟩ := keys_of_sorted cfg perm ord out
  have rf : Ranks x X Y f := by
    intro p hp
    have lt := (indexCell n p).isLt
    rw [ff _ (by omega) (by omega),mv,ranks _ hp]
  have bf : Base n f :=
    ⟨(sf 0 (by decide)).trans ready.base.1,(sf 1 (by decide)).trans ready.base.2.1,
     (sf 9 (by decide)).trans ready.base.2.2⟩
  have f80 := (sf 80 (by decide)).trans ((sv _ (by decide)).trans ((su _ (by decide)).trans r80))
  obtain ⟨z,ez,sz,fz,cz,R,pad,rz⟩ := copyOut_run P X Y (dropTape w' t) h bf f80 rf cells
    (sorted false).mem
  have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j) : z.reg j=s.reg j :=
    (sz _ (by omega)).trans ((sf _ (by omega)).trans
      ((sv _ (by omega)).trans (su _ (by omega))))
  have mem (i : ℕ) (hi : i<n^13 ∨ n^16 ≤ i) : z.mem i=s.mem i := by
    rw [fz _ hi,ff _ (by omega) (by omega),mv,fu _ hi]
  have time := time_bound hn model.size
  exact ⟨(15+(10*sampleSize x+2))+(15+(t+(15+((10*sampleSize x+2)+4)))),
    by omega,z,.seq eu (.seq ev (.seq ef ez)),
    ok.move (fun i hi => mem i (by omega)) (fun j hj => reg _ (by omega)),
    reg,mem,y,R,sorted,pad,cz,rz⟩

end XYSort.RAM.WT.CSort
end

-- Solutions.ModelTarget
section
namespace XYSort.RAM.Endpt
open WT
theorem sample_order_spec : Build.SortSpec CSort.prepare := by
  refine ⟨CSort.prepare_safe,CSort.prepare_det,?_⟩
  intro n P X Y d inst x A B tape s a q hn hf hd model ha ok sample r80
  obtain ⟨t,ht,z,ez,ready,reg,mem,e,R,sorted,pad,arr,ranks⟩ :=
    CSort.prepare_correct P X Y tape hn hf hd model ha ok sample r80
  exact ⟨t,ht,z,ez,reg,mem,e,R,ready,(reg 80 (by decide)).trans r80,sorted,pad,arr,ranks⟩

def finishIndex := Cmd.seq (Build.construct CSort.prepare) rankPass

theorem finishIndex_correct : RanksFromIndex finishIndex 893401 :=
  (Build.constructor_correct sample_order_spec).ranks

theorem main_of_model (impl : ∃ solver C f e k, WritesModel solver finishIndex C f e k 893401) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨solver,C,f,e,k,h⟩ := impl
  exact main_of_indexed ⟨_,_,_,_,_,_,_,h,finishIndex_correct⟩

end XYSort.RAM.Endpt
end

-- Solutions.SeedFill
section
namespace XYSort.RAM.Endpt
private def seedInit : List Prim :=
  [.const 1 1, .const 9 0, .bin 3 .mul 0 0, .bin 2 .mul 3 3,
   .bin 3 .add 2 3, .bin 3 .sub 3 1]

private def seedBody : Cmd :=
  .seq (.random 4) (.seq (.store 2 4) (.bin 2 .add 2 1))

def seeds : Cmd :=
  .seq (straight seedInit) (.whileLE 2 3 seedBody)

theorem seeds_safe : ClockSafe seeds := by rfl

def seedTime (n : ℕ) := 7*n^2+14

def seedPos (n : ℕ) : Fin (n^2) ↪ Fin (seedTime n) where
  toFun i := ⟨7*i.val+9,by unfold seedTime; omega⟩
  inj' := by
    intro i j e
    have v : 7*i.val+9=7*j.val+9 := congrArg Fin.val e
    exact Fin.ext (by omega)

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem seedLoop (tape : ℕ → Fin (radix P n)) (s : Data) {a m : ℕ}
    (ha : 0 < a) (fit : a+m < radix P n) (ptr : s.reg 2 = a)
    (last : s.reg 3 = a+m-1) (inc : s.reg 1 = 1) (one : s.reg 42 = 1)
    (fuel : m < s.reg 41) (space : s.reg 41+1 < radix P n) :
    ∃ z, Exec P X Y tape (clockLoop 2 3 seedBody) s (7*m+7) z ∧
      (∀ j, j ≠ 2 → j ≠ 4 → j ≠ 41 → j ≠ 42 → z.reg j = s.reg j) ∧
      z.reg 41 + m = s.reg 41 ∧ MS.Frame s z a m ∧
      ∀ i < m, z.mem (a+i) = (tape (7*i+3)).val := by
  induction m generalizing a s tape with
  | zero =>
    let z := s.write (radix P n) 42 (s.reg 41+s.reg 42)
    have exit : ¬ z.reg 42 ≤ z.reg 41 := by
      change ¬ (s.reg 41+s.reg 42) % radix P n ≤ s.reg 41
      rw [one,Nat.mod_eq_of_lt space]
      omega
    exact ⟨z,.whileTrue (by omega) (.ifFalse (by omega) (.prim (.bin 42 .add 41 42)))
      (.whileFalse exit),fun _ _ _ _ h => if_neg h,rfl,fun _ _ => rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    let d := s.write (radix P n) 41 (s.reg 41+radix P n-s.reg 42)
    let w := tape 3
    let r := ((d.write (radix P n) 4 w.val).store 2 4).write (radix P n) 2 (s.reg 2 + s.reg 1)
    have reg (j : ℕ) (h2 : j ≠ 2) (h4 : j ≠ 4) (h41 : j ≠ 41) :
        r.reg j = s.reg j := by
      simp [r,d,Data.write,Data.store,h2,h4,h41]
    have mem (i : ℕ) : r.mem i = if i = a then w.val else s.mem i := by
      simp [r,d,Data.write,Data.store,ptr,Nat.mod_eq_of_lt w.isLt]
    have r41 : r.reg 41 = s.reg 41 - 1 := by
      change (s.reg 41+radix P n-s.reg 42) % radix P n = _
      rw [show s.reg 41+radix P n-s.reg 42 = radix P n+(s.reg 41-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    have r2 : r.reg 2 = a+1 := by
      change (s.reg 2 + s.reg 1) % radix P n = _
      rw [ptr,inc,Nat.mod_eq_of_lt (by omega)]
    have r3 : r.reg 3 = a+1+m-1 := by
      rw [reg 3 (by decide) (by decide) (by decide)]
      omega
    obtain ⟨z,loop,rest,spent,outside,inside⟩ := ih (dropTape tape 7) r (Nat.succ_pos a)
      (by omega) r2 r3 inc one (by omega) (by omega)
    refine ⟨z,?_,fun j hj hk hl hm => (rest j hj hk hl hm).trans (reg j hj hk hl),
      by omega,?_,?_⟩
    · rw [show 7*(m+1)+7 = 1+(1+(1+3))+1+(7*m+7) by omega]
      exact .whileTrue (by omega) (.ifTrue (by omega) (.seq (.prim (.bin 41 .sub 41 42))
        (.seq (.prim (.random 4)) (.seq (.prim (.store 2 4)) (.prim (.bin 2 .add 2 1)))))) loop
    · intro i hi
      rw [outside i (by omega),mem,if_neg (by omega)]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,outside a (by omega),mem,if_pos rfl]
      | succ i =>
        rw [show a+i.succ = a+1+i by omega,inside i (by omega),dropTape,
          show 7+(7*i+3) = 7*i.succ+3 by omega]

set_option maxHeartbeats 700000 in
theorem seeds_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 0 < n) (fit : n^4+n^2 < radix P n) (size : s.reg 0 = n)
    (one : s.reg 42 = 1) (fuel : n^2 < s.reg 41)
    (space : s.reg 41+1 < radix P n) :
    ∃ z, Exec P X Y tape (clockCore seeds) s (seedTime n) z ∧ MS.Base n z ∧
      (∀ j, 9 < j → j ≠ 41 → z.reg j = s.reg j) ∧ z.reg 42 = 1 ∧
      z.reg 41 + n^2 = s.reg 41 ∧ MS.Frame s z (n^4) (n^2) ∧
      ∀ i : Fin (n^2), z.mem (n^4+i.val) = (tape (seedPos n i).val).val := by
  let b := calculate P X Y tape s seedInit
  have setup : Exec P X Y tape (clockCore (straight seedInit)) s 6 b :=
    straight_exec P X Y seedInit tape s
  have ha : 0 < n^4 := by positivity
  have ptr : b.reg 2 = n^4 := by
    simp [b,seedInit,calculate,Prim.eval,Data.write,Op.eval,size,
      ← pow_two,show (n^2)^2=n^4 by ring,Nat.mod_eq_of_lt (by omega : n^2 < radix P n),
      Nat.mod_eq_of_lt (by omega : n^4 < radix P n)]
  have last : b.reg 3 = n^4+n^2-1 := by
    have add : n^4+n^2+radix P n-1 = radix P n + (n^4+n^2-1) := by omega
    simp [b,seedInit,calculate,Prim.eval,Data.write,Op.eval,size,← pow_two,
      show (n^2)^2=n^4 by ring,Nat.mod_eq_of_lt (by omega : n^2 < radix P n),
      Nat.mod_eq_of_lt (by omega : n^4 < radix P n),
      Nat.mod_eq_of_lt (by omega : 1 < radix P n),
      Nat.mod_eq_of_lt fit,add,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : n^4+n^2-1 < radix P n)]
  have inc : b.reg 1 = 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨y,loop,keep,spent,frame,inside⟩ :=
    seedLoop P X Y (dropTape tape 6) b ha fit ptr last inc one fuel space
  let z := y.write (radix P n) 42 1
  have reset : Exec P X Y (dropTape (dropTape tape 6) (7*n^2+7)) (.const 42 1) y 1 z :=
    .prim _
  have z42 : z.reg 42 = 1 := Nat.mod_eq_of_lt (by omega)
  have same (j : ℕ) (h2 : j ≠ 2) (h4 : j ≠ 4) (h41 : j ≠ 41) :
      z.reg j = b.reg j := by
    by_cases h42 : j = 42
    · subst j; exact z42.trans one.symm
    exact Eq.trans (if_neg h42) (keep j h2 h4 h41 h42)
  refine ⟨z,?_,⟨(same 0 (by decide) (by decide) (by decide)).trans size,
    (same 1 (by decide) (by decide) (by decide)).trans inc,
    (same 9 (by decide) (by decide) (by decide)).trans (Nat.zero_mod _)⟩,
    ?_,z42,spent,frame,?_⟩
  · rw [show seedTime n = 6 + ((7*n^2+7)+1) by unfold seedTime; omega]
    exact .seq setup (.seq loop reset)
  · intro j hj h
    rw [same j (by omega) (by omega) h]
    simp [b,seedInit,calculate,Prim.eval,Data.write,show j≠1 by omega,
      show j≠2 by omega,show j≠3 by omega,show j≠9 by omega]
  · intro i
    change y.mem (n^4+i.val) = (tape (7*i.val+9)).val
    rw [inside _ i.isLt,dropTape,show 6+(7*i.val+3) = 7*i.val+9 by omega]

end XYSort.RAM.Endpt
end

-- Solutions.RowsModel
section
namespace XYSort.RAM.Endpt
open Filter Finset Signed
variable {n M d : ℕ} [NeZero d] {X Y : Fin n → ℝ}
  {P : Program} {s z : Data} {U V : Fin M → IndexPair n}
theorem rows_model {R : Fin (matchingCount n) → Finset (Cell n × Cell n)}
    {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (small : ∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5)
    (size : sampleSize x=sampleLength n)
    (good : GoodSample x (trueRank X Y) (Lpar n)) (test : AcceptsModel X Y R)
    (bits : modelBits n ≤ n^2) (eq : (∑ t, (R t).card) = M)
    (count : ∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
      (univ.filter fun i => r (U i) < r (V i)).card)
    (out : RowOutput U V s z A B) : Model X Y x A B := by
  refine ⟨small,size,out.pos,out.inj,out.length,good.2.2 _ _ _ bits
    (fun i => add_nonneg (out.pos i.1).1 (out.pos i.2).2) out.inj out.length (test A B ?_)⟩
  rw [count,eq]
  exact out.loss

theorem RowOutput.load {x : Cell n → Fin d} {A B : Fin n → ℤ} {u : Data} {c : ℕ}
    (out : RowOutput U V s z A B) (size : sampleSize x=sampleLength n)
    (sample : Locate.Sample X Y x s (1+4*n^2)) (agree : ClockAgree z u)
    (one : u.reg 42=1) (fuel : WT.allowance n+(c+111600)*budget n ≤ u.reg 41)
    (cap : u.reg 41+1 < radix P n) : Loaded X Y x A B c P u := by
  obtain ⟨l,a,h₁,h₂,h₃,r50,r43,arr⟩ := out.out
  refine ⟨l,a,?_,h₁,h₂,h₃,⟨(agree.reg 0 rfl).trans out.base.1,
    (agree.reg 1 rfl).trans out.base.2.1,(agree.reg 9 rfl).trans out.base.2.2⟩,
    (agree.reg 50 rfl).trans r50,(agree.reg 43 rfl).trans r43,?_,one,fuel,cap,?_⟩
  · intro i
    rw [agree.mem,out.sample i.val (i.isLt.trans_eq size),sample]
  · intro k hk j hj
    rw [agree.mem]
    exact arr k hk j hj
  · intro j hj
    rw [agree.mem,out.blank _ hj]

end XYSort.RAM.Endpt
end

-- Solutions.RowsPrepare
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n k D : ℕ} {X Y : Fin n → ℝ} {P : Program} {s a z : Data}
def startRows := Cmd.seq (.const 1 1) (.seq (.const 9 0) Gap.orderCmd)

theorem startRows_safe : ClockSafe startRows :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Gap.order_safe⟩⟩

theorem startRows_det : ClockDeterministic startRows :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Gap.order_det⟩⟩

def rowFuel (D : ℕ) := D+2000001100000

theorem row_fuel (n D : ℕ) :
    20202*n^2 + n^2 + D*budget n + (WT.allowance n+(893401+111600)*budget n) ≤
      rowFuel D * budget n := by
  have le : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold rowFuel WT.allowance
  rw [Nat.add_mul D]
  omega

theorem rowroom (hn : 120000000 ≤ n) :
    1+7*n^2 ≤ n^3 ∧ n^3+2*n^2 ≤ n^4 ∧ n^4+n^2 ≤ n^5 := by
  have p : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have h : 8*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have j : 2*n^3 ≤ n^4 := by rw [pow_succ' n 3];exact Nat.mul_le_mul_right _ (by omega)
  have k : 2*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem clock_runtime {n t : ℕ} (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
    {s z : Data} {cmd : Cmd} (safe : ClockSafe cmd)
    (one : s.reg 42 = 1) (cap : s.reg 41+1 < radix P n)
    (run : Exec P X Y w (clockCore cmd) s t z) :
    t ≤ clockCost cmd * (s.reg 41+1) := by
  let tape : ℕ → Fin (radix P n) := fun i => w (i-1)
  have same : s.write (radix P n) 42 1 = s := by
    have he : (fun j => if j = 42 then 1 % radix P n else s.reg j) = s.reg := by
      funext j
      split
      · subst j; rw [Nat.mod_eq_of_lt (by omega),one]
      · rfl
    exact congrArg (fun r => Data.mk r s.mem) he
  have init : Exec P X Y tape (.const 42 1) s 1 s := by
    simpa only [same] using
      (show Exec P X Y tape (.const 42 1) s 1 (s.write (radix P n) 42 1) from .prim _)
  have tail : dropTape tape 1 = w := by
    funext i; dsimp only [dropTape,tape]; congr 1; omega
  have ex : Exec P X Y tape (clock cmd) s (1+t) z :=
    .seq init (by rw [tail]; exact run)
  obtain ⟨_,r,clocked,_,_,_,bound⟩ := exec_clock_full P X Y tape s cmd safe cap
  have e := (ex.unique clocked).1
  exact (show t ≤ _ from (show t ≤ 1+t by omega).trans_eq e).trans
    (bound.trans (Nat.mul_le_mul_left _ (by omega)))

def startBound (n D : ℕ) := clockCost startRows * (rowFuel D*budget n+1)

set_option maxHeartbeats 850000 in
theorem prepare_rows (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (hc : 4 ≤ k)
    (analysis : Analyzed X Y k s) (fit : ∀ i, s.mem i < radix P n)
    (initial : StartModel P s a n (rowFuel D)) (tape : ℕ → Fin (radix P n)) :
    ∃ t ≤ startBound n D, ∃ z u, Exec P X Y tape (clockCore startRows) a t z ∧
      ClockAgree u z ∧ Gap.AfterOrder X Y k u ∧
      (∀ j, n^3+2*n^2 ≤ j → u.mem j=0) ∧ z.reg 42=1 ∧ z.reg 41+1 < radix P n ∧
      n^2 + D*budget n + (WT.allowance n+(893401+111600)*budget n) ≤ z.reg 41 := by
  obtain ⟨am,a0,a32,a33,_,a41,a42,cap⟩ := initial
  have r := analysis.regs
  let b := (a.write (radix P n) 1 1).write (radix P n) 9 0
  have bm : b.mem=s.mem := am
  have base : MS.Base n b := ⟨a0,Nat.mod_eq_of_lt (by omega),Nat.zero_mod _⟩
  obtain ⟨v,hv,u,run,_,frame,after⟩ := Gap.from_analyzed P X Y (dropTape (dropTape tape 1) 1) s
    hn hf hc analysis b base (a32.trans r.2.1.symm) (a33.trans r.2.2.symm)
    (fun i => by rw [bm];exact fit i) (fun i _ => congrFun bm i)
  have ex : Exec P X Y tape startRows a (1+(1+v)) u :=
    .seq (.prim (.const 1 1)) (.seq (.prim (.const 9 0)) run)
  have fuel := row_fuel n D
  have big : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨t,z,ez,agree,_,one,le,gas⟩ := ex.clock_core_sim startRows_safe startRows_det
    (.refl _) a42 (by omega) cap tape
  have rate := clock_runtime P X Y tape startRows_safe a42 cap ez
  rw [a41] at rate
  refine ⟨t,rate,z,u,ez,agree,after,?_,one,by omega,by omega⟩
  obtain ⟨_,_,_,_,zero,_⟩ := analysis
  intro i hi
  have := (rowroom hn).1
  rw [frame i hi,bm,zero i (by omega)]

end XYSort.RAM.Endpt
end

-- Solutions.RowsDraw
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n M D : ℕ} {X Y : Fin n → ℝ} {P : Program} {s a z : Data}
def slot (n t : ℕ) : Fin (n^2) ↪ Fin (t+seedTime n) where
  toFun i := ⟨t+(seedPos n i).val,Nat.add_lt_add_left (seedPos n i).isLt _⟩
  inj' _ _ e := (seedPos n).injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))

theorem links_copy {tag : Fin M → Fin (matchingCount n)} {U V : Fin M → IndexPair n}
    (hn : 120000000 ≤ n) (hm : M ≤ sampleLength n) (src : Gap.Links s tag U V)
    (copy : ∀ j < n^4, z.mem j=s.mem j) : Gap.Links z tag U V := by
  have room := rowroom hn
  have len := sampleLength_le (by omega : 2 ≤ n)
  intro i
  have h := src i
  dsimp only at h ⊢
  have hi : i.val < M := i.isLt
  have count : i.val < sampleLength n := by
    exact hi.trans_le hm
  rw [copy (n^3+i.val) (by omega),copy (1+2*n^2+_) (by omega),
    copy (1+21*n^2+_) (by
      have b : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
      omega),copy (1+4*n^2+_) (by omega),copy (1+4*n^2+_) (by omega)]
  exact h

set_option maxHeartbeats 1100000 in
theorem draw_rows {tag : Fin M → Fin (matchingCount n)} {U V : Fin M → IndexPair n}
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (hm : M ≤ sampleLength n)
    (base : MS.Base n s) (len : s.reg 32=sampleLength n) (scale : s.reg 33=scales n)
    (count : s.reg 34=M) (src : Gap.Links s tag U V)
    (agree : ClockAgree s a) (zero : ∀ j, n^3+2*n^2 ≤ j → s.mem j=0)
    (one : a.reg 42=1) (space : a.reg 41+1 < radix P n)
    (gas : n^2 + D*budget n + (WT.allowance n+(893401+111600)*budget n) ≤ a.reg 41)
    (t : ℕ) (w : Words P n (t+seedTime n)) :
    ∃ z, Exec P X Y (dropTape (padWords P w) t) (clockCore seeds) a (seedTime n) z ∧
      RowInput P z (w ∘ slot n t) tag U V ∧
      (∀ i < n^4, z.mem i=s.mem i) ∧ z.reg 42=1 ∧ z.reg 41+1 < radix P n ∧
      D*budget n + (WT.allowance n+(893401+111600)*budget n) ≤ z.reg 41 ∧
      z.reg 41 ≤ a.reg 41 := by
  have room := rowroom hn
  have enough := room.2.2.trans_lt (radix_power_lt P n (a:=5) (by omega))
  have pos : 0 < WT.allowance n := by unfold WT.allowance; positivity
  obtain ⟨z,ez,zb,keep,z42,z41,frame,inside⟩ := seeds_correct P X Y (dropTape (padWords P w) t)
    a (by omega) enough ((agree.reg 0 rfl).trans base.1) one (by omega) space
  have copy : ∀ j < n^4, z.mem j=s.mem j := fun j hj =>
    (frame j (Or.inl hj)).trans (congrFun agree.mem _)
  refine ⟨z,ez,⟨zb,(keep 32 (by decide) (by decide)).trans ((agree.reg 32 rfl).trans len),
    (keep 33 (by decide) (by decide)).trans ((agree.reg 33 rfl).trans scale),
    (keep 34 (by decide) (by decide)).trans ((agree.reg 34 rfl).trans count),
    links_copy hn hm src copy,?_,?_⟩,copy,z42,by omega,by omega,by omega⟩
  · intro i
    rw [inside,dropTape,padWords,dif_pos (Nat.add_lt_add_left (seedPos n i).isLt _)]
    rfl
  · intro j hj wherej
    rw [frame j wherej,agree.mem,zero j hj]

end XYSort.RAM.Endpt
end

-- Solutions.RowsFinish
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n M D t c d : ℕ} [NeZero d] {X Y : Fin n → ℝ} {P : Program} {s a b z : Data}
  {cmd : Cmd} {w : Words P n (t+seedTime n)} {x : Cell n → Fin d}
  {A B : Fin n → ℤ}
def rowProgram (cmd : Cmd) := Cmd.seq startRows (.seq seeds cmd)

def rowsCap (n D : ℕ) (cmd : Cmd) :=
  startBound n D+seedTime n+clockCost cmd * (rowFuel D*budget n+1)

theorem rows_replay (det : ClockDeterministic cmd)
    {r : ℕ} {u : Data} {tape : ℕ → Fin (radix P n)}
    (pre : Exec P X Y tape (clockCore startRows) a t b)
    (draw : Exec P X Y (dropTape (padWords P w) t) (clockCore seeds) b (seedTime n) z)
    (run : Exec P X Y tape (clockCore cmd) z r u)
    (other : ℕ → Fin (radix P n)) (ok : tapeSlice P n 0 (t+seedTime n) other=w) :
    Exec P X Y other (clockCore (rowProgram cmd)) a (t+(seedTime n+r)) u := by
  refine .seq (pre.replayFixed (clock_fixed startRows_det) _)
    (.seq (draw.replay _ ?_) (run.replayFixed (clock_fixed det) _))
  intro i hi
  rw [dropTape,dropTape,padWords,dif_pos (Nat.add_lt_add_left hi _),← ok]
  simp only [tapeSlice,zero_add]

set_option maxHeartbeats 950000 in
theorem rows_finish (safe : ClockSafe cmd) (det : ClockDeterministic cmd)
    {tape : ℕ → Fin (radix P n)} {U V : Fin M → IndexPair n} {r : ℕ} {u : Data}
    (init : Exec P X Y tape (fuelSetup (rowFuel D)) s (fuelTime n) a)
    (pre : Exec P X Y tape (clockCore startRows) a t b) (ht : t ≤ startBound n D)
    (draw : Exec P X Y (dropTape (padWords P w) t) (clockCore seeds) b (seedTime n) z)
    (z42 : z.reg 42=1) (cap : z.reg 41+1 < radix P n)
    (gas : D*budget n + (WT.allowance n+(893401+111600)*budget n) ≤ z.reg 41)
    (high : z.reg 41 ≤ rowFuel D*budget n)
    (size : sampleSize x=sampleLength n) (sample : Locate.Sample X Y x z (1+4*n^2))
    (hr : r ≤ D*budget n) (run : Exec P X Y tape cmd z r u) (out : RowOutput U V z u A B) :
    ∃ j ≤ rowsCap n D cmd, t+seedTime n ≤ j ∧
      ∀ other, tapeSlice P n 0 (t+seedTime n) other = w → ∀ a',
      StartModel P s a' n (rowFuel D) → Launched P X Y s a' (rowFuel D) →
        ∃ y, Exec P X Y other (clockCore (rowProgram cmd)) a' j y ∧ Loaded X Y x A B 893401 P y := by
  obtain ⟨p,y,exec,agree,_,one,le,used⟩ := run.clock_core_sim safe det
    (.refl _) z42 (by omega) cap tape
  have cost := (clock_runtime P X Y tape safe z42 cap exec).trans
    (Nat.mul_le_mul_left (clockCost cmd) (Nat.add_le_add_right high 1))
  refine ⟨t+(seedTime n+p),by unfold rowsCap;omega,by omega,?_⟩
  intro other ok a' _ start
  obtain rfl := (init.unique (start tape)).2
  exact ⟨y,rows_replay det pre draw exec other ok,
    out.load size sample agree one (by omega) (by omega)⟩

end XYSort.RAM.Endpt
end

-- Solutions.RowsTarget
section
namespace XYSort.RAM.Endpt
open Filter Finset Signed
private theorem core_fuel {n t : ℕ} (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
    {s z : Data} {cmd : Cmd} (safe : ClockSafe cmd)
    (one : s.reg 42 = 1) (cap : s.reg 41+1 < radix P n)
    (run : Exec P X Y w (clockCore cmd) s t z) :
    z.reg 41 ≤ s.reg 41 := by
  let tape : ℕ → Fin (radix P n) := fun i => w (i-1)
  have same : s.write (radix P n) 42 1 = s := by
    have he : (fun j => if j = 42 then 1 % radix P n else s.reg j) = s.reg := by
      funext j
      split
      · subst j; rw [Nat.mod_eq_of_lt (by omega),one]
      · rfl
    exact congrArg (fun r => Data.mk r s.mem) he
  have init : Exec P X Y tape (.const 42 1) s 1 s := by
    simpa only [same] using
      (show Exec P X Y tape (.const 42 1) s 1 (s.write (radix P n) 42 1) from .prim _)
  have tail : dropTape tape 1 = w := by
    funext i; dsimp only [dropTape,tape]; congr 1; omega
  have ex : Exec P X Y tape (clock cmd) s (1+t) z :=
    .seq init (by rw [tail]; exact run)
  obtain ⟨_,r,clocked,_,le,r42,_⟩ := exec_clock_full P X Y tape s cmd safe cap
  obtain rfl := (ex.unique clocked).2
  exact le

theorem factor_exists (D g : ℕ) :
    ∃ f : ℕ, 70 ≤ f ∧ g ≤ f ∧ Even (f+1) ∧ 100*rowFuel D < 2^(f-5) := by
  let k := g+100*rowFuel D+100
  refine ⟨k+k-1,by omega,by omega,⟨k,by omega⟩,?_⟩
  exact lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)

set_option maxHeartbeats 2300000 in
theorem writes_of_rows {cmd : Cmd} {D g e f : ℕ}
    (solver : FitsRows cmd D g e) (hf : 70 ≤ f) (hg : g ≤ f)
    (he : Even (f+1)) (hC : 100*rowFuel D < 2^(f-5)) :
    WritesModel (rowProgram cmd) finishIndex (rowFuel D) f e queryArity 893401 := by
  classical
  obtain ⟨safe,det,solve⟩ := solver
  have pos : 0 < rowFuel D := by unfold rowFuel;omega
  refine ⟨Bool.and_eq_true_iff.mpr ⟨startRows_safe,Bool.and_eq_true_iff.mpr ⟨seeds_safe,safe⟩⟩,
    pos,hf,he,hC,?_⟩
  intro P
  have fac : 70 ≤ P.factor := hf
  have gas : 100*rowFuel D < 2^(P.factor-5) := hC
  filter_upwards [solve,modelBits_eventually,eventually_ge_atTop 120000000] with n step bits hn
  refine ⟨rowsCap n D cmd,?_⟩
  intro X Y s analysis fit
  let tape : ℕ → Fin (radix P n) := fun _ => ⟨0,radix_pos P n⟩
  obtain ⟨a,init,a0,a40,a41,a42,mem,space,_,a32,a33⟩ :=
    exec_fuel_after P X Y tape s (rowFuel D) (by omega) (by omega) pos gas analysis.regs.1
  have start : StartModel P s a n (rowFuel D) :=
    ⟨mem,a0,a32.trans analysis.regs.2.1,a33.trans analysis.regs.2.2,
      a40,a41,a42,space⟩
  obtain ⟨t,ht,b,u,pre,agree,after,zero,one,spec,fuel⟩ :=
    prepare_rows hn fac (show 4 ≤ queryArity from Nat.le_add_right _ _) analysis fit start tape
  obtain ⟨base,len,scale,inst,ε,x,R,pert,_,sample,size,small,good,hm,test,ord⟩ := after
  obtain ⟨count,tag,U,V,src,hU,hV,hpos,hmono,trace⟩ := ord
  obtain ⟨B,prob,go⟩ := step P hg _ hm tag U V hU hV X Y ε pert hpos hmono
  let bad := univ.filter fun w : Words P n (t+seedTime n) => (w ∘ slot n t) ∈ B
  refine ⟨t+seedTime n,by unfold rowsCap; omega,bad,?_,?_⟩
  · exact (slots_fraction (radix_pos P n) (slot n t) (slot n t).injective B).trans_le prob
  intro w hw
  have ok : (w ∘ slot n t) ∉ B := fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨z,draw,input,copy,z42,cap,remain,le⟩ :=
    draw_rows (X:=X) (Y:=Y) hn fac hm base len scale count src agree zero one spec fuel t w
  obtain ⟨r,hr,y,run,A,B',out⟩ := go _ ok _ input tape
  have samples : Locate.Sample X Y x z (1+4*n^2) := by
    have bounds := rowroom hn
    have m := sampleLength_le (by omega : 2 ≤ n)
    intro i
    rw [copy _ (by have := i.isLt;omega),sample]
  have high : z.reg 41 ≤ rowFuel D * budget n := by
    have cl : Exec P X Y tape (clockCore startRows) a t b := pre
    exact le.trans ((core_fuel P X Y tape startRows_safe a42 space cl).trans_eq a41)
  obtain ⟨j,hj,lo,done⟩ := rows_finish safe det init pre ht draw z42 cap remain high
    size samples hr run out
  exact ⟨j,hj,lo,sampleDenom n,inst,x,A,B',rows_model small size good test bits.1 rfl trace out,done⟩



end XYSort.RAM.Endpt
end

section
open XYSort XYSort.RAM XYSort.RAM.Endpt
open Filter Finset Signed
theorem solution (impl : ∃ cmd D g e, FitsRows cmd D g e) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨cmd,D,g,e,h⟩ := impl
  obtain ⟨f,hf,hg,he,hC⟩ := factor_exists D g
  exact main_of_model ⟨_,_,_,_,_,writes_of_rows h hf hg he hC⟩
end
