-- Prove2me | solution 1 for CatalanHashing.Dynamic.backup_reservations_fit
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T16:07:30.03556+00:00
-- url     : https://prove2.me/submissions/2c3a32ab-da3f-4249-8267-9c60c13a846c

import Definitions.hex_ba.hex_e7.Def_CatalanHashing_Dynamic_LowLoadMachine
import Theorems.hex_a5.hex_82.Thm_CatalanHashing_Dynamic_lemma_6_3
namespace CatalanHashing.Dynamic.BackupFunding
open BackupLevels
open scoped BigOperators

/-- Half the number of chunks in the initial level. -/
def firstHalf (K : ℕ) (base : ℕ → ℕ) (i : ℕ) :=
  2^(K-(i+3)-depthAt K base i 0)

/-- Number of distinct copies in all preceding filled levels. -/
def preceding (K : ℕ) (base : ℕ → ℕ) (i L : ℕ) :=
  firstHalf K base i * (2^L-1)

noncomputable def virtualDensity (K : ℕ) (base : ℕ → ℕ) (i j : ℕ) : ℝ :=
  2^j/2^(depthAt K base i 0)

private theorem initial {K i : ℕ} (base : ℕ → ℕ) (size : i+3≤K) :
    2^K/(2:ℝ)^(depthAt K base i 0) = 8*2^i*(firstHalf K base i : ℝ) ∧
    2^K/(2:ℝ)^(depthAt K base i 0) ≤ 2^K/2^(base i)+8*2^i := by
  let d := depthAt K base i 0
  have dl : d ≤ K-(i+3) := by simp [d,depthAt]
  have natural : K = (i+3)+(K-(i+3)-d)+d := by omega
  have h : 2^K/(2:ℝ)^d = 8*2^i*(firstHalf K base i : ℝ) := by
    unfold firstHalf; push_cast
    conv_lhs => rw [natural,pow_add,pow_add,pow_add]
    dsimp only [d]; field_simp; ring
  refine ⟨h,?_⟩
  by_cases lt : base i ≤ K-(i+3)
  · simpa [depthAt,min_eq_left lt] using (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 8*2^i) :
        2^K/(2:ℝ)^(base i) ≤ _)
  · have equal : firstHalf K base i=1 := by simp [firstHalf,depthAt,min_eq_right (by omega : K-(i+3) ≤ base i)]
    rw [h,equal,Nat.cast_one,mul_one]; exact le_add_of_nonneg_left (by positivity)

private theorem geometric (L : ℕ) :
    (∑ j ∈ Finset.range (L+1), (2:ℝ)^j)=1+2*((2:ℝ)^L-1) := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem class_charge {K i L n : ℕ} (base : ℕ → ℕ) (size : i+3≤K)
    (hasCopies : preceding K base i L<n) :
    2^K*(∑ j ∈ Finset.range (L+1), virtualDensity K base i j) ≤
      2^K/(2:ℝ)^(base i)+24*2^i*n := by
  have hp : 1≤n := by omega
  have f := firstHalf K base i
  have paidNat : firstHalf K base i*(2^L-1) ≤ n := hasCopies.le
  have one : 1≤2^L := Nat.succ_le_of_lt (by positivity)
  have paid : (firstHalf K base i:ℝ)*((2:ℝ)^L-1) ≤ n := by exact_mod_cast paidNat
  have h := initial base size
  simp only [virtualDensity,←Finset.sum_div,geometric]
  rw [show (2:ℝ)^K * ((1+2*(2^L-1))/2^(depthAt K base i 0)) =
      2^K/2^(depthAt K base i 0) + 2*(2^K/2^(depthAt K base i 0))*(2^L-1) by ring]
  have e : 2*(2^K/(2:ℝ)^(depthAt K base i 0))*(2^L-1) ≤ 16*2^i*n := by
    rw [h.1]; nlinarith [mul_le_mul_of_nonneg_left paid (by positivity : (0:ℝ) ≤ 16*2^i)]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ 8*2^i)]

/-- Any set of completed levels, including a proposed newly opened level with
its first entry, occupies at most half the array. Initial rounding is charged to
the first copy of a class. Geometric growth is charged to the preceding copies. -/
theorem total_density (K : ℕ) (base : ℕ → ℕ)
    (reserve : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (classes : Finset ℕ) (latest count : ℕ → ℕ)
    (exist : ∀ i ∈ classes, preceding K base i (latest i) < count i)
    (mass : 64*(∑ i ∈ classes, count i * 2^i) ≤ 2^K) :
    (∑ i ∈ classes, ∑ j ∈ Finset.range (latest i+1), virtualDensity K base i j) ≤ 1/2 := by
  let G := (2:ℝ)^K
  have hG : 0<G := by dsimp [G]; positivity
  have m : 64*(∑ i ∈ classes, (count i:ℝ)*(2:ℝ)^i) ≤ G := by dsimp only [G]; exact_mod_cast mass
  have per (i : ℕ) (hi : i ∈ classes) : i+3≤K := by
    have cnt : 1≤count i := (Nat.zero_le _).trans_lt (exist i hi)
    have h := Finset.single_le_sum (f:=fun j => count j*2^j) (fun _ _ => Nat.zero_le _) hi
    have a : 2^i ≤ count i*2^i := by simpa using Nat.mul_le_mul_right (2^i) cnt
    have b : (2:ℕ)^(i+3) ≤ 2^K := by rw [pow_add]; norm_num; omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  have charges := Finset.sum_le_sum (fun i hi => class_charge base (per i hi) (exist i hi))
  change (∑ i ∈ classes,G*(∑ j ∈ Finset.range (latest i+1),virtualDensity K base i j)) ≤ _ at charges
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at charges
  have sum1 : ∑ i ∈ classes,G/2^(base i) = G*(∑ i ∈ classes,(1:ℝ)/2^(base i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have sum2 : ∑ i ∈ classes,24*(2:ℝ)^i*count i = 24*(∑ i ∈ classes,(count i:ℝ)*(2:ℝ)^i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [sum1,sum2] at charges
  have cap := mul_le_mul_of_nonneg_left (reserve classes) hG.le
  nlinarith

end CatalanHashing.Dynamic.BackupFunding


namespace CatalanHashing.Dynamic.BackupBudget
open BackupLevels BackupFunding LowLoadTrace BufferWords BufferAction
open scoped BigOperators Classical

theorem width_room {N w : ℕ} (large : 64≤N) (hw : N^64 ≤ 2^w) :
    fieldRadix N ^ 11 ≤ 2^w := by
  have two : 2≤N := by omega
  have monotone (a b : ℕ) (h : a≤b) : N^a ≤ N^b := Nat.pow_le_pow_right (by omega) h
  have q : fieldRadix N ≤ N^5 := by
    have lower := monotone 1 4 (by decide)
    simp only [pow_one] at lower
    unfold fieldRadix
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left (N^4) large]
  calc
    _ ≤ (N^5)^11 := Nat.pow_le_pow_left q 11
    _ = N^55 := by rw [←pow_mul]
    _ ≤ N^64 := monotone 55 64 (by decide)
    _ ≤ _ := hw

theorem window_trace {w : ℕ} (T : ℕ) (σ : List (Op w)) :
    ∃ hist : ℕ → List (Op w), hist 0=[] ∧
      (∀ i (hi : i<σ.length), hist (i+1) =
        if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then hist i++[σ[i]] else []) ∧
      ∀ i≤σ.length, ((hist i).map Op.rebuildWords).sum ≤ rebuildPrefix σ i % T := by
  let hist : ℕ → List (Op w) := Nat.rec [] (fun i xs => match σ[i]? with
    | none => xs | some op => if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then xs++[op] else [])
  have next (i : ℕ) (hi : i<σ.length) : hist (i+1) =
      if rebuildEpoch T σ i=rebuildEpoch T σ (i+1) then hist i++[σ[i]] else [] := by
    simp [hist,List.getElem?_eq_getElem hi]
  refine ⟨hist,rfl,next,?_⟩
  intro i le
  induction i with
  | zero => simp [hist,rebuildPrefix]
  | succ i ih =>
    have hi : i<σ.length := by omega
    rw [next i hi]; split
    next h =>
      have add : rebuildPrefix σ (i+1) = rebuildPrefix σ i+σ[i].rebuildWords := by
        simp [rebuildPrefix,Finset.sum_range_succ,List.getElem?_eq_getElem hi]
      have quo := Nat.mod_add_div (rebuildPrefix σ i) T
      have nquo := Nat.mod_add_div (rebuildPrefix σ (i+1)) T
      unfold rebuildEpoch at h
      rw [←h] at nquo
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      have prior := ih hi.le
      omega
    next => simp

theorem depth0_le (K : ℕ) (base : ℕ → ℕ) (i : ℕ) :
    depthAt K base i 0 ≤ K-(i+3) := by simp [depthAt]

theorem half_capacity {K i j : ℕ} (base : ℕ → ℕ) (size : i+3≤K) (live : j ≤ depthAt K base i 0)
    (l : Level) (hc : l.cls=i) (hd : l.depth=depthAt K base i j) :
    l.chunks K / 2 = firstHalf K base i * 2^j := by
  have le := depth0_le K base i
  have e : l.depth=depthAt K base i 0-j := by simp [hd,depthAt]
  have exp : K-l.depth-(l.cls+2)=(K-(i+3)-depthAt K base i 0+j)+1 := by omega
  rw [Level.chunks,exp,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),pow_add]
  rfl

theorem virtual_real {K i j : ℕ} (base : ℕ → ℕ) (live : j ≤ depthAt K base i 0) :
    (1/2:ℝ)^(depthAt K base i j) = virtualDensity K base i j := by
  have sum : depthAt K base i j+j = depthAt K base i 0 := by simp [depthAt] at *; omega
  unfold virtualDensity
  rw [one_div_pow,←sum,pow_add]
  field_simp

theorem eligible_level {K i j n : ℕ} (base : ℕ → ℕ) (size : i+3≤K)
    (paid : preceding K base i j<n) (small : 64*(n*2^i) ≤ 2^K) :
    j ≤ depthAt K base i 0 := by
  by_contra! tooBig
  have exp : K-(i+3)-depthAt K base i 0 + depthAt K base i 0 + (i+3)=K := by
    have := depth0_le K base i; omega
  have total : firstHalf K base i * 2^(depthAt K base i 0) * (8*2^i) = 2^K := by
    unfold firstHalf
    rw [show 8*2^i=2^(i+3) by rw [pow_add]; ring,←pow_add,←pow_add,exp]
  have p : 2^(depthAt K base i 0) ≤ 2^j-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) tooBig
    rw [pow_succ] at h
    have pos : 0<2^(depthAt K base i 0) := by positivity
    omega
  have used := Nat.mul_le_mul_left (firstHalf K base i) p
  change firstHalf K base i*(2^j-1)<n at paid
  have below := Nat.mul_lt_mul_of_pos_right (used.trans_lt paid) (show 0<8*2^i by positivity)
  rw [total] at below; nlinarith

theorem level_slots {K N w : ℕ} (fits : 2^K≤N) (width : N^64≤2^w) (large : 64≤N)
    (levels : List Level) (nodup : (levels.map (fun l => (l.cls,l.level))).Nodup)
    (bounds : ∀ l ∈ levels, l.cls≤K ∧ l.level≤K) :
    (serialize (w:=w) levels).length ≤ globalAllowance N 8 := by
  let domain := (Finset.range (K+1)) ×ˢ (Finset.range (K+1))
  have sub : (levels.map (fun l => (l.cls,l.level))).toFinset ⊆ domain := by
    intro x hx
    obtain ⟨l,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ⟨c,j⟩ := bounds l mem
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have card := Finset.card_le_card sub
  simp only [List.toFinset_card_of_nodup nodup,List.length_map,domain,Finset.card_product,Finset.card_range] at card
  have kk : K ≤ Nat.clog 2 N := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (fits.trans (Nat.le_pow_clog (by decide : 1<2) N))
  rw [serialize_length,globalAllowance,pow_two]
  have b := Nat.mul_le_mul (Nat.succ_le_succ kk) (Nat.succ_le_succ kk)
  simp only [Nat.succ_eq_add_one] at b
  omega

end CatalanHashing.Dynamic.BackupBudget

namespace CatalanHashing.Dynamic.ClassPlan
open BackupLevels BackupBudget BackupFunding
open scoped BigOperators Classical

def nextNo (ls : List Level) := (ls.head?.map (fun l => l.level+1)).getD 0

def newLevel (K : ℕ) (base : ℕ → ℕ) (c phase : ℕ) (ls : List Level) : Level :=
  ⟨c,nextNo ls,depthAt K base c (nextNo ls),phase,1⟩

def bump (l : Level) : Level := {l with used:=l.used+1}

structure Shape (K : ℕ) (base : ℕ → ℕ) (c n : ℕ) (ls : List Level) : Prop where
  indices : ls.map Level.level = (List.range ls.length).reverse
  fields : ∀ l∈ls, l.cls=c ∧ l.depth=depthAt K base c l.level ∧ l.level≤depthAt K base c 0 ∧ 1≤l.used ∧ l.used≤l.chunks K/2
  account : match ls with
    | [] => n=0
    | l::_ => n=preceding K base c l.level+l.used

theorem empty (K : ℕ) (base : ℕ→ℕ) (c : ℕ) : Shape K base c 0 [] := ⟨rfl,by simp,rfl⟩

theorem newest {K c n : ℕ} {base : ℕ → ℕ} {l : Level} {ls : List Level} (h : Shape K base c n (l::ls)) :
    l.level=ls.length := by
  have := h.indices
  simp only [List.length_cons,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.map_cons,List.cons.injEq] at this
  exact this.1

theorem next_no {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls) :
    nextNo ls=ls.length := by
  cases ls with
  | nil => rfl
  | cons l ls => simpa [nextNo] using congrArg Nat.succ (newest h)

theorem indices_nodup {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls) :
    (ls.map Level.level).Nodup := by rw [h.indices]; simpa using (List.nodup_range (n:=ls.length))

theorem bump_head {K c n : ℕ} {base : ℕ → ℕ} {l : Level} {ls : List Level} (h : Shape K base c n (l::ls))
    (space : l.used<l.chunks K/2) : Shape K base c (n+1) (bump l::ls) := by
  refine ⟨h.indices,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · have ⟨cls,dep,idx,_,_⟩ := h.fields l (by simp)
      exact ⟨cls,dep,idx,Nat.succ_pos _,space⟩
    · exact h.fields _ (List.mem_cons_of_mem _ mem)
  · have eq := h.account
    change n=preceding K base c l.level+l.used at eq
    change n+1=preceding K base c l.level+(l.used+1); omega

theorem prev_succ (K : ℕ) (base : ℕ → ℕ) (c i : ℕ) :
    preceding K base c (i+1) = preceding K base c i + firstHalf K base c*2^i := by
  unfold preceding
  rw [pow_succ,←Nat.mul_add]
  congr 1
  have pp : 0<2^i := by positivity
  omega

theorem birth_paid {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls)
    (fit : c+3≤K) (filled : ∀ l, ls.head?=some l → l.chunks K/2 ≤ l.used) :
    preceding K base c (nextNo ls)=n := by
  cases ls with
  | nil => simpa [nextNo,preceding] using h.account.symm
  | cons l ls =>
    have ⟨hc,hd,hj,_,used⟩ := h.fields l (by simp)
    have eq : n=preceding K base c l.level+l.used := h.account
    change preceding K base c (l.level+1)=n
    rw [prev_succ,←half_capacity base fit hj l hc hd,←Nat.le_antisymm used (filled l rfl),eq]

theorem birth {K c n : ℕ} {base : ℕ → ℕ} {ls : List Level} (h : Shape K base c n ls)
    (fit : c+3≤K) (filled : ∀ l, ls.head?=some l → l.chunks K/2 ≤ l.used)
    (mass : 64*((n+1)*2^c) ≤ 2^K) (phase : ℕ) :
    Shape K base c (n+1) (newLevel K base c phase ls :: ls) := by
  have paid := birth_paid h fit filled
  have live := eligible_level base fit (paid.trans_lt (Nat.lt_succ_self n)) mass
  let new := newLevel K base c phase ls
  have room := half_capacity base fit live new rfl rfl
  refine ⟨?_,?_,?_⟩
  · simp only [List.map_cons,List.length_cons,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rw [h.indices]; exact congrArg (fun j => j::_) (next_no h)
  · intro l mem
    rcases List.mem_cons.mp mem with rfl|old
    · refine ⟨rfl,rfl,live,le_rfl,?_⟩
      change 1≤new.chunks K/2
      rw [room]; apply Nat.succ_le_of_lt; unfold firstHalf; positivity
    · exact h.fields l old
  · change n+1=preceding K base c (nextNo ls)+1; rw [paid]

theorem sum_densities {K c n : ℕ} {base : ℕ→ℕ} {ls : List Level} (h : Shape K base c n ls) :
    (ls.map (fun l => (1/2:ℝ)^l.depth)).sum = ∑ j ∈ Finset.range ls.length, virtualDensity K base c j := by
  have same : ls.map (fun l => (1/2:ℝ)^l.depth) = (ls.map Level.level).map (virtualDensity K base c) := by
    rw [List.map_map]; apply List.map_congr_left; intro l hl
    obtain ⟨_,hd,active,_,_⟩ := h.fields l hl
    rw [hd]; exact virtual_real base active
  rw [same,h.indices,List.map_reverse,List.sum_reverse]
  generalize ls.length = n
  induction n with
  | zero => simp
  | succ i ih => simp [List.range_succ,Finset.sum_range_succ,ih]

end CatalanHashing.Dynamic.ClassPlan


namespace CatalanHashing.Dynamic.AllocationPlan
open BackupLevels BackupBudget BackupFunding ClassPlan
open scoped Classical BigOperators

def project (i : ℕ) (ls : List Level) := ls.filter (fun l => l.cls==i)
def classes (ls : List Level) := (ls.map Level.cls).toFinset

def mass (n : ℕ→ℕ) (ls : List Level) := ∑ i ∈ classes ls,n i*2^i

def ShapeAll (K : ℕ) (base n : ℕ→ℕ) (ls : List Level) : Prop :=
  ∀ i, Shape K base i (n i) (project i ls)

private theorem regroup {α : Type} [AddCommMonoid α] (ls : List Level) (I : Finset ℕ) (f : Level → α)
    (inc : ∀ l∈ls,l.cls∈I) : (ls.map f).sum = ∑ i ∈ I, ((project i ls).map f).sum := by
  induction ls with
  | nil => simp [project]
  | cons l ls ih =>
    have h := ih (fun z hz => inc z (by simp [hz]))
    have hc := inc l (by simp)
    have split (i : ℕ) : ((project i (l::ls)).map f).sum =
      (if i=l.cls then f l else 0) + ((project i ls).map f).sum := by
      by_cases eq : i=l.cls <;> simp [project,eq,Ne.symm]
    simp only [List.map_cons,List.sum_cons,split,Finset.sum_add_distrib,h,Finset.sum_ite_eq',hc,if_true]

theorem density {K : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I, (1:ℝ)/2^(base i) ≤ 1/8) (small : 64*mass n ls ≤ 2^K) :
    (ls.map (fun l => (1/2:ℝ)^l.depth)).sum ≤ 1/2 := by
  let I := classes ls
  let latest (c : ℕ) := (project c ls).length-1
  have nonempty (c : ℕ) (hc : c∈I) : (project c ls) ≠ [] := by
    obtain ⟨l,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    intro hz
    have inProj : l∈project c ls := List.mem_filter.mpr ⟨mem,by simp [eq]⟩
    simpa [hz] using inProj
  have pay (c : ℕ) (hc : c∈I) : preceding K base c (latest c) < n c := by
    have h := shape c
    cases eq : project c ls with
    | nil => exact (nonempty c hc eq).elim
    | cons l xs =>
      rw [eq] at h
      have k : latest c=l.level := by simp [latest,eq,newest h]
      have p : n c=preceding K base c l.level+l.used := h.account
      have u := (h.fields l (by simp)).2.2.2.1
      rw [k]; omega
  have est := total_density K base allow I latest n pay small
  rw [regroup ls I _ (fun l h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,h,rfl⟩))]
  apply le_trans _ est
  apply Finset.sum_le_sum
  intro i hi
  rw [sum_densities (shape i)]
  have len := List.length_pos_iff.mpr (nonempty i hi)
  have hlen : latest i+1=(project i ls).length := by dsimp only [latest]; omega
  rw [hlen]

theorem find_eq_head (c : ℕ) (ls : List Level) :
    ls.find? (fun l => decide (l.cls=c))=(project c ls).head? := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases eq : l.cls=c <;> simp [project,eq,ih]

def incLevels (c : ℕ) (l : Level) (ls : List Level) :=
  ls.map (fun z => if z.cls=c ∧ z.level=l.level then bump l else z)

private theorem inc_filter (c i : ℕ) (l : Level) (ls : List Level) (hl : l.cls=c) :
    project i (incLevels c l ls) =
      (project i ls).map (fun z => if z.cls=c ∧ z.level=l.level then bump l else z) := by
  unfold project incLevels
  rw [List.filter_map]
  congr 2
  funext a
  by_cases same : a.cls=c ∧ a.level=l.level
  · simp [Function.comp_def,same,bump,hl,same.1]
  · simp [Function.comp_def,same]

private theorem map_identity {α : Type} (l : List α) (f : α→α) (h : ∀ a∈l,f a=a) : l.map f=l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,h x (by simp),ih (fun a ha => h a (by simp [ha]))]

theorem inc_other {c i : ℕ} (ne : i≠c) (l : Level) (ls : List Level) (hl : l.cls=c) :
    project i (incLevels c l ls)=project i ls := by
  rw [inc_filter _ _ _ _ hl]
  apply map_identity
  intro a ha
  have cls : a.cls=i := by simpa [project] using (List.mem_filter.mp ha).2
  simp [cls,ne]

theorem inc_match {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    {l : Level} {tail : List Level} (eq : project c ls=l::tail) :
    project c (incLevels c l ls)=bump l::tail := by
  have sh := shape c
  rw [eq] at sh
  have hc := (sh.fields l (by simp)).1
  have nodup := List.nodup_cons.mp (indices_nodup sh)
  rw [inc_filter _ _ _ _ hc,eq,List.map_cons,if_pos ⟨hc,rfl⟩]
  congr 1
  apply map_identity
  intro a ha
  have ne : a.level≠l.level := fun same => nodup.1 (List.mem_map.mpr ⟨a,ha,same⟩)
  simp [ne]

def increment (n : ℕ → ℕ) (c : ℕ) : ℕ → ℕ := Function.update n c (n c+1)

theorem bump_shapes {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    {l : Level} {tail : List Level} (eq : project c ls=l::tail) (space : l.used<l.chunks K/2) :
    ShapeAll K base (increment n c) (incLevels c l ls) := by
  intro i
  have sh := shape c; rw [eq] at sh
  by_cases same : i=c
  · subst i; rw [inc_match shape eq]; simpa [increment] using bump_head sh space
  · rw [inc_other same l ls (sh.fields l (by simp)).1]
    simpa [increment,same] using shape i

theorem birth_shapes {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (shape : ShapeAll K base n ls)
    (fit : c+3≤K) (full : ∀ l, (project c ls).head?=some l → l.chunks K/2≤l.used)
    (small : 64*((n c+1)*2^c) ≤ 2^K) (phase : ℕ) :
    ShapeAll K base (increment n c) (newLevel K base c phase (project c ls)::ls) := by
  intro i
  by_cases eq : i=c
  · subst i
    have h := birth (shape c) fit full small phase
    simpa [project,newLevel,increment] using h
  · simpa [project,newLevel,increment,Ne.symm eq,eq] using shape i

end CatalanHashing.Dynamic.AllocationPlan

namespace CatalanHashing.Dynamic.VerifiedReserve
open BackupLevels BackupFunding BackupBudget AllocationPlan ClassPlan
open scoped BigOperators Classical

def block (l : Level) : Subarray := (l.depth,l.phase)

structure Tree (K : ℕ) (ls : List Level) : Prop where
  reachable : BuddyReachable K (allocator K ls)
  allocated : (allocator K ls).allocated = ls.map block
  phases : ∀ l∈ls, l.phase < l.stride

theorem tree_empty (K : ℕ) : Tree K [] := ⟨.refl,rfl,by simp⟩

theorem allocator_equal (K : ℕ) (xs ys : List Level) (eq : xs.map Level.depth=ys.map Level.depth) :
    allocator K xs=allocator K ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => simp at eq
  | cons l xs ih =>
    cases ys with
    | nil => simp at eq
    | cons m ys =>
      obtain ⟨dep,rest⟩ := List.cons.inj eq
      simp only [allocator,ih _ rest,dep]

theorem bump_geometry {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} {l : Level} {tail : List Level}
    (sh : ShapeAll K base n ls) (matchClass : project c ls=l::tail) (a : Level) (mem : a∈ls)
    (same : a.cls=c ∧ a.level=l.level) : a=l := by
  have ch := sh c; rw [matchClass] at ch
  have occurs : a∈project c ls := List.mem_filter.mpr ⟨mem,by simp [same.1]⟩
  rw [matchClass] at occurs
  rcases List.mem_cons.mp occurs with eq|later
  · exact eq
  · exact ((List.nodup_cons.mp (indices_nodup ch)).1 (List.mem_map.mpr ⟨_,later,same.2⟩)).elim

theorem after_bump {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} {l : Level} {tail : List Level}
    (sh : ShapeAll K base n ls) (heads : project c ls=l::tail) (tree : Tree K ls) : Tree K (incLevels c l ls) := by
  have keep {α : Type} (f : Level→α) (stable : f (bump l)=f l) :
      (incLevels c l ls).map f=ls.map f := by
    rw [incLevels,List.map_map]; apply List.map_congr_left
    intro a mem; by_cases same : a.cls=c ∧ a.level=l.level
    · have eq := bump_geometry sh heads a mem same
      change f (if a.cls=c ∧ a.level=l.level then bump l else a)=f a
      rw [if_pos same,eq,stable]
    · simp [Function.comp_def,same]
  have eq := allocator_equal K _ _ (keep Level.depth rfl)
  refine ⟨eq ▸ tree.reachable,?_,?_⟩
  · rw [eq,tree.allocated,keep block rfl]
  · intro a ha
    obtain ⟨z,mem,same⟩ := List.mem_map.mp ha
    by_cases changed : z.cls=c ∧ z.level=l.level
    · rw [if_pos changed] at same
      subst a
      change l.phase<l.stride
      exact tree.phases l ((bump_geometry sh heads z mem changed) ▸ mem)
    · rw [if_neg changed] at same
      subst a; exact tree.phases _ mem

inductive Kind (K c : ℕ) (base : ℕ→ℕ) (ls : List Level) : List Level → Level → Prop where
  | bump {l : Level} {tail : List Level} (head : project c ls=l::tail) (room : l.used<l.chunks K/2) :
      Kind K c base ls (incLevels c l ls) (ClassPlan.bump l)
  | birth (phase : ℕ) (pos : phase<2^(depthAt K base c (nextNo (project c ls)))) :
      Kind K c base ls (newLevel K base c phase (project c ls)::ls) (newLevel K base c phase (project c ls))

theorem allocate {K c : ℕ} {base n : ℕ→ℕ} {ls : List Level} (sh : ShapeAll K base n ls) (tree : Tree K ls)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (paid : 64*(∑ i ∈ insert c (classes ls),increment n c i*2^i) ≤ 2^K) :
    ∃ more l, reserve K base c ls = some (more,l) ∧ Tree K more ∧
       ShapeAll K base (increment n c) more ∧ Kind K c base ls more l := by
  classical
  have amount : 64*((n c+1)*2^c) ≤ 2^K := by
    have a := Finset.single_le_sum (s:=insert c (classes ls)) (f:=fun i => increment n c i*2^i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self ..)
    simp [increment] at a
    exact (Nat.mul_le_mul_left 64 a).trans paid
  have fit : c+3≤K := by
    have lower := Nat.mul_le_mul_right (2^c) (Nat.succ_pos (n c))
    simp only [Nat.succ_eq_add_one,Nat.one_mul] at lower
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]; norm_num; omega
  have create (full : ∀ l, (project c ls).head?=some l → l.chunks K/2≤l.used) :
      ∃ more l, (do
        let dep := depthAt K base c (nextNo (project c ls))
        let alloc ← pick K (allocator K ls) dep
        let (_,phase) ← alloc.allocated.head?
        let l := newLevel K base c phase (project c ls)
        pure (l::ls,l) : Option (List Level × Level)) = some (more,l) ∧ Tree K more ∧
        ShapeAll K base (increment n c) more ∧ Kind K c base ls more l := by
    let d := depthAt K base c (nextNo (project c ls))
    let test := newLevel K base c 0 (project c ls)
    have shape := birth_shapes sh fit full amount 0
    have massEq : mass (increment n c) (test::ls) =
        ∑ i ∈ insert c (classes ls),increment n c i*2^i := by simp [mass,classes,test,newLevel]
    have dense := density shape allow (massEq.symm ▸ paid)
    have same : (allocator K ls).allocatedDensity = (ls.map (fun l => (1/2:ℝ)^l.depth)).sum := by
      simp [BuddyState.allocatedDensity,tree.allocated,block,List.map_map,Function.comp_def]
    have total : (allocator K ls).allocatedDensity + (1/2:ℝ)^d ≤ 1 := by
      rw [same]; simp only [List.map_cons,List.sum_cons] at dense
      change (1/2:ℝ)^d+_ ≤ 1/2 at dense; linarith
    have le : d≤K := by dsimp [d,depthAt]; omega
    have possible := lemma_6_3 K (allocator K ls) tree.reachable d le total
    let next := possible.choose
    have step : AllocStep K (allocator K ls) d next := possible.choose_spec
    have picked : pick K (allocator K ls) d=some next := by simp [pick,possible,next]
    rcases step with ⟨dk,q,hq,_,_,a,ha,_,spec⟩
    let l := newLevel K base c a (project c ls)
    have de : l.depth=d := rfl
    have ah : next.allocated=(d,a)::(allocator K ls).allocated := by rw [spec]
    have state : allocator K (l::ls)=next := by simp [allocator,de,picked]
    refine ⟨l::ls,l,?_,⟨?_,?_,?_⟩,birth_shapes sh fit full amount a,.birth a ha⟩
    · change (pick K (allocator K ls) d).bind _=_
      simp only [picked,Option.bind_some,ah,List.head?_cons]; rfl
    · rw [state]
      exact tree.reachable.tail ⟨d,possible.choose_spec⟩
    · rw [state,ah,tree.allocated]; rfl
    · intro z hz; rcases List.mem_cons.mp hz with rfl|old
      · exact ha
      · exact tree.phases _ old
  have dir := find_eq_head c ls
  cases eq : project c ls with
  | nil =>
    specialize create (by simp [eq])
    simpa [reserve,dir,eq,nextNo,newLevel] using create
  | cons l tail =>
    have hc := sh c
    rw [eq] at hc
    by_cases room : l.used<l.chunks K/2
    · refine ⟨incLevels c l ls,ClassPlan.bump l,?_,after_bump sh eq tree,bump_shapes sh eq room,.bump eq room⟩
      simp [reserve,dir,eq,room,incLevels,ClassPlan.bump]
    · specialize create (by
        intro m h
        have eql : l=m := by simpa [eq] using h
        subst m
        exact Nat.le_of_not_gt room)
      simpa [reserve,dir,eq,room,nextNo,newLevel] using create

end CatalanHashing.Dynamic.VerifiedReserve

namespace CatalanHashing.Dynamic.ReservationTrace
open VerifiedReserve AllocationPlan BackupLevels ClassPlan
open scoped BigOperators Classical

theorem cost_by_class (rs : List ℕ) (I : Finset ℕ) :
    (∑ i ∈ I,rs.count i*2^i) ≤ (rs.map (fun i => (2:ℕ)^i)).sum := by
  induction rs with
  | nil => simp
  | cons c rs ih =>
    have term (i : ℕ) : (c::rs).count i*2^i=rs.count i*2^i+(if i=c then 2^c else 0) := by
      by_cases eq : i=c <;> simp [eq,List.count_cons,Ne.symm,Nat.add_mul]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',List.map_cons,List.sum_cons]
    split
    · simpa only [Nat.add_comm] using Nat.add_le_add_right ih (2^c)
    · simp only [Nat.add_zero]; exact ih.trans (Nat.le_add_left _ _)

theorem replay (K : ℕ) (base : ℕ→ℕ) (allow : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (rs : List ℕ) (paid : 64*(rs.map (fun i => (2:ℕ)^i)).sum ≤ 2^K) :
    ∃ ls : List Level, rs.foldlM (fun prev c => (reserve K base c prev).map Prod.fst) []=some ls ∧
      Tree K ls ∧ ShapeAll K base (fun i => rs.count i) ls := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨[],rfl,tree_empty _,fun i => ClassPlan.empty ..⟩
  | append_singleton rs c ih =>
    have smaller : 64*(rs.map (fun i => (2:ℕ)^i)).sum ≤ 2^K := by
      simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at paid
      exact (Nat.mul_le_mul_left 64 (Nat.le_add_right _ _)).trans paid
    obtain ⟨ls,ok,tree,shape⟩ := ih smaller
    have count : increment (fun i => rs.count i) c = fun i => (rs++[c]).count i := by
      funext i; by_cases e : i=c <;> simp [increment,e,Ne.symm]
    have step := allocate shape tree allow (c:=c) (by
      rw [count]; exact (Nat.mul_le_mul_left 64 (cost_by_class _ _)).trans paid)
    obtain ⟨more,l,run,good,sh,_⟩ := step
    refine ⟨more,?_,good,count ▸ sh⟩
    simp [List.foldlM_append,ok,run]

end CatalanHashing.Dynamic.ReservationTrace

open CatalanHashing.Dynamic BackupLevels VerifiedReserve AllocationPlan ClassPlan ReservationTrace
open scoped BigOperators Classical
theorem solution (K : ℕ) (base : ℕ → ℕ)
    (allow : ∀ I : Finset ℕ, ∑ i ∈ I,(1:ℝ)/2^(base i) ≤ 1/8)
    (requests : List ℕ) (paid : 64*(requests.map (fun i => (2:ℕ)^i)).sum ≤ 2^K) :
    ∃ ls : List Level,
      requests.foldlM (fun prev c => (reserve K base c prev).map Prod.fst) []=some ls ∧
      BuddyReachable K (allocator K ls) ∧ (allocator K ls).allocatedDensity ≤ 1/2 ∧
      ∀ l ∈ ls, 1≤l.used ∧ 2*l.used ≤ l.chunks K ∧ l.phase<l.stride := by
  obtain ⟨ls,ok,tree,shape⟩ := replay K base allow requests paid
  refine ⟨ls,ok,tree.reachable,?_,?_⟩
  · have amount : 64*mass (fun i => requests.count i) ls ≤ 2^K := (Nat.mul_le_mul_left 64 (cost_by_class _ _)).trans paid
    have fit := density shape allow amount
    simpa only [BuddyState.allocatedDensity,tree.allocated,List.map_map,Function.comp_def,block] using fit
  · intro l mem
    have group : l∈project l.cls ls := List.mem_filter.mpr ⟨mem,by simp⟩
    obtain ⟨_,_,_,one,half⟩ := (shape l.cls).fields _ group
    exact ⟨one,by omega,tree.phases _ mem⟩

