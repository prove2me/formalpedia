-- Prove2me | solution 1 for Prove2MeCutFamilyBSharpThreshold.sharp_threshold
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:38:00.541488+00:00
-- url     : https://prove2.me/submissions/38c8bca2-ef01-4961-b207-3e952788cf1f

import Definitions.hex_d3.hex_d3.Def_Prove2MeCutFamilyBSharpThreshold

/-! The core of this file is adapted from the MIT-licensed Lean formalization in
https://github.com/1337isnot1337/solved-conjectures (lean/Conjectures/CutFamily*.lean). -/

-- from CutFamily.lean

/-! The all-size large-cut inequality in the Family B argument.
The identification of the explicit formula with the base game's Grundy function
is a separate published input, not assumed as a project axiom here. -/
namespace CutFamily

def xorList : List Nat → Nat
  | [] => 0
  | a::as => a ^^^ xorList as

theorem xor_le_add (a b : Nat) : a ^^^ b ≤ a+b := by
  induction a using Nat.binaryRec' generalizing b with
  | zero => simp
  | bit ab a ha ih =>
    induction b using Nat.binaryRec' with
    | zero => simp
    | bit bb b hb _ =>
      rw [Nat.xor_bit]
      have h := ih b
      cases ab <;> cases bb <;> simp [Nat.bit] at h ⊢ <;> omega

theorem xorList_le_sum (l : List Nat) : xorList l ≤ l.sum := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    have := xor_le_add a (xorList l)
    simp only [xorList, List.sum_cons]
    omega

theorem xorList_lt_pow (l : List Nat) (k : Nat) (h : ∀ a ∈ l, a < 2^k) :
    xorList l < 2^k := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    exact Nat.xor_lt_two_pow (h a (by simp)) (ih (by simpa using fun b hb => h b (by simp [hb])))

def block (x r : Nat) : Nat :=
  if r ≤ x then (r+1)%2
  else if r ≤ 2*x then 2+(r+1)%2
  else if r ≤ 3*x then if r = 2*x+1 then 1 else if r%2 = 0 then 4 else 5
  else if r ≤ 4*x then if r%2 = 0 then 2 else 3
  else if r ≤ 5*x then if r%2 = 0 then 5 else 4
  else if r%2 = 0 then 7 else 6

def value (x n : Nat) : Nat :=
  8*((n-1)/(6*x)) + block x ((n-1)%(6*x)+1)

theorem block_lt_eight (x r : Nat) : block x r < 8 := by
  unfold block
  split_ifs <;> omega

theorem block_small (x r : Nat) (h : r ≤ x) : block x r < 2 := by
  simp only [block, if_pos h]
  omega

theorem block_medium (x r : Nat) (h : r ≤ 2*x) : block x r < 4 := by
  unfold block
  split_ifs <;> omega

theorem block_third (x r : Nat) (h : r ≤ 3*x) : block x r < 6 := by
  unfold block
  split_ifs <;> omega

def excess (l : List Nat) : Nat := (l.map (fun r => r-1)).sum

theorem excess_identity (l : List Nat) (h : ∀ r ∈ l, 0 < r) :
    l.sum = l.length + excess l := by
  induction l with
  | nil => simp [excess]
  | cons r l ih =>
    have hr := h r (by simp)
    have ht : ∀ a ∈ l, 0 < a := fun a ha => h a (by simp [ha])
    simp only [List.sum_cons, List.length_cons, excess, List.map_cons] at *
    have := ih ht
    omega

theorem member_excess (r : Nat) (l : List Nat) (hr : r ∈ l) : r-1 ≤ excess l := by
  induction l with
  | nil => simp at hr
  | cons a l ih =>
    simp only [List.mem_cons] at hr
    have he : excess (a::l) = (a-1)+excess l := by simp [excess]
    rcases hr with rfl | hr
    · omega
    · have := ih hr; omega

theorem xor_blocks_small (x : Nat) (l : List Nat) (h : excess l ≤ x-2) (hx : 2 ≤ x) :
    xorList (l.map (block x)) < 2 := by
  apply xorList_lt_pow _ 1
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  have := member_excess r l hr
  exact block_small x r (by omega)

theorem xor_blocks_medium (x : Nat) (l : List Nat) (h : excess l ≤ 2*x-2) (hx : 2 ≤ x) :
    xorList (l.map (block x)) < 4 := by
  apply xorList_lt_pow _ 2
  intro b hb
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  have := member_excess r l hr
  exact block_medium x r (by omega)

/-- The last residue row: a large residue leaves only first-block residues. -/
theorem xor_blocks_third (x : Nat) (l : List Nat) (hx : 4 ≤ x)
    (h : excess l ≤ 3*x-2) : xorList (l.map (block x)) < 6 := by
  induction l with
  | nil => simp [xorList]
  | cons r l ih =>
    have he : excess (r::l) = (r-1)+excess l := by simp [excess]
    have ht : excess l ≤ 3*x-2 := by omega
    have hr : r ≤ 3*x := by omega
    simp only [List.map_cons, xorList]
    by_cases hs : r ≤ x
    · have ha := block_small x r hs
      have hb := ih ht
      generalize block x r = a at *
      generalize xorList (l.map (block x)) = b at *
      interval_cases a <;> interval_cases b <;> decide
    · by_cases hm : r ≤ 2*x
      · have ha := block_medium x r hm
        have hb := xor_blocks_medium x l (by omega) (by omega)
        have hab := Nat.xor_lt_two_pow (n := 2) ha hb
        omega
      · have ha := block_third x r hr
        have hb := xor_blocks_small x l (by omega) (by omega)
        generalize block x r = a at *
        generalize xorList (l.map (block x)) = b at *
        interval_cases a <;> interval_cases b <;> decide

theorem xorList_div_eight (l : List Nat) :
    xorList l / 8 = xorList (l.map (fun a => a/8)) := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    simpa only [xorList, List.map_cons, Nat.reducePow, ih] using
      (Nat.xor_div_two_pow (a := a) (b := xorList l) (n := 3))

theorem xorList_mod_eight (l : List Nat) :
    xorList l % 8 = xorList (l.map (fun a => a%8)) := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    simpa only [xorList, List.map_cons, Nat.reducePow, ih] using
      (Nat.xor_mod_two_pow (a := a) (b := xorList l) (n := 3))

theorem value_div_eight (x n : Nat) : value x n / 8 = (n-1)/(6*x) := by
  have := block_lt_eight x ((n-1)%(6*x)+1)
  unfold value
  omega

theorem value_mod_eight (x n : Nat) : value x n % 8 = block x ((n-1)%(6*x)+1) := by
  have := block_lt_eight x ((n-1)%(6*x)+1)
  unfold value
  omega

/-- The central all-size inequality: every split into at least 3x+2
positive piles has XOR value strictly below the unsplit pile's formula. -/
theorem large_cut_decreases (x : Nat) (hx : 4 ≤ x) (l : List Nat)
    (hlive : ∀ n ∈ l, 0 < n) (hparts : 3*x+2 ≤ l.length) :
    xorList (l.map (value x)) < value x l.sum := by
  let D := 6*x
  let qs := l.map (fun n => (n-1)/D)
  let rs := l.map (fun n => (n-1)%D+1)
  let Q := qs.sum
  let R := rs.sum
  have hD : 0 < D := by dsimp [D]; omega
  have hrs : ∀ r ∈ rs, 0 < r := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
    omega
  have hlen : rs.length = l.length := List.length_map ..
  have hex := excess_identity rs hrs
  have hR : 0 < R := by dsimp [R]; omega
  have hsum : l.sum = D*Q+R := by
    have general : ∀ (ll : List Nat), (∀ n ∈ ll, 0 < n) →
        ll.sum = D*(ll.map (fun n => (n-1)/D)).sum +
          (ll.map (fun n => (n-1)%D+1)).sum := by
      intro ll hl
      induction ll with
      | nil => simp
      | cons n ll ih =>
        have hn := hl n (by simp)
        have hi := ih (fun a ha => hl a (by simp [ha]))
        have hd := Nat.mod_add_div (n-1) D
        have hnsub : n-1+1 = n := by omega
        simp only [List.map_cons, List.sum_cons]
        nlinarith only [hi, hd, hnsub]
    exact general l hlive
  have hn : l.sum-1 = D*Q+(R-1) := by omega
  have hquot : (l.sum-1)/D = Q+(R-1)/D := by
    rw [hn, Nat.add_comm, Nat.mul_comm D Q, Nat.add_mul_div_right _ _ hD, Nat.add_comm]
  have hhigh : xorList (l.map (value x)) / 8 ≤ Q := by
    rw [xorList_div_eight, List.map_map]
    simpa only [Function.comp_def, value_div_eight] using xorList_le_sum qs
  by_cases hover : D < R
  · have hdq : 1 ≤ (R-1)/D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
    have hv := value_div_eight x l.sum
    change value x l.sum / 8 = (l.sum-1)/D at hv
    omega
  · have hRle : R ≤ D := by omega
    have hmod : (l.sum-1)%D+1 = R := by
      rw [hn, Nat.add_mod]
      simp only [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
      rw [Nat.mod_eq_of_lt (by omega : R-1 < D)]
      omega
    have hval : value x l.sum = 8*Q+block x R := by
      unfold value
      change 8*((l.sum-1)/D)+block x ((l.sum-1)%D+1) = _
      rw [hmod, hquot, Nat.div_eq_of_lt (by omega : R-1 < D)]
      omega
    have hlow : xorList (l.map (value x)) % 8 = xorList (rs.map (block x)) := by
      rw [xorList_mod_eight, List.map_map]
      simp only [rs, D, List.map_map, Function.comp_def, value_mod_eight]
    have hE : excess rs ≤ R-(3*x+2) := by dsimp [R] at *; omega
    have hrlower : 3*x+2 ≤ R := by dsimp [R] at *; omega
    have hbound : xorList (rs.map (block x)) < block x R := by
      by_cases h4 : R ≤ 4*x
      · have hb := xor_blocks_small x rs (by omega) (by omega)
        have hbr : 2 ≤ block x R := by unfold block; split_ifs <;> omega
        omega
      · by_cases h5 : R ≤ 5*x
        · have hb := xor_blocks_medium x rs (by omega) (by omega)
          have hbr : 4 ≤ block x R := by unfold block; split_ifs <;> omega
          omega
        · have hb := xor_blocks_third x rs hx (by dsimp [D] at *; omega)
          have hbr : 6 ≤ block x R := by unfold block; split_ifs <;> omega
          omega
    omega


/-- An option is a legal split from the actual rules of CUT. -/
def OptionValue (cuts : Set Nat) (f : Nat → Nat) (n g : Nat) : Prop :=
  ∃ l : List Nat, (∀ h ∈ l, 0 < h) ∧ 2 ≤ l.length ∧
    l.length-1 ∈ cuts ∧ l.sum = n ∧ xorList (l.map f) = g

def IsMex (options : Nat → Prop) (g : Nat) : Prop :=
  ¬ options g ∧ ∀ v < g, options v

def SatisfiesMex (cuts : Set Nat) (f : Nat → Nat) : Prop :=
  ∀ n, 0 < n → IsMex (OptionValue cuts f n) (f n)

theorem mex_unique {options : Nat → Prop} {a b : Nat}
    (ha : IsMex options a) (hb : IsMex options b) : a=b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (ha.1 (hb.2 a h))
  · exact h
  · exact False.elim (hb.1 (ha.2 b h))

theorem part_lt_sum (l : List Nat) (hpos : ∀ n ∈ l, 0 < n)
    (hlen : 2 ≤ l.length) (n : Nat) (hn : n ∈ l) : n < l.sum := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hn
  have ha : ∀ r ∈ a, 0 < r := fun r hr => hpos r (by simp [hr])
  have hb : ∀ r ∈ b, 0 < r := fun r hr => hpos r (by simp [hr])
  have := excess_identity a ha
  have := excess_identity b hb
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons] at *
  omega

/-- The mex equations uniquely determine all positive pile values. -/
theorem grundy_unique (cuts : Set Nat) (f g : Nat → Nat)
    (hf : SatisfiesMex cuts f) (hg : SatisfiesMex cuts g) :
    ∀ n, 0 < n → f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hop : OptionValue cuts f n = OptionValue cuts g n := by
      funext v
      apply propext
      constructor
      all_goals
        rintro ⟨l,hpos,hlen,hcut,hsum,hxor⟩
        refine ⟨l,hpos,hlen,hcut,hsum,?_⟩
      · have hmap : l.map f = l.map g := by
          apply List.map_congr_left
          intro h hh
          exact ih h (by rw [← hsum]; exact part_lt_sum l hpos hlen h hh) (hpos h hh)
        rw [← hmap]
        exact hxor
      · have hmap : l.map f = l.map g := by
          apply List.map_congr_left
          intro h hh
          exact ih h (by rw [← hsum]; exact part_lt_sum l hpos hlen h hh) (hpos h hh)
        rw [hmap]
        exact hxor
    apply mex_unique (hf n hn)
    rw [hop]
    exact hg n hn

/-- All new large cuts preserve the mex equations for the explicit formula.
Only the already-published base-game mex equations are hypotheses. -/
theorem large_cut_preserves_mex (x : Nat) (hx : 4 ≤ x)
    (base extra : Set Nat) (hbase : SatisfiesMex base (value x))
    (hextra : ∀ d ∈ extra, 3*x < d) :
    SatisfiesMex (base ∪ extra) (value x) := by
  intro n hn
  obtain ⟨habsent,hlower⟩ := hbase n hn
  constructor
  · rintro ⟨l,hpos,hlen,hcut,hsum,hxor⟩
    rcases hcut with hcut | hcut
    · exact habsent ⟨l,hpos,hlen,hcut,hsum,hxor⟩
    · have hd := hextra _ hcut
      have hlt := large_cut_decreases x hx l hpos (by omega)
      rw [hsum, hxor] at hlt
      omega
  · intro v hv
    obtain ⟨l,hpos,hlen,hcut,hsum,hxor⟩ := hlower v hv
    exact ⟨l,hpos,hlen,Or.inl hcut,hsum,hxor⟩

/-- The new game's actual mex function equals the published base formula,
conditional on the published base formula satisfying its mex equations. -/
theorem large_cut_preserves_grundy (x : Nat) (hx : 4 ≤ x)
    (base extra : Set Nat) (hbase : SatisfiesMex base (value x))
    (hextra : ∀ d ∈ extra, 3*x < d) (G : Nat → Nat)
    (hG : SatisfiesMex (base ∪ extra) G) : ∀ n, 0 < n → G n = value x n := by
  exact grundy_unique _ _ _ hG (large_cut_preserves_mex x hx base extra hbase hextra)



/-- Every feasible total is realized by a fixed number of bounded positive parts. -/
theorem bounded_composition (x d S : Nat) (hx : 1 ≤ x)
    (hlo : d ≤ S) (hhi : S ≤ d*x) :
    ∃ l : List Nat, l.length=d ∧ l.sum=S ∧ ∀ r ∈ l, 1 ≤ r ∧ r ≤ x := by
  induction d generalizing S with
  | zero =>
    have : S=0 := by omega
    subst S
    exact ⟨[],by simp,by simp,by simp⟩
  | succ d ih =>
    let a := min x (S-d)
    have ha : 1 ≤ a ∧ a ≤ x ∧ a ≤ S := by dsimp [a]; omega
    have hrlo : d ≤ S-a := by dsimp [a]; omega
    have hrhi : S-a ≤ d*x := by
      dsimp [a]
      by_cases h : x ≤ S-d
      · rw [Nat.min_eq_left h]
        have hhi2 : S ≤ d*x+x := by nlinarith only [hhi]
        omega
      · rw [Nat.min_eq_right (by omega)]
        have hdx : d ≤ d*x := by nlinarith
        omega
    obtain ⟨l,hlen,hsum,hparts⟩ := ih (S-a) hrlo hrhi
    refine ⟨a::l,by simp [hlen],by simp [hsum]; omega,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨ha.1,ha.2.1⟩
    · exact hparts r hr

theorem value_first_period (x n : Nat) (hn : 1 ≤ n) (hu : n ≤ 6*x) :
    value x n = block x n := by
  have h : n-1 < 6*x := by omega
  have he : n-1+1=n := by omega
  simp only [value, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, he, Nat.mul_zero, Nat.zero_add]

theorem small_xor_parity (x : Nat) (l : List Nat)
    (hparts : ∀ r ∈ l, 1 ≤ r ∧ r ≤ x) :
    xorList (l.map (value x)) = (l.sum+l.length)%2 := by
  induction l with
  | nil => simp [xorList]
  | cons r l ih =>
    have hr := hparts r (by simp)
    have ht : ∀ s ∈ l, 1 ≤ s ∧ s ≤ x := fun s hs => hparts s (by simp [hs])
    have hi := ih ht
    have hv : value x r = (r+1)%2 := by
      rw [value_first_period x r hr.1 (by omega)]
      simp only [block, if_pos hr.2]
    have hxor := Nat.xor_mod_two_eq (m := value x r) (n := xorList (l.map (value x)))
    have hbound : value x r ^^^ xorList (l.map (value x)) < 2 :=
      Nat.xor_lt_two_pow (n:=1) (by rw [hv]; omega) (by rw [hi]; omega)
    simp only [List.map_cons, xorList, List.sum_cons, List.length_cons]
    omega

/-- A smaller odd cut has a legal split of 4x whose base-formula XOR
is exactly the base-formula value at 4x. -/
theorem sharp_collision (x d : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hd : 5 ≤ d) (hodd : d%2=1) (hlt : d < 3*x) :
    ∃ l : List Nat, (∀ r ∈ l, 0 < r) ∧ l.length=d+1 ∧
      l.sum=4*x ∧ xorList (l.map (value x))=value x (4*x) := by
  obtain ⟨l,hlen,hsum,hparts⟩ := bounded_composition x d (3*x-1) (by omega)
    (by omega) (by
      have hmul : 3*x ≤ d*x := Nat.mul_le_mul_right x (by omega)
      omega)
  have hpar := small_xor_parity x l hparts
  have hzero : xorList (l.map (value x)) = 0 := by rw [hlen,hsum] at hpar; omega
  have hx1 : value x (x+1)=2 := by
    rw [value_first_period x (x+1) (by omega) (by omega)]
    unfold block
    split_ifs <;> omega
  have hx4 : value x (4*x)=2 := by
    rw [value_first_period x (4*x) (by omega) (by omega)]
    unfold block
    split_ifs <;> omega
  refine ⟨(x+1)::l,?_,by simp [hlen],by simp [hsum]; omega,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · exact (hparts r hr).1
  · simp [xorList,hzero,hx1,hx4]

/-- Any CUT game allowing the smaller odd cut differs from the explicit base
formula by pile size 4x. No assumption about the other cuts is required. -/
theorem small_odd_cut_forces_difference (x d : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hd : 5 ≤ d) (hodd : d%2=1) (hlt : d < 3*x)
    (cuts : Set Nat) (hcut : d ∈ cuts) (G : Nat → Nat) (hG : SatisfiesMex cuts G) :
    ∃ n, 0 < n ∧ n ≤ 4*x ∧ G n ≠ value x n := by
  classical
  by_contra hnone
  have hagree : ∀ n, 0 < n → n ≤ 4*x → G n = value x n := by
    intro n hn hle
    by_contra hne
    exact hnone ⟨n,hn,hle,hne⟩
  obtain ⟨l,hpos,hlen,hsum,hxor⟩ := sharp_collision x d hx heven hd hodd hlt
  have hmap : l.map G = l.map (value x) := by
    apply List.map_congr_left
    intro r hr
    exact hagree r (hpos r hr) (by
      have h := part_lt_sum l hpos (by omega) r hr
      rw [hsum] at h
      omega)
  have hmex := (hG (4*x) (by omega)).1
  apply hmex
  refine ⟨l,hpos,by omega,?_,hsum,?_⟩
  · simpa [hlen] using hcut
  · rw [hmap,hxor,← hagree (4*x) (by omega) (by omega)]


/-- The sharp threshold, conditional only on the explicit published base formula.
The base set can include all the additional even cuts from Family B. -/
theorem family_b_threshold_of_base_formula (x y : Nat)
    (hx : 4 ≤ x) (heven : x%2=0) (hy : 5 ≤ y) (hodd : y%2=1)
    (base extra : Set Nat) (hyextra : y ∈ extra)
    (hmin : ∀ d ∈ extra, y ≤ d)
    (hbase : SatisfiesMex base (value x)) (G : Nat → Nat)
    (hG : SatisfiesMex (base ∪ extra) G) :
    (∀ n, 0 < n → G n = value x n) ↔ 3*x < y := by
  constructor
  · intro hagree
    by_contra hle
    have hlt : y < 3*x := by omega
    obtain ⟨n,hn,_,hne⟩ := small_odd_cut_forces_difference x y hx heven hy hodd hlt
      (base ∪ extra) (Or.inr hyextra) G hG
    exact hne (hagree n hn)
  · intro hgt
    exact large_cut_preserves_grundy x hx base extra hbase
      (fun d hd => lt_of_lt_of_le hgt (hmin d hd)) G hG

end CutFamily
-- from CutFamilyBlocks.lean

/-! An elementary proof of the Family B base formula.  The parity-adjusted
block code turns exclusion for all even cuts into a finite XOR metric. -/

namespace CutFamily

def code (x r : Nat) : Nat :=
  if r ≤ x then 0
  else if r ≤ 2*x then 2
  else if r ≤ 3*x then if r = 2*x+1 then 1 else 5
  else if r ≤ 4*x then 3
  else if r ≤ 5*x then 4
  else 6

def cost (x c : Nat) : Nat :=
  match c with
  | 0 => 0
  | 1 => 2*x
  | 2 => x
  | 3 => 3*x
  | 4 => 4*x
  | 5 => 2*x+1
  | 6 => 5*x
  | _ => 3*x+1

theorem code_lt_eight (x r : Nat) : code x r < 8 := by
  unfold code
  split_ifs <;> omega

theorem cost_xor (x a b : Nat) (hx : 1 ≤ x) (ha : a < 8) (hb : b < 8) :
    cost x (a ^^^ b) ≤ cost x a + cost x b := by
  interval_cases a <;> interval_cases b <;> simp only [cost, Nat.reduceXor] <;> omega

theorem cost_xorList (x : Nat) (hx : 1 ≤ x) (l : List Nat)
    (hl : ∀ a ∈ l, a < 8) :
    cost x (xorList l) ≤ (l.map (cost x)).sum := by
  induction l with
  | nil => simp [xorList, cost]
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ b ∈ l, b < 8 := fun b hb => hl b (by simp [hb])
    have hh := cost_xor x a (xorList l) hx ha (xorList_lt_pow l 3 ht)
    have hi := ih ht
    simp only [xorList, List.map_cons, List.sum_cons]
    omega

theorem code_cost_le (x r : Nat) (hr : 0 < r) : cost x (code x r) ≤ r-1 := by
  unfold code
  split_ifs <;> simp only [cost] <;> omega

theorem code_cost_lower (x r : Nat) (hr : r ≤ 6*x) : r-x ≤ cost x (code x r) := by
  unfold code
  split_ifs <;> simp only [cost] <;> omega

theorem block_code (x r : Nat) : block x r = code x r ^^^ ((r+1)%2) := by
  have hp : (r+1)%2 < 2 := Nat.mod_lt _ (by decide)
  unfold block code
  split_ifs <;> interval_cases h : (r+1)%2 <;> norm_num at * <;> omega

theorem xor_parities (l : List Nat) :
    xorList (l.map (fun r => (r+1)%2)) = (l.sum+l.length)%2 := by
  induction l with
  | nil => simp [xorList]
  | cons r l ih =>
    have hp := Nat.xor_mod_two_eq (m := (r+1)%2) (n := (l.sum+l.length)%2)
    have hb := Nat.xor_lt_two_pow (n := 1)
      (by omega : (r+1)%2 < 2) (by omega : (l.sum+l.length)%2 < 2)
    simp only [List.map_cons, xorList, ih, List.sum_cons, List.length_cons]
    omega

theorem xorList_xor_map (l : List Nat) (f g : Nat → Nat) :
    xorList (l.map (fun r => f r ^^^ g r)) =
      xorList (l.map f) ^^^ xorList (l.map g) := by
  induction l with
  | nil => simp [xorList]
  | cons r l ih =>
    simp only [List.map_cons, xorList, ih]
    ac_rfl

theorem blocks_codes (x : Nat) (l : List Nat) :
    xorList (l.map (block x)) =
      xorList (l.map (code x)) ^^^ ((l.sum+l.length)%2) := by
  have he : l.map (block x) = l.map (fun r => code x r ^^^ ((r+1)%2)) := by
    apply List.map_congr_left
    intro r _
    exact block_code x r
  rw [he, xorList_xor_map, xor_parities]

theorem cost_codes_le_excess (x : Nat) (l : List Nat) (hpos : ∀ r ∈ l, 0 < r) :
    ((l.map (code x)).map (cost x)).sum ≤ excess l := by
  induction l with
  | nil => simp [excess]
  | cons r l ih =>
    have hr := code_cost_le x r (hpos r (by simp))
    have ht := ih (fun s hs => hpos s (by simp [hs]))
    simp only [List.map_cons, List.sum_cons, excess] at *
    omega

/-- No odd number of at least x+1 positive residues collides with its total. -/
theorem odd_blocks_ne (x : Nat) (hx : 4 ≤ x) (l : List Nat)
    (hpos : ∀ r ∈ l, 0 < r) (hlen : x+1 ≤ l.length)
    (hodd : l.length%2 = 1) (hsum : l.sum ≤ 6*x) :
    xorList (l.map (block x)) ≠ block x l.sum := by
  have he := excess_identity l hpos
  have hlo := code_cost_lower x l.sum hsum
  have hc := cost_xorList x (by omega) (l.map (code x)) (by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact code_lt_eight x r)
  have hs := cost_codes_le_excess x l hpos
  intro h
  rw [blocks_codes, block_code] at h
  have hp : (l.sum+l.length)%2 = (l.sum+1)%2 := by omega
  rw [hp] at h
  have hh : xorList (l.map (code x)) = code x l.sum := by
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
      congrArg (fun z => z ^^^ ((l.sum+1)%2)) h
  rw [hh] at hc
  omega

set_option maxHeartbeats 1500000 in
theorem binary_codes_ne (x a b : Nat) (_hx : 4 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 6*x) :
    code x a ^^^ code x b ≠ code x (a+b) ^^^ 1 := by
  unfold code
  split_ifs <;> (try simp only [Nat.reduceXor] at *) <;> omega

theorem binary_blocks_ne (x a b : Nat) (hx : 4 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 6*x) :
    block x a ^^^ block x b ≠ block x (a+b) := by
  have hp : ((a+1)%2) ^^^ ((b+1)%2) = (a+b)%2 := by
    have hh := Nat.xor_mod_two_eq (m := (a+1)%2) (n := (b+1)%2)
    have hb := Nat.xor_lt_two_pow (n := 1)
      (by omega : (a+1)%2 < 2) (by omega : (b+1)%2 < 2)
    omega
  have htoggle : ((a+b)%2) ^^^ ((a+b+1)%2) = 1 := by
    have hp : (a+b)%2 < 2 := Nat.mod_lt _ (by decide)
    have hp' : (a+b+1)%2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases h : (a+b)%2 <;> interval_cases h' : (a+b+1)%2 <;>
      norm_num at * <;> omega
  intro he
  rw [block_code, block_code, block_code] at he
  have hshuffle : (code x a ^^^ ((a+1)%2)) ^^^ (code x b ^^^ ((b+1)%2)) =
      (code x a ^^^ code x b) ^^^ (((a+1)%2) ^^^ ((b+1)%2)) := by ac_rfl
  rw [hshuffle, hp] at he
  have hc : code x a ^^^ code x b = code x (a+b) ^^^ 1 := by
    have hh := congrArg (fun z => z ^^^ ((a+b)%2)) he
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
      Nat.xor_comm ((a+b+1)%2) ((a+b)%2), htoggle] using hh
  exact binary_codes_ne x a b hx ha hb hs hc


end CutFamily
-- from CutFamilyBase.lean

namespace CutFamily

theorem sum_quotient_residue (D : Nat) (l : List Nat) (hpos : ∀ n ∈ l, 0 < n) :
    l.sum = D*(l.map (fun n => (n-1)/D)).sum +
      (l.map (fun n => (n-1)%D+1)).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have hn := hpos n (by simp)
    have ht := ih (fun a ha => hpos a (by simp [ha]))
    have hd := Nat.mod_add_div (n-1) D
    have hnsub : n-1+1=n := by omega
    simp only [List.map_cons,List.sum_cons]
    nlinarith only [ht,hd,hnsub]

/-- A collision in the full formula forces a collision in its first-period
residues; any carry in the residue total makes the quotient too large. -/
theorem value_collision_residues (x : Nat) (hx : 4 ≤ x) (l : List Nat)
    (hpos : ∀ n ∈ l, 0 < n) (hne : l ≠ [])
    (hcollision : xorList (l.map (value x)) = value x l.sum) :
    let rs := l.map (fun n => (n-1)%(6*x)+1)
    rs.sum ≤ 6*x ∧ xorList (rs.map (block x)) = block x rs.sum := by
  let D := 6*x
  let qs := l.map (fun n => (n-1)/D)
  let rs := l.map (fun n => (n-1)%D+1)
  have hD : 0 < D := by dsimp [D]; omega
  have hsum : l.sum = D*qs.sum+rs.sum := sum_quotient_residue D l hpos
  have hrspos : ∀ r ∈ rs, 0 < r := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
    omega
  have hlen : 0 < rs.length := by
    simp only [rs, List.length_map]
    exact List.length_pos_iff.mpr hne
  have hR : 0 < rs.sum := by
    have hh := excess_identity rs hrspos
    omega
  have hn : l.sum-1 = D*qs.sum+(rs.sum-1) := by omega
  have hquot : (l.sum-1)/D = qs.sum+(rs.sum-1)/D := by
    rw [hn, Nat.add_comm, Nat.mul_comm D qs.sum, Nat.add_mul_div_right _ _ hD,
      Nat.add_comm]
  have hhigh : xorList (l.map (value x)) / 8 ≤ qs.sum := by
    rw [xorList_div_eight, List.map_map]
    simpa only [Function.comp_def, value_div_eight] using xorList_le_sum qs
  have hRle : rs.sum ≤ D := by
    rw [hcollision, value_div_eight] at hhigh
    change (l.sum-1)/D ≤ qs.sum at hhigh
    rw [hquot] at hhigh
    by_contra hh
    have hdq : 1 ≤ (rs.sum-1)/D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
    omega
  have hmod : (l.sum-1)%D+1 = rs.sum := by
    rw [hn, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
      Nat.zero_add, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega : rs.sum-1 < D)]
    omega
  have hlow : xorList (l.map (value x)) % 8 = xorList (rs.map (block x)) := by
    rw [xorList_mod_eight, List.map_map]
    simp only [rs, D, List.map_map, Function.comp_def, value_mod_eight]
  constructor
  · exact hRle
  · have hh := congrArg (fun z => z%8) hcollision
    rw [hlow, value_mod_eight] at hh
    change xorList (rs.map (block x)) = block x ((l.sum-1)%D+1) at hh
    simpa only [hmod] using hh

theorem even_cut_excludes (x : Nat) (hx : 4 ≤ x) (l : List Nat)
    (hpos : ∀ n ∈ l, 0 < n) (hlen : x+1 ≤ l.length) (hodd : l.length%2=1) :
    xorList (l.map (value x)) ≠ value x l.sum := by
  intro he
  have hne : l ≠ [] := by intro hz; simp [hz] at hlen
  obtain ⟨hbound,hcollision⟩ := value_collision_residues x hx l hpos hne he
  exact odd_blocks_ne x hx _ (by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
    omega) (by simpa using hlen) (by simpa using hodd) hbound hcollision

theorem binary_cut_excludes (x : Nat) (hx : 4 ≤ x) (a b : Nat)
    (ha : 0 < a) (hb : 0 < b) :
    value x a ^^^ value x b ≠ value x (a+b) := by
  intro he
  have hcollision : xorList ([a,b].map (value x)) = value x [a,b].sum := by
    simpa [xorList] using he
  obtain ⟨hbound,hh⟩ := value_collision_residues x hx [a,b] (by simp [ha,hb])
    (by simp) hcollision
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, xorList, Nat.xor_zero] at hbound hh
  exact binary_blocks_ne x _ _ hx (by omega) (by omega) hbound hh

theorem value_period (x q r : Nat) (hx : 4 ≤ x) (hr : 0 < r) (hru : r ≤ 6*x) :
    value x (6*x*q+r) = 8*q+block x r := by
  have hD : 0 < 6*x := by omega
  have hsub : 6*x*q+r-1 = 6*x*q+(r-1) := by omega
  have hdiv : (6*x*q+r-1)/(6*x) = q := by
    rw [hsub, Nat.add_comm, Nat.mul_comm (6*x) q,
      Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (by omega : r-1 < 6*x)]
    omega
  have hmod : (6*x*q+r-1)%(6*x)+1 = r := by
    rw [hsub, Nat.add_mod]
    simp only [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod,
      Nat.zero_add, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (by omega : r-1 < 6*x)]
    omega
  simp only [value, hdiv, hmod]

theorem xor_low (q a b : Nat) (ha : a < 8) (hb : b < 8) :
    (8*q+a) ^^^ b = 8*q+(a ^^^ b) := by
  have hdiv := Nat.xor_div_two_pow (a := 8*q+a) (b := b) (n := 3)
  have hmod := Nat.xor_mod_two_pow (a := 8*q+a) (b := b) (n := 3)
  have hab := Nat.xor_lt_two_pow (n := 3) ha hb
  have hqa : (8*q+a)/8=q := by omega
  have hma : (8*q+a)%8=a := by omega
  have hqb : b/8=0 := by omega
  have hmb : b%8=b := by omega
  simp only [Nat.reducePow, hqa, hma, hqb, hmb, Nat.xor_zero] at hdiv hmod
  omega

theorem xorList_append (l m : List Nat) : xorList (l++m) = xorList l ^^^ xorList m := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih => simp only [List.cons_append, xorList, ih, Nat.xor_assoc]

theorem value_one (x : Nat) (hx : 4 ≤ x) : value x 1=0 := by
  rw [value_first_period x 1 (by omega) (by omega)]
  simp [block, show 1 ≤ x by omega]

theorem xor_replicate_ones (x k : Nat) (hx : 4 ≤ x) :
    xorList ((List.replicate k 1).map (value x))=0 := by
  induction k with
  | zero => simp [xorList]
  | succ k ih =>
    rw [List.replicate_succ,List.map_cons,xorList,value_one x hx,Nat.zero_xor]
    exact ih

def specialA (x d : Nat) : Nat :=
  match d with
  | 0 => 1
  | 1 => 2*x+1
  | 2 => x+1
  | 3 => 3*x+1
  | 4 => 4*x+1
  | 5 => 2*x+2
  | 6 => 5*x+1
  | _ => x+1

def specialB (x d : Nat) : Nat := if d=7 then 2*x+2 else 1

theorem special_spec (x d : Nat) (hx : 4 ≤ x) (hd : d < 8) :
    0 < specialA x d ∧ specialA x d ≤ 6*x ∧
    0 < specialB x d ∧ specialB x d ≤ 6*x ∧
    specialA x d + specialB x d = cost x d + 2 ∧
    code x (specialA x d) ^^^ code x (specialB x d) = d := by
  interval_cases d <;> simp (disch := omega) [specialA,specialB,cost,code]
  all_goals try split_ifs
  all_goals first | omega | (refine ⟨?_, ?_, ?_⟩ <;> first | omega | decide) | (simp only [Nat.reduceXor] at *; omega) | (norm_num at *; omega)

theorem special_xor (x d : Nat) (hx : 4 ≤ x) (hd : d < 8) :
    value x (specialA x d) ^^^ value x (specialB x d) = d ^^^ (cost x d%2) := by
  obtain ⟨ha,hau,hb,hbu,hs,hc⟩ := special_spec x d hx hd
  rw [value_first_period x _ ha hau, value_first_period x _ hb hbu]
  have hh := blocks_codes x [specialA x d, specialB x d]
  simp only [List.map_cons, List.map_nil, xorList, Nat.xor_zero, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero] at hh
  rw [hc] at hh
  have hp : (specialA x d+specialB x d+2)%2=cost x d%2 := by omega
  simpa only [hp] using hh

theorem cost_le_five (x d : Nat) (hx : 1 ≤ x) (hd : d < 8) : cost x d ≤ 5*x := by
  interval_cases d <;> simp only [cost] <;> omega

/-- An equal pair absorbs all even surplus.  Together with two special residues
and one quotient/parity pile, this realizes every value above its exact cost. -/
theorem many_pile_witness (x n q z : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hz : z < 8)
    (hsize : 6*x*q+x+1+cost x (z ^^^ ((n+1)%2)) ≤ n) :
    ∃ l : List Nat, (∀ h ∈ l, 0 < h) ∧ l.length=x+1 ∧
      l.sum=n ∧ xorList (l.map (value x))=8*q+z := by
  let d := z ^^^ ((n+1)%2)
  change 6*x*q+x+1+cost x d ≤ n at hsize
  have hd : d < 8 := Nat.xor_lt_two_pow (n := 3) hz (by omega)
  let B := 6*x*q+x+1+cost x d
  let surplus := n-B
  let e := surplus%2
  let t := surplus/2+1
  let a := specialA x d
  let b := specialB x d
  let h := 6*x*q+(1+e)
  let l := [h,a,b,t,t] ++ List.replicate (x-4) 1
  obtain ⟨ha,hau,hb,hbu,hs,hc⟩ := special_spec x d hx hd
  have he : e < 2 := by dsimp [e]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hsurplus : n=B+surplus := by dsimp [surplus,B]; omega
  have hdecomp : surplus=e+2*(t-1) := by
    have hh := Nat.mod_add_div surplus 2
    dsimp [e,t]
    omega
  have hvh : value x h = 8*q+e := by
    rw [value_period x q (1+e) hx (by omega) (by omega)]
    have hr : 1+e ≤ x := by omega
    simp only [block, if_pos hr]
    omega
  have hpair := special_xor x d hx hd
  have hpB : B%2=(1+cost x d)%2 := by
    dsimp [B]
    simp [Nat.add_mod, Nat.mul_mod, heven]
  have hp : e ^^^ (cost x d%2) = (n+1)%2 := by
    have hh := Nat.xor_mod_two_eq (m := e) (n := cost x d%2)
    have hhbound := Nat.xor_lt_two_pow (n := 1) he (by omega : cost x d%2 < 2)
    have edef : e=surplus%2 := rfl
    omega
  have hxorl : xorList (l.map (value x)) = value x h ^^^
      (value x a ^^^ value x b) := by
    simp only [l, List.map_append, xorList_append, xor_replicate_ones x _ hx,
      Nat.xor_zero, List.map_cons, List.map_nil, xorList]
    simp only [Nat.xor_zero, Nat.xor_self]
  refine ⟨l,?_,?_,?_,?_⟩
  · intro r hr
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl|rfl|rfl|rfl|rfl) | hr
    · dsimp [h]; omega
    · exact ha
    · exact hb
    · exact ht
    · exact ht
    · have hh := List.eq_of_mem_replicate hr
      omega
  · simp only [l, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  · simp only [l, List.sum_append, List.sum_cons, List.sum_nil,
      List.sum_replicate_nat, Nat.mul_one]
    dsimp [h,a,b,B] at *
    omega
  · rw [hxorl, hvh]
    change (8*q+e) ^^^ (value x (specialA x d) ^^^ value x (specialB x d)) = _
    rw [hpair, xor_low q e (d ^^^ (cost x d%2)) (by omega)
      (Nat.xor_lt_two_pow (n := 3) hd (by omega))]
    have hl : e ^^^ (d ^^^ (cost x d%2)) = z := by
      calc
        e ^^^ (d ^^^ (cost x d%2)) = d ^^^ (e ^^^ (cost x d%2)) := by ac_rfl
        _ = d ^^^ ((n+1)%2) := by rw [hp]
        _ = z := by dsimp [d]; simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hl]

end CutFamily
-- from CutFamilyCover.lean

namespace CutFamily

theorem block_first_eq (x r : Nat) (hr : r ≤ x) : block x r=(r+1)%2 := by
  simp only [block,if_pos hr]

theorem block_second_eq (x r : Nat) (hl : x < r) (hu : r ≤ 2*x) :
    block x r=2+(r+1)%2 := by
  simp only [block,if_neg (by omega : ¬ r ≤ x),if_pos hu]

theorem block_third_eq (x r : Nat) (hl : 2*x+1 < r) (hu : r ≤ 3*x) :
    block x r=if r%2=0 then 4 else 5 := by
  simp only [block,if_neg (by omega : ¬ r ≤ x),
    if_neg (by omega : ¬ r ≤ 2*x),if_pos hu,
    if_neg (by omega : r ≠ 2*x+1)]

theorem binary_residue_one (x r z : Nat) (hx : 4 ≤ x) (hr : 1 < r)
    (hv : block x (r-1)=z) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=r ∧ block x a ^^^ block x b=z := by
  refine ⟨1,r-1,by omega,by omega,by omega,?_⟩
  rw [block_first_eq x 1 (by omega),hv]
  simp

theorem binary_residue_x (x r z : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hr : x < r) (hv : 1 ^^^ block x (r-x)=z) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=r ∧ block x a ^^^ block x b=z := by
  refine ⟨x,r-x,by omega,by omega,by omega,?_⟩
  rw [block_first_eq x x le_rfl]
  have hp : (x+1)%2=1 := by omega
  simpa only [hp] using hv

theorem binary_residue_x_one (x r z : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hr : x+1 < r) (hv : 2 ^^^ block x (r-(x+1))=z) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=r ∧ block x a ^^^ block x b=z := by
  refine ⟨x+1,r-(x+1),by omega,by omega,by omega,?_⟩
  rw [block_second_eq x (x+1) (by omega) (by omega)]
  have hp : (x+1+1)%2=0 := by omega
  simpa only [hp,Nat.add_zero] using hv

set_option maxHeartbeats 1000000 in
theorem first_period_large_cover (x r z : Nat) (hx : 4 ≤ x)
    (hl : 3*x < r) (hu : r ≤ 6*x) (hz : z < block x r) :
    x+1+cost x (z ^^^ ((r+1)%2)) ≤ r := by
  have hz8 : z < 8 := lt_trans hz (block_lt_eight x r)
  have hp : (r+1)%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases z <;> interval_cases hpar : (r+1)%2
  all_goals
    unfold block at hz
    split_ifs at hz
  all_goals first | omega | (norm_num [cost] at *; omega)

/-- Every missing value in the first period has an explicit binary split, or
fits the general x+1-pile witness.  Only the three left parts 1, x, x+1 occur. -/
theorem first_period_cover (x r z : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hr : 0 < r) (hru : r ≤ 6*x) (hz : z < block x r) :
    (∃ a b : Nat, 0 < a ∧ 0 < b ∧ a+b=r ∧ block x a ^^^ block x b=z) ∨
      x+1+cost x (z ^^^ ((r+1)%2)) ≤ r := by
  by_cases h1 : r ≤ x
  · rw [block_first_eq x r h1] at hz
    have hz0 : z=0 := by omega
    have hp : r%2=0 := by omega
    subst z
    left
    apply binary_residue_one x r 0 hx (by omega)
    rw [block_first_eq x (r-1) (by omega)]
    omega
  by_cases h2 : r ≤ 2*x
  · rw [block_second_eq x r (by omega) h2] at hz
    by_cases hp0 : r%2=0
    · have hp : (r+1)%2=1 := by omega
      rw [hp] at hz
      interval_cases z
      · left
        apply binary_residue_x x r 0 hx heven (by omega)
        rw [block_first_eq x (r-x) (by omega)]
        have hh : (r-x+1)%2=1 := by omega
        rw [hh]
        decide
      · right
        norm_num [hp,cost]
        omega
      · left
        apply binary_residue_one x r 2 hx (by omega)
        rw [block_second_eq x (r-1) (by omega) (by omega)]
        omega
    · have hp : (r+1)%2=0 := by omega
      rw [hp] at hz
      interval_cases z
      · right
        norm_num [hp,cost]
        omega
      · left
        apply binary_residue_x x r 1 hx heven (by omega)
        rw [block_first_eq x (r-x) (by omega)]
        have hh : (r-x+1)%2=0 := by omega
        rw [hh]
        decide
  by_cases h3 : r ≤ 3*x
  · by_cases hspecial : r=2*x+1
    · have hb : block x r=1 := by
        unfold block
        split_ifs; omega
      rw [hb] at hz
      have hz0 : z=0 := by omega
      subst z
      right
      have hp : (r+1)%2=0 := by omega
      norm_num [hp,cost]
      omega
    rw [block_third_eq x r (by omega) h3] at hz
    by_cases hp0 : r%2=0
    · rw [if_pos hp0] at hz
      have hp : (r+1)%2=1 := by omega
      interval_cases z
      · left
        apply binary_residue_x_one x r 0 hx heven (by omega)
        rw [block_second_eq x (r-(x+1)) (by omega) (by omega)]
        have hh : (r-(x+1)+1)%2=0 := by omega
        rw [hh]
        decide
      · right
        norm_num [hp,cost]
        omega
      · left
        apply binary_residue_x x r 2 hx heven (by omega)
        rw [block_second_eq x (r-x) (by omega) (by omega)]
        have hh : (r-x+1)%2=1 := by omega
        rw [hh]
        decide
      · right
        norm_num [hp,cost]
        omega
    · rw [if_neg hp0] at hz
      have hp : (r+1)%2=0 := by omega
      interval_cases z
      · right
        norm_num [hp,cost]
        omega
      · left
        apply binary_residue_x_one x r 1 hx heven (by omega)
        rw [block_second_eq x (r-(x+1)) (by omega) (by omega)]
        have hh : (r-(x+1)+1)%2=1 := by omega
        rw [hh]
        decide
      · right
        norm_num [hp,cost]
        omega
      · left
        apply binary_residue_x x r 3 hx heven (by omega)
        rw [block_second_eq x (r-x) (by omega) (by omega)]
        have hh : (r-x+1)%2=0 := by omega
        rw [hh]
        decide
      · left
        apply binary_residue_one x r 4 hx (by omega)
        rw [block_third_eq x (r-1) (by omega) (by omega)]
        have hh : (r-1)%2=0 := by omega
        simp only [hh,ite_true]
  exact Or.inr (first_period_large_cover x r z hx (by omega) hru hz)

end CutFamily
-- from CutFamilyGame.lean

/-! The actual recursively defined CUT game, for any (possibly infinite) set of
allowed cuts.  Finite pile size gives a finite bound on option values, so its
mex exists without any assumption about the desired explicit formula. -/

namespace CutFamily

noncomputable def priorValue (n : Nat) (f : ∀ k, k < n → Nat) (k : Nat) : Nat :=
  if hk : k < n then f k hk else 0

theorem history_bounded (n : Nat) (f : ∀ k, k < n → Nat) :
    ∃ M, ∀ k, priorValue n f k ≤ M := by
  induction n with
  | zero =>
    exact ⟨0,by intro k; simp [priorValue]⟩
  | succ n ih =>
    let f' : ∀ k, k < n → Nat := fun k hk => f k (by omega)
    obtain ⟨M,hM⟩ := ih f'
    refine ⟨M+f n (by omega),?_⟩
    intro k
    by_cases hk : k < n
    · have hh := hM k
      simp only [priorValue,dif_pos hk] at hh
      have hk' : k < n+1 := by omega
      simp only [priorValue,dif_pos hk']
      dsimp [f'] at hh
      omega
    · by_cases he : k=n
      · subst k
        simp only [priorValue,dif_pos (Nat.lt_succ_self n)]
        omega
      · have hk' : ¬ k < n+1 := by omega
        simp only [priorValue,dif_neg hk']
        omega

theorem sum_values_bounded (f : Nat → Nat) (M : Nat) (hM : ∀ k, f k ≤ M)
    (l : List Nat) : (l.map f).sum ≤ l.length*M := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have hk := hM k
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

theorem exists_nonoption (cuts : Set Nat) (n : Nat) (f : ∀ k, k < n → Nat) :
    ∃ v, ¬ OptionValue cuts (priorValue n f) n v := by
  obtain ⟨M,hM⟩ := history_bounded n f
  refine ⟨n*M+1,?_⟩
  rintro ⟨l,hpos,hlen,hcut,hsum,hxor⟩
  have he := excess_identity l hpos
  have hlenle : l.length ≤ n := by omega
  have hv := xorList_le_sum (l.map (priorValue n f))
  have hs := sum_values_bounded (priorValue n f) M hM l
  have hm := Nat.mul_le_mul_right M hlenle
  omega

noncomputable def gameStep (cuts : Set Nat) (n : Nat) (f : ∀ k, k < n → Nat) : Nat := by
  classical
  exact Nat.find (exists_nonoption cuts n f)

theorem gameStep_mex (cuts : Set Nat) (n : Nat) (f : ∀ k, k < n → Nat) :
    IsMex (OptionValue cuts (priorValue n f) n) (gameStep cuts n f) := by
  classical
  constructor
  · exact Nat.find_spec (exists_nonoption cuts n f)
  · intro v hv
    by_contra hh
    exact Nat.find_min (exists_nonoption cuts n f) hv hh

noncomputable def gameValue (cuts : Set Nat) (n : Nat) : Nat :=
  Nat.strongRecOn n (gameStep cuts)

theorem gameValue_rec (cuts : Set Nat) (n : Nat) :
    gameValue cuts n = gameStep cuts n (fun k _ => gameValue cuts k) := by
  exact Nat.strongRecOn_eq (gameStep cuts) n

theorem gameValue_mex (cuts : Set Nat) : SatisfiesMex cuts (gameValue cuts) := by
  intro n _
  have hop : OptionValue cuts (priorValue n (fun k _ => gameValue cuts k)) n =
      OptionValue cuts (gameValue cuts) n := by
    funext v
    apply propext
    constructor
    all_goals
      rintro ⟨l,hpos,hlen,hcut,hsum,hxor⟩
      have hmap : l.map (priorValue n (fun k _ => gameValue cuts k)) =
          l.map (gameValue cuts) := by
        apply List.map_congr_left
        intro k hk
        have hkn : k < n := by
          rw [← hsum]
          exact part_lt_sum l hpos hlen k hk
        simp only [priorValue,dif_pos hkn]
      refine ⟨l,hpos,hlen,hcut,hsum,?_⟩
    · rw [← hmap]
      exact hxor
    · rw [hmap]
      exact hxor
  rw [gameValue_rec]
  rw [← hop]
  exact gameStep_mex cuts n _


end CutFamily
-- from CutFamilyTheorem.lean

namespace CutFamily

/-- The explicit formula satisfies the actual mex rule for any set consisting
of 1 and even cuts whose least member is x.  This includes infinite cut sets. -/
theorem even_base_mex (x : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (cuts : Set Nat) (h1 : 1 ∈ cuts) (hxcut : x ∈ cuts)
    (hcuts : ∀ d ∈ cuts, d=1 ∨ (x ≤ d ∧ d%2=0)) :
    SatisfiesMex cuts (value x) := by
  intro n hn
  constructor
  · rintro ⟨l,hpos,hlen,hcut,hsum,hxor⟩
    rcases hcuts _ hcut with hd | ⟨hd,he⟩
    · have hlen2 : l.length=2 := by omega
      obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hlen2
      have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      simp only [List.map_cons, List.map_nil, xorList, Nat.xor_zero] at hxor
      exact binary_cut_excludes x hx a b ha hb (by simpa only [hsum] using hxor)
    · have hh := even_cut_excludes x hx l hpos (by omega) (by omega)
      exact hh (by simpa only [hsum] using hxor)
  · intro v hv
    let q := (n-1)/(6*x)
    let r := (n-1)%(6*x)+1
    let j := v/8
    let z := v%8
    have hD : 0 < 6*x := by omega
    have hr : 0 < r := by dsimp [r]; omega
    have hru : r ≤ 6*x := by
      have hh := Nat.mod_lt (n-1) hD
      dsimp [r]
      omega
    have hnr : n=6*x*q+r := by
      have hh := Nat.mod_add_div (n-1) (6*x)
      dsimp [q,r]
      omega
    have hz : z < 8 := by dsimp [z]; omega
    have hvj : v=8*j+z := by
      have hh := Nat.mod_add_div v 8
      dsimp [j,z]
      omega
    have hval : value x n=8*q+block x r := by rw [hnr]; exact value_period x q r hx hr hru
    have hj : j ≤ q := by
      have hb := block_lt_eight x r
      omega
    have hpar : (n+1)%2=(r+1)%2 := by rw [hnr]; simp [Nat.add_mod,Nat.mul_mod]
    have realize : ∀ j, 6*x*j+x+1+cost x (z ^^^ ((n+1)%2)) ≤ n →
        OptionValue cuts (value x) n (8*j+z) := by
      intro j hs
      obtain ⟨l,hp,hl,hs,hv⟩ := many_pile_witness x n j z hx heven hz hs
      exact ⟨l,hp,by omega,by simpa only [hl, Nat.add_sub_cancel] using hxcut,hs,hv⟩
    by_cases hjlt : j < q
    · have hc := cost_le_five x (z ^^^ ((n+1)%2)) (by omega)
        (Nat.xor_lt_two_pow (n := 3) hz (by omega))
      have hmul : 6*x*j+6*x ≤ 6*x*q := by nlinarith
      rw [hvj]
      apply realize j
      omega
    · have hjq : j=q := by omega
      have hzb : z < block x r := by omega
      rcases first_period_cover x r z hx heven hr hru hzb with
        ⟨a,b,ha,hb,hab,habxor⟩ | hcost
      · have hau : a ≤ 6*x := by omega
        have hbu : b ≤ 6*x := by omega
        refine ⟨[6*x*q+a,b],?_,by simp,?_,?_,?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          intro t ht
          rcases ht with rfl|rfl <;> omega
        · simpa using h1
        · simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        · simp only [List.map_cons,List.map_nil,xorList,Nat.xor_zero]
          rw [value_period x q a hx ha hau, value_first_period x b hb hbu,
            xor_low q (block x a) (block x b) (block_lt_eight x a) (block_lt_eight x b),
            habxor]
          omega
      · rw [hvj,hjq]
        apply realize q
        rw [hpar]
        omega

/-- Family B, with the base formula and preservation under every additional
even cut proved internally. -/
theorem family_b_threshold (x y : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hy : 5 ≤ y) (hodd : y%2=1) (base extra : Set Nat)
    (h1 : 1 ∈ base) (hxbase : x ∈ base)
    (hbasecuts : ∀ d ∈ base, d=1 ∨ (x ≤ d ∧ d%2=0))
    (hyextra : y ∈ extra) (hmin : ∀ d ∈ extra, y ≤ d)
    (G : Nat → Nat) (hG : SatisfiesMex (base ∪ extra) G) :
    (∀ n, 0 < n → G n=value x n) ↔ 3*x < y := by
  exact family_b_threshold_of_base_formula x y hx heven hy hodd base extra
    hyextra hmin (even_base_mex x hx heven base h1 hxbase hbasecuts) G hG

/-- Comparison with the original two-cut game, stated through its actual mex
equations rather than through the displayed six-block expression. -/
theorem family_b_game_comparison (x y : Nat) (hx : 4 ≤ x) (heven : x%2=0)
    (hy : 5 ≤ y) (hodd : y%2=1) (base extra : Set Nat)
    (h1 : 1 ∈ base) (hxbase : x ∈ base)
    (hbasecuts : ∀ d ∈ base, d=1 ∨ (x ≤ d ∧ d%2=0))
    (hyextra : y ∈ extra) (hmin : ∀ d ∈ extra, y ≤ d)
    (G H : Nat → Nat) (hG : SatisfiesMex (base ∪ extra) G)
    (hH : SatisfiesMex {d | d=1 ∨ d=x} H) :
    (∀ n, 0 < n → G n=H n) ↔ 3*x < y := by
  have hformula : ∀ n, 0 < n → H n=value x n := by
    apply grundy_unique _ _ _ hH
    apply even_base_mex x hx heven _ (by simp) (by simp)
    intro d hd
    rcases hd with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨le_rfl,heven⟩
  have heq : (∀ n, 0 < n → G n=H n) ↔ (∀ n, 0 < n → G n=value x n) := by
    constructor <;> intro h n hn
    · rw [h n hn, hformula n hn]
    · rw [h n hn, hformula n hn]
  rw [heq]
  exact family_b_threshold x y hx heven hy hodd base extra h1 hxbase hbasecuts
    hyextra hmin G hG


theorem game_base_formula (x : Nat) (hx : 4 ≤ x) (heven : x%2=0) :
    ∀ n, 0 < n → gameValue ({1,x} : Set Nat) n=value x n := by
  apply grundy_unique _ _ _ (gameValue_mex _)
  apply even_base_mex x hx heven _ (by simp) (by simp)
  intro d hd
  have hh : d=1 ∨ d=x := by simpa using hd
  rcases hh with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨le_rfl,heven⟩

/-- The complete Family B theorem for the recursively defined CUT games.
The sets of even and odd cuts can both be infinite. -/
theorem family_b (X Y : Set Nat) (x y : Nat)
    (hxmem : x ∈ X) (hyMem : y ∈ Y)
    (hX : ∀ d ∈ X, 4 ≤ d ∧ d%2=0)
    (hY : ∀ d ∈ Y, 5 ≤ d ∧ d%2=1)
    (hxMin : ∀ d ∈ X, x ≤ d) (hyMin : ∀ d ∈ Y, y ≤ d) :
    (∀ n, 0 < n → gameValue ({1} ∪ X ∪ Y) n=gameValue ({1,x} : Set Nat) n) ↔
      3*x < y := by
  obtain ⟨hx,heven⟩ := hX x hxmem
  obtain ⟨hy,hodd⟩ := hY y hyMem
  have hb : ∀ d ∈ ({1} ∪ X : Set Nat), d=1 ∨ (x ≤ d ∧ d%2=0) := by
    intro d hd
    rcases hd with hd|hd
    · exact Or.inl (by simpa using hd)
    · exact Or.inr ⟨hxMin d hd,(hX d hd).2⟩
  have htwo : ({1,x} : Set Nat) = {d | d=1 ∨ d=x} := by ext d; simp
  apply family_b_game_comparison x y hx heven hy hodd ({1} ∪ X) Y
    (by simp) (Or.inr hxmem) hb hyMem hyMin _ _ (gameValue_mex _)
  rw [← htwo]
  exact gameValue_mex _

/-- The sharpness witness forces a difference no later than pile size 4x. -/
theorem family_b_difference_by_four_x (X Y : Set Nat) (x y : Nat)
    (hxmem : x ∈ X) (hyMem : y ∈ Y)
    (hX : ∀ d ∈ X, 4 ≤ d ∧ d%2=0)
    (hY : ∀ d ∈ Y, 5 ≤ d ∧ d%2=1) (hylt : y < 3*x) :
    ∃ n, 0 < n ∧ n ≤ 4*x ∧
      gameValue ({1} ∪ X ∪ Y) n ≠ gameValue ({1,x} : Set Nat) n := by
  obtain ⟨hx,heven⟩ := hX x hxmem
  obtain ⟨hy,hodd⟩ := hY y hyMem
  obtain ⟨n,hn,hnu,hne⟩ := small_odd_cut_forces_difference x y hx heven hy hodd
    hylt ({1} ∪ X ∪ Y) (Or.inr hyMem) _ (gameValue_mex _)
  refine ⟨n,hn,hnu,?_⟩
  simpa only [game_base_formula x hx heven n hn] using hne


end CutFamily

namespace CutBridge

theorem foldr_xor_eq (l : List Nat) : l.foldr Nat.xor 0 = CutFamily.xorList l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, CutFamily.xorList, ← ih]; rfl

theorem option_iff (C : Set Nat) (f : Nat → Nat) (n g : Nat) :
    Prove2MeCutFamilyBSharpThreshold.Option C f n g ↔ CutFamily.OptionValue C f n g := by
  constructor
  · rintro ⟨l, ⟨d, hd, hd0, hlen, hpos, hsum⟩, hx⟩
    refine ⟨l, hpos, by omega, by rw [hlen, Nat.add_sub_cancel]; exact hd, hsum, ?_⟩
    rw [← foldr_xor_eq]; exact hx
  · rintro ⟨l, hpos, hlen, hd, hsum, hx⟩
    refine ⟨l, ⟨l.length - 1, hd, by omega, by omega, hpos, hsum⟩, ?_⟩
    rw [foldr_xor_eq]; exact hx

theorem sg_mex (C : Set Nat) (f : Nat → Nat)
    (h : Prove2MeCutFamilyBSharpThreshold.SpragueGrundy C f) : CutFamily.SatisfiesMex C f := by
  intro n hn
  exact ⟨fun ho => (h.2 n hn).1 ((option_iff _ _ _ _).2 ho),
    fun v hv => (option_iff _ _ _ _).1 ((h.2 n hn).2 v hv)⟩

end CutBridge

theorem solution (X Y : Set ℕ) (x y : ℕ) (hx : IsLeast X x) (hy : IsLeast Y y)
    (hX : ∀ z ∈ X, 4 ≤ z ∧ Even z) (hY : ∀ z ∈ Y, 5 ≤ z ∧ Odd z)
    (f g : ℕ → ℕ) (hf : Prove2MeCutFamilyBSharpThreshold.SpragueGrundy ({1} ∪ X ∪ Y) f)
    (hg : Prove2MeCutFamilyBSharpThreshold.SpragueGrundy {1,x} g) :
    ((∀ n : ℕ, 1 ≤ n → f n=g n) ↔ 3*x < y) ∧
    (y < 3*x → ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4*x ∧ f n≠g n) := by
  obtain ⟨hxmem, hxMin⟩ := hx
  obtain ⟨hyMem, hyMin⟩ := hy
  obtain ⟨hx4, hxe⟩ := hX x hxmem
  obtain ⟨hy5, hyo⟩ := hY y hyMem
  have heven : x % 2 = 0 := Nat.even_iff.mp hxe
  have hodd : y % 2 = 1 := Nat.odd_iff.mp hyo
  have hb : ∀ d ∈ ({1} ∪ X : Set Nat), d = 1 ∨ (x ≤ d ∧ d % 2 = 0) := by
    intro d hd
    rcases hd with hd | hd
    · exact Or.inl (by simpa using hd)
    · exact Or.inr ⟨hxMin hd, Nat.even_iff.mp (hX d hd).2⟩
  have hset : ({1, x} : Set Nat) = {d | d = 1 ∨ d = x} := by ext d; simp
  have hH : CutFamily.SatisfiesMex {d | d = 1 ∨ d = x} g := by
    rw [← hset]; exact CutBridge.sg_mex _ _ hg
  have hG : CutFamily.SatisfiesMex ({1} ∪ X ∪ Y) f := CutBridge.sg_mex _ _ hf
  have hYmin : ∀ d ∈ Y, y ≤ d := fun d hd => hyMin hd
  constructor
  · have key := CutFamily.family_b_game_comparison x y hx4 heven hy5 hodd ({1} ∪ X) Y
      (by simp) (Or.inr hxmem) hb hyMem hYmin f g hG hH
    rw [← key]
    exact ⟨fun h n hn => h n hn, fun h n hn => h n hn⟩
  · intro hlt
    obtain ⟨n, hn, hnu, hne⟩ := CutFamily.small_odd_cut_forces_difference x y hx4 heven hy5 hodd
      hlt ({1} ∪ X ∪ Y) (Or.inr hyMem) f hG
    have hbase : CutFamily.SatisfiesMex {d | d = 1 ∨ d = x} (CutFamily.value x) := by
      apply CutFamily.even_base_mex x hx4 heven _ (by simp) (by simp)
      intro d hd
      rcases hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨le_rfl, heven⟩
    have hgv := CutFamily.grundy_unique _ g (CutFamily.value x) hH hbase n hn
    exact ⟨n, hn, hnu, by rw [hgv]; exact hne⟩
