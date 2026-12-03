-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_child_bounds
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:57:37.686259+00:00
-- url     : https://prove2.me/submissions/c49c7051-2166-42f5-bef4-e3b319f83552

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

/- Stage.HierarchySize -/
section
namespace ExactPatternStream.ResidualProof
open ExactPatternStream

theorem trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1  ≤  y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92HierarchySize_padCount_le (c d : ℕ) : padCount c d  ≤  c + 1 := by
  unfold padCount
  have ht := Int.emod_lt_of_pos (1 - (d : ℤ)) (show (0 : ℤ) < c + 2 by omega)
  omega

private theorem lemma92HierarchySize_shift_le (c n prev : ℕ) (xs : List ℕ)
    (hs : xs.Pairwise (fun a b => a + c + 1  ≤  b))
    (hb : ∀ x ∈ xs, prev  ≤  x ∧ x + c + 1  ≤  n) : padShift c n prev xs  ≤  n - prev := by
  induction xs generalizing prev with
  | nil => simp [padShift]
  | cons x xs ih =>
    obtain ⟨hprev, hn⟩ := hb x (by simp)
    have hrec := ih (x + c + 1) (List.pairwise_cons.mp hs).2
      (fun y hy => ⟨(List.pairwise_cons.mp hs).1 y hy, (hb y (by simp [hy])).2⟩)
    simp [padShift, hn]
    have := lemma92HierarchySize_padCount_le c (x - prev)
    omega

private theorem lemma92HierarchySize_padRho_end_le {α : Type*} [DecidableEq α]
    (S : List α) (A : List Bool) (u : α) (c : ℕ) (v : α) (huv : u ≠ v) :
    padRho S A u c v S.length  ≤  2 * S.length := by
  let xs := trigOcc S A u c v
  have hinc : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hsep : xs.Pairwise (fun a b => a + c + 1  ≤  b) :=
    hinc.imp_of_mem fun h₁ h₂ hlt => trigger_separation huv h₁ h₂ hlt
  have h := lemma92HierarchySize_shift_le c S.length 0 xs hsep (by
    intro x hx
    have := (List.mem_filter.mp hx).1
    simp only [List.mem_range] at this
    omega)
  simp only [Nat.sub_zero] at h
  change S.length + padShift c S.length 0 xs  ≤  2 * S.length
  omega

private theorem lemma92HierarchySize_run_boundary (xs : List Label) (u : Label)
    (h : (xs.takeWhile (· = u)).length < xs.length) :
    xs.getD (xs.takeWhile (· = u)).length default ≠ u := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = u
    · simpa [List.takeWhile_cons, ha, List.getD] using ih (by simpa [List.takeWhile_cons, ha] using h)
    · simp [List.takeWhile_cons, ha, List.getD]

theorem trigger_parameters (ls : List Label) (h₁ : ls.length ≠ 1)
    (hstop : runLength ls (ls.getD 1 default) ≠ ls.length - 1) :
    let u := ls.getD 1 default
    let c := runLength ls u
    1  ≤  c ∧ c + 2  ≤  ls.length ∧ u ≠ ls.getD (c + 1) default := by
  cases ls with
  | nil => simp [runLength] at hstop
  | cons a xs =>
    cases xs with
    | nil => simp at h₁
    | cons u ys =>
      let c := ((u :: ys).takeWhile (· = u)).length
      have hc : c  ≤  (u :: ys).length := (List.takeWhile_sublist ..).length_le
      have hc' : c ≠ (u :: ys).length := by simpa [c, runLength, List.getD] using hstop
      have hc'' : c < (u :: ys).length := by omega
      have hu := lemma92HierarchySize_run_boundary (u :: ys) u hc''
      change 1  ≤  c ∧ c + 2  ≤  ys.length + 1 + 1 ∧ u ≠ (u :: ys).getD c default
      exact ⟨by simp [c], by simpa using Nat.add_le_add_right hc'' 1, Ne.symm hu⟩

theorem parent_length (F : GroupHash) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (S : List ParseTree) (A : List Bool) (huv : u ≠ v) :
    (c + 2) * (padGroup F i w u c v S A).2.2.2.2.1.length  ≤  2 * S.length := by
  let r := pad (labels S) A u c v (Label.marker i)
  let ρ := padRho (labels S) A u c v
  let hatS := expand S ρ (ParseTree.padding i w)
  change (c + 2) * ((List.range ((r.2.zip hatS).length / (c + 2))).map _).length  ≤  _
  rw [List.length_map, List.length_range]
  have hzip : (r.2.zip hatS).length  ≤  hatS.length := by simp
  have hlen : hatS.length = ρ S.length := by simp [hatS, expand]
  have hρ := lemma92HierarchySize_padRho_end_le (labels S) A u c v huv
  simp only [labels, List.length_map] at hρ
  calc
    _  ≤  (r.2.zip hatS).length := Nat.mul_div_le _ _
    _  ≤  hatS.length := hzip
    _ = ρ S.length := hlen
    _  ≤  2 * S.length := hρ

private theorem lemma92HierarchySize_cubic_step (g p q : ℕ) (hg : 3  ≤  g) (hgp : g  ≤  p) (hq : g * q  ≤  2 * p) :
    g * (max 1 q) ^ 3  ≤  (max 1 p) ^ 3 := by
  have hm : g * max 1 q  ≤  2 * max 1 p := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h, Nat.mul_one]; omega
    · rw [max_eq_right h]; omega
  have hc := Nat.pow_le_pow_left hm 3
  have hg₂ : 8  ≤  g ^ 2 := by nlinarith [Nat.mul_le_mul hg hg]
  apply Nat.le_of_mul_le_mul_left (c := g ^ 2) _ (by positivity)
  calc
    g ^ 2 * (g * max 1 q ^ 3) = (g * max 1 q) ^ 3 := by ring
    _  ≤  (2 * max 1 p) ^ 3 := hc
    _ = 8 * max 1 p ^ 3 := by ring
    _  ≤  g ^ 2 * max 1 p ^ 3 := Nat.mul_le_mul_right _ hg₂

private theorem lemma92HierarchySize_groupProduct_single (l : Level) : lemma92HierarchySize_groupProduct [l] = 1 := by
  simp [lemma92HierarchySize_groupProduct, topIndex]

private theorem lemma92HierarchySize_groupProduct_cons (l : Level) (B : List Level) (h : B ≠ []) :
    lemma92HierarchySize_groupProduct (l :: B) = (l.c + 2) * lemma92HierarchySize_groupProduct B := by
  cases B with
  | nil => contradiction
  | cons b bs =>
    simp only [lemma92HierarchySize_groupProduct, topIndex, List.length_cons, Nat.add_one_sub_one]
    rw [Finset.prod_range_succ']
    simp [lvl, List.getD, mul_comm]

theorem buildFrom_ne_nil (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    buildFrom F fuel i w P AP T AT RP RT sP sT ≠ [] := by
  cases fuel with
  | zero => simp [buildFrom]
  | succ fuel => simp only [buildFrom]; split_ifs <;> exact List.cons_ne_nil _ _

private theorem lemma92HierarchySize_groupProduct_bound (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree)
    (AP : List Bool) (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    lemma92HierarchySize_groupProduct (buildFrom F fuel i w P AP T AT RP RT sP sT)  ≤  (max 1 P.length) ^ 3 := by
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => simp only [buildFrom, lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
  | succ fuel ih =>
    rw [buildFrom]
    dsimp only
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₁
    split
    · rw [lemma92HierarchySize_groupProduct_single]; apply Nat.one_le_pow; omega
    rename_i h₂
    rw [lemma92HierarchySize_groupProduct_cons _ _ (by apply buildFrom_ne_nil)]
    obtain ⟨hc, hgp, huv⟩ := trigger_parameters (labels P) h₁ h₂
    simp only [labels, List.length_map] at hgp
    apply le_trans (Nat.mul_le_mul_left _ (ih ..))
    apply lemma92HierarchySize_cubic_step _ _ _ (Nat.add_le_add_right hc 2) hgp
    exact parent_length _ _ _ _ _ _ _ _ huv

theorem group_sizes_product (F : GroupHash) (P T : List ℕ) :
    let B := build F P T
    (∏ i ∈ Finset.range (topIndex B), ((lvl B i).c+2)) ≤ (P.length+1)^3 := by
  have hb := lemma92HierarchySize_groupProduct_bound F (P.length+2) 0 1
    (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  simpa [lemma92HierarchySize_groupProduct,build,Nat.max_eq_right] using hb

end ExactPatternStream.ResidualProof
end

/- Stage.WeightBudget -/
section
namespace ExactPatternStream.WeightProof
open ExactPatternStream
open ResidualProof

private theorem lemma92WeightBudget_ceil_power (g : ℕ) (hg : 2≤ g) : 2^Nat.clog 2 g ≤ g^2 := by
  have hp := Nat.clog_pos (by decide : 1<2) (show 1< g by omega)
  have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1< g by omega)
  have he : (Nat.clog 2 g).pred+1=Nat.clog 2 g := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2^(Nat.clog 2 g).pred*2 := by rw [← pow_succ,he]
    _ ≤ g*2 := Nat.mul_le_mul_right _ h.le
    _ ≤ g^2 := by nlinarith

theorem cost_bound {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    cost (seededBuild P T ω) j ≤ bigL σ P.length := by
  let F := seededF ω
  let B := seededBuild P T ω
  let g (i : ℕ) := (lvl B i).c+2
  have hg : (∏ i ∈ Finset.range (topIndex B), g i) ≤ (P.length+1)^3 := by
    simpa [g,B,seededBuild,F,rawStr] using (group_sizes_product F (rawStr P) (rawStr T))
  have hprefix : (∏ i ∈ Finset.range j, g i) ≤ ∏ i ∈ Finset.range (topIndex B), g i :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hj) (fun i _ _ => by dsimp [g]; omega)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  let q := Nat.clog 2 (P.length+σ)
  have hm2 : P.length+1≤2^q := (Nat.add_le_add_left hσ _).trans (Nat.le_pow_clog (by decide) _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc
    2 ^ cost B j = ∏ i ∈ Finset.range j, (2:ℕ)^Nat.clog 2 (g i) :=
      (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ i ∈ Finset.range j, g i ^ 2 :=
      Finset.prod_le_prod' (fun i _ => lemma92WeightBudget_ceil_power _ (by dsimp [g]; omega))
    _ = (∏ i ∈ Finset.range j, g i)^2 := Finset.prod_pow _ _ _
    _ ≤ ((P.length+1)^3)^2 := Nat.pow_le_pow_left (hprefix.trans hg) _
    _ ≤ ((2^q)^3)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hm2 _) _
    _ = 2^(q*6) := by rw [← pow_mul,← pow_mul]
    _ ≤ 2^bigL σ P.length := Nat.pow_le_pow_right (by decide) (by dsimp [q,bigL]; omega)

end ExactPatternStream.WeightProof
end

/- Stage.ResourceBounds -/
section
namespace ExactPatternStream.MainProof
open ExactPatternStream

theorem ell_pos (n : ℕ) : 1 ≤ ell n := le_max_left _ _

theorem lt_pow_ell (n : ℕ) : n < 2^ell n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  exact h.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

end ExactPatternStream.MainProof
end

/- Stage.PackedBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_widths {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) :
    1 ≤ hashB σ m ∧ levelBits σ m 0 ≤ bigL σ m ∧
      (∀ i, 0 < i → levelBits σ m i ≤ 2 * hashB σ m) := by
  let A := Nat.clog 2 (m + σ)
  let L := bigL σ m
  let q := Nat.clog 2 L
  have ha : 0 < A := Nat.clog_pos (by decide) (by omega)
  have hL : 8 ≤ L := by dsimp [L,bigL]; omega
  have hq : 0 < q := Nat.clog_pos (by decide) (by omega)
  have hp : L ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hcnt : kCnt σ m ≤ q + 2 := by
    apply Nat.clog_le_of_le_pow
    change 4*L ≤ 2^(q+2)
    rw [pow_add]; omega
  have he : expBits σ m ≤ q+1 := by
    apply Nat.clog_le_of_le_pow
    change L+1 ≤ 2^(q+1)
    rw [pow_succ]; omega
  have hzero : Nat.clog 2 (σ+2) ≤ A+1 := by
    apply Nat.clog_le_of_le_pow
    have hpowA : m+σ ≤ 2^A := Nat.le_pow_clog (by decide : 1 < 2) (m+σ)
    change σ+2 ≤ 2^(A+1)
    rw [pow_succ]; omega
  change 1 ≤ 16*q ∧ levelBits σ m 0 ≤ L ∧ _
  refine ⟨by omega,?_,?_⟩
  · simp only [levelBits,if_true]; change _ ≤ 8*A; omega
  · intro i hi
    simp only [levelBits,if_neg (by omega : i≠0),bCnt]
    change 2+16*q+(kCnt σ m+1+expBits σ m) ≤ 2*(16*q)
    omega

private theorem lemma92PackedBudget_log_level {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
  let g := (lvl B i).c+2
  let d := Nat.clog 2 g
  let b := hashB σ m
  let w := levelBits σ m i
  let L := bigL σ m
  have hg : 2 ≤ g := by dsimp [g]; omega
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hpow : g ≤ 2^d := Nat.le_pow_clog (by decide) _
  obtain ⟨hb,hw0,hwi⟩ := packed_widths hσ hm
  have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
  let z := if i=0 then L else 0
  have hw : (w:ℝ) ≤ 2*(b:ℝ)*(2:ℝ)^z := by
    by_cases hi : i=0
    · subst i
      have hL : L ≤ 2^L := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have hl : (levelBits σ m 0:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hw0.trans hL
      simpa [z,w] using hl.trans (le_mul_of_one_le_left (by positivity) (by linarith : 1≤2*(b:ℝ)))
    · simpa [w,z,hi] using (show (levelBits σ m i:ℝ)≤2*(b:ℝ) by exact_mod_cast hwi i (by omega))
  have hdiv : (g:ℝ)*w/b ≤ 2*g*(2:ℝ)^z := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)< b)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ)≤ g by positivity)]
  have hgr : (g:ℝ)≤(2:ℝ)^d := by exact_mod_cast hpow
  have hz : (1:ℝ)≤(2:ℝ)^z := one_le_pow₀ (by norm_num)
  have hgr2 : (2:ℝ)≤ g := by exact_mod_cast hg
  have harg : 2+(g:ℝ)*w/b ≤ (2:ℝ)^(2+d+z) := by
    rw [pow_add,pow_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hgr (by positivity : (0:ℝ)≤(2:ℝ)^z),
      le_mul_of_one_le_right (show 0≤(g:ℝ) by positivity) hz]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : 0<2+(g:ℝ)*w/b) harg
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  change Real.logb 2 (2 + ((g*w:ℕ):ℝ)/b) ≤ 3*(d:ℝ)+_
  rw [Nat.cast_mul]
  have hz' : (z:ℝ) = if i=0 then (bigL σ m:ℝ) else 0 := by split_ifs with h <;> simp [z,L,h]
  rw [← hz']
  push_cast at hlog
  have : (1:ℝ)≤ d := by exact_mod_cast hd
  linarith

theorem packed_level_log {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m) (B : List Level) (i : ℕ) :
    Real.logb 2 (2 + (hashInputWidth σ m B i : ℝ) / hashB σ m) ≤
      3*(Nat.clog 2 ((lvl B i).c+2) : ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) :=
  lemma92PackedBudget_log_level hσ hm B i

end ExactPatternStream.ImplementationProof
end

/- Stage.PrimeChoice -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream MainProof

theorem residualPrime_bounds (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    2^(4*bigL σ m) < (residualPrime n m σ : ℕ) ∧
      Real.logb 2 (residualPrime n m σ : ℕ) ≤ ((64*(k+1)+33 : ℕ):ℝ)*Real.logb 2 n := by
  have h2 : (1:ℝ)<2 := by norm_num
  have hn2 : (2:ℝ)≤ n := by exact_mod_cast (show 2≤ n by omega)
  have hr := firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)
  refine ⟨hr.2.1,?_⟩
  have hnpos : 1≤ n := by omega
  have hdom : n≤ n^(k+1) := Nat.le_self_pow (by omega) n
  have hdom' : n^k≤ n^(k+1) := Nat.pow_le_pow_right hnpos (by omega)
  let elln := Nat.log 2 n + 1
  have hnExp : n≤2^elln := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hlog : Nat.clog 2 (m+σ) ≤ 1+elln*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^elln)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnExp _)
      _ = 2^(1+elln*(k+1)) := by rw [pow_add 2 1 (elln*(k+1)),pow_one,pow_mul]
  have he : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ,Nat.mul_comm] using hr.2.2
  have hp : (0:ℝ)<(residualPrime n m σ:ℕ) := by exact_mod_cast (residualPrime n m σ).property.pos
  have hlogp := Real.logb_le_logb_of_le h2 hp (show ((residualPrime n m σ:ℕ):ℝ)≤(2:ℝ)^(4*bigL σ m+1) by exact_mod_cast he)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogp
  have h1 : 1≤ Real.logb 2 n := by
    simpa [Real.logb_self_eq_one h2] using (Real.logb_le_logb_of_le h2 (by norm_num : (0:ℝ)<2) hn2)
  have hE : (elln:ℝ) ≤ 2*Real.logb 2 n := by
    dsimp [elln]
    push_cast
    have hl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
    linarith
  have ht : (Nat.clog 2 (m+σ):ℝ) ≤ 1+(elln:ℝ)*((k:ℝ)+1) := by exact_mod_cast hlog
  dsimp [bigL] at hlogp
  push_cast at hlogp ⊢
  nlinarith [mul_le_mul_of_nonneg_right hE (show 0≤(k:ℝ)+1 by positivity)]

end ExactPatternStream.ImplementationProof
end

/- Stage.StreamingTrigger -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem trigger_state_count (c : ℕ) : Fintype.card (TriggerState c)=2*(c+2) := by
  simp [TriggerState,Nat.mul_comm]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetRate -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem packed_parameter_bounds (k : ℕ) :
    ∃ C : ℕ, ∀ n m σ : ℕ, 3≤ n → 1 ≤ m → m≤ n → 1≤ σ → σ≤ n^k →
      (bigL σ m:ℝ) ≤ C*Real.logb 2 n ∧
      (hashB σ m:ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) ∧
      (CounterProof.slotBits (kCnt σ m) n : ℝ) ≤ C*Real.logb 2 (Real.logb 2 n) := by
  let A : ℕ := 64*(k+1)+33
  let r : ℝ := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge ((16*Real.logb 2 A+20)/r)
  let C := A+D+17
  refine ⟨C,?_⟩
  intro n m σ hn hm hmn hσ hσn
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  let L := bigL σ m
  have hlarge : Real.logb 2 3 ≤ x :=
    Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hlarge
  have hx : 0< x := by linarith
  have hy0 : 0< y := by linarith
  have hA : 0<(A:ℝ) := by dsimp [A]; positivity
  have hLpos : 0< L := by
    have : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    dsimp [L,bigL]; omega
  have hLr : (0:ℝ)< L := by exact_mod_cast hLpos
  obtain ⟨hprime,hlog⟩ := residualPrime_bounds k n m σ hmn hn hσn
  have hl : Real.logb 2 ((2:ℝ)^(4*L)) ≤ Real.logb 2 (residualPrime n m σ:ℕ) :=
    Real.logb_le_logb_of_le h2 (by positivity) (by exact_mod_cast hprime.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hl
  change _ ≤ (A:ℝ)*x at hlog
  push_cast at hl
  have hLB : (L:ℝ)≤(A:ℝ)*x := by linarith
  have hcl : Nat.clog 2 L ≤ Nat.log 2 L+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) L).le
  have hcl' : (Nat.clog 2 L:ℝ)≤(Nat.log 2 L:ℝ)+1 := by exact_mod_cast hcl
  have hlogL : (Nat.log 2 L:ℝ)≤ Real.logb 2 L := by simpa using Real.natLog_le_logb L 2
  have hlogL' := Real.logb_le_logb_of_le h2 hLr hLB
  rw [Real.logb_mul hA.ne' hx.ne'] at hlogL'
  change _ ≤ Real.logb 2 A+y at hlogL'
  have hconst : 16*Real.logb 2 A+20 ≤ (D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hb : (hashB σ m:ℝ) ≤ ((D:ℝ)+16)*y-4 := by
    change ((16*Nat.clog 2 L:ℕ):ℝ) ≤ _
    push_cast; nlinarith
  have hwidth := (packed_widths hσ hm).2.2 1 (by decide)
  have hkc : kCnt σ m ≤ hashB σ m := by
    simp only [levelBits,if_neg (by decide : (1:ℕ)≠0),bCnt] at hwidth
    omega
  have hkc' : (kCnt σ m:ℝ)≤ hashB σ m := by exact_mod_cast hkc
  have hnlog : 1≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using (show 2≤ n by omega))
  have hs : Nat.clog 2 (Nat.log 2 n+1)≤ Nat.log 2 (Nat.log 2 n)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 n))
  have hsc : (Nat.clog 2 (Nat.log 2 n+1):ℝ)≤(Nat.log 2 (Nat.log 2 n):ℝ)+1 := by exact_mod_cast hs
  have hinner : (Nat.log 2 n:ℝ)≤ x := by simpa [x] using Real.natLog_le_logb n 2
  have houter : (Nat.log 2 (Nat.log 2 n):ℝ)≤ y :=
    (show _≤ Real.logb 2 (Nat.log 2 n:ℝ) by simpa using Real.natLog_le_logb (Nat.log 2 n) 2).trans
      (Real.logb_le_logb_of_le h2 (by exact_mod_cast (show 0 < Nat.log 2 n by omega)) hinner)
  have hC1 : (A:ℝ)≤ C := by dsimp [C]; push_cast; linarith [show 0≤(D:ℝ) by positivity]
  have hC2 : (D:ℝ)+17 ≤ C := by dsimp [C]; push_cast; linarith
  refine ⟨hLB.trans (mul_le_mul_of_nonneg_right hC1 hx.le),?_,?_⟩
  · change _ ≤ (C:ℝ)*y
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]
  · change ((kCnt σ m+2+Nat.clog 2 (Nat.log 2 n+1):ℕ):ℝ) ≤ (C:ℝ)*y
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC2 hy0.le]

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedBudgetState -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

theorem aux_budget_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (n : ℕ) (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j, levelAuxBits σ P.length n (seededBuild P T ω) i) ≤
      (4*hashB σ P.length + 8 + 2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let b := hashB σ P.length
  let S := CounterProof.slotBits (kCnt σ P.length) n
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨_,hz,hp⟩ := packed_widths hσ hm
  have hlocal (i : ℕ) : levelAuxBits σ P.length n B i ≤
      (4*b+6+2*S)*d i+(if i=0 then 2*L else 0) := by
    let c := (lvl B i).c
    have hd : 1≤ d i := Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
    have htr : Nat.clog 2 (Fintype.card (TriggerState c)) ≤ d i+1 := by
      rw [trigger_state_count]
      apply Nat.clog_le_of_le_pow
      have h : c+2 ≤ 2^d i := Nat.le_pow_clog (by decide) _
      rw [pow_succ]; omega
    have hw : levelBits σ P.length i ≤ 2*b*d i + (if i=0 then L else 0) := by
      by_cases hi : i=0
      · subst i; simpa using hz.trans (Nat.le_add_left L (2*b*d 0))
      · simp only [if_neg hi,add_zero]
        exact (hp i (by omega)).trans (Nat.le_mul_of_pos_right _ hd)
    change 2*levelBits σ P.length i + Nat.clog 2 (Fintype.card (TriggerState c)) + d i +
      3 + (d i+1)*S ≤ _
    split_ifs at * <;> nlinarith [Nat.le_mul_of_pos_left S hd]
  have hcost : (∑ i ∈ Finset.range j, d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have hone : (∑ i ∈ Finset.range j, if i=0 then 2*L else 0) ≤ 2*L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  calc
    _ ≤ ∑ i ∈ Finset.range j, ((4*b+6+2*S)*d i+(if i=0 then 2*L else 0)) :=
      Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      change _ ≤ (4*b+8+2*S)*L
      nlinarith [Nat.mul_le_mul_left (4*b+6+2*S) hcost]

end ExactPatternStream.ImplementationProof
end

/- Stage.CountHeader -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream

theorem countHeader_len (c : ℕ) : (countHeader c).length=2*Nat.clog 2 (c+2)+1 := by
  simp [countHeader,natBits]; omega

end ExactPatternStream.ImplementationProof
end

/- Stage.CountRecordBudget -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream ResidualProof

private theorem lemma92CountRecordBudget_count_hash_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,countHashBits σ P.length i (lvl (seededBuild P T ω) i).c) ≤
      680*hashB σ P.length*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have head : (∑ i ∈ Finset.range j, if i=0 then L else 0) ≤ L := by
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega
  change (∑ i ∈ Finset.range j,(170*hashB σ P.length*(3*d i+(if i=0 then L else 0)))) ≤ _
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  change _ ≤ 680*hashB σ P.length*L
  nlinarith [Nat.mul_le_mul_left (170*hashB σ P.length) (show 3*(∑ i ∈ Finset.range j,d i)+
    (∑ i ∈ Finset.range j,if i=0 then L else 0)≤4*L by omega)]

theorem count_records_sum {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (n : ℕ)
    (hm : 1≤ P.length) {j : ℕ} (hj : j≤ topIndex (seededBuild P T ω)) :
    (∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) ≤
      (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*bigL σ P.length := by
  let B := seededBuild P T ω
  let L := bigL σ P.length
  let d := fun i => Nat.clog 2 ((lvl B i).c+2)
  let q := fun i => countHashBits σ P.length i (lvl B i).c
  let aux := levelAuxBits σ P.length n B
  have cost : (∑ i ∈ Finset.range j,d i) ≤ L := WeightProof.cost_bound P T ω hm hj
  have depth : j≤ L := by
    calc
      j = ∑ _i ∈ Finset.range j,1 := by simp
      _ ≤ ∑ i ∈ Finset.range j,d i := Finset.sum_le_sum fun i _ =>
        Nat.clog_pos (by decide) (by omega : 1<(lvl B i).c+2)
      _ ≤ L := cost
  have hs := lemma92CountRecordBudget_count_hash_sum P T ω hm hj
  change (∑ i ∈ Finset.range j,q i) ≤ 680*hashB σ P.length*L at hs
  have ha := aux_budget_sum P T ω n hm hj
  change (∑ i ∈ Finset.range j,aux i) ≤ (4*hashB σ P.length+8+2*CounterProof.slotBits (kCnt σ P.length) n)*L at ha
  have per (i:ℕ) (_ : i∈Finset.range j) :
      (countHeader (lvl B i).c).length + countPayloadBits σ P.length n i (lvl B i).c =
        2*q i+aux i+3*d i+3 := by
    simp [countHeader_len,countPayloadBits,aux,levelAuxBits,trigger_state_count,d,q,Nat.mul_comm]
    <;> omega
  rw [Finset.sum_congr rfl per]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_range,smul_eq_mul]
  change _ ≤ (1364*hashB σ P.length+14+2*CounterProof.slotBits (kCnt σ P.length) n)*L
  nlinarith

theorem count_records_rate (k : ℕ) : ∃ E : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ))
    (ω : Seeds σ P.length), 3≤ n → 1≤ P.length → P.length≤ n → σ≤ n^k →
    ∀ j ≤ topIndex (seededBuild P T ω),
      ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
        countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
        E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n) := by
  obtain ⟨C,hC⟩ := packed_parameter_bounds k
  let r := Real.logb 2 (Real.logb 2 3)
  have h2 : (1:ℝ)<2 := by norm_num
  have h3 : (1:ℝ)< Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one h2]; apply Real.logb_lt_logb h2 <;> norm_num
  have hr : 0< r := Real.logb_pos h2 h3
  obtain ⟨D,hD⟩ := exists_nat_ge (14/r)
  refine ⟨(1366*C+D)*C,?_⟩
  intro σ n P T ω hn hm hmn hσn j hj
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have hx3 : Real.logb 2 3 ≤ x := Real.logb_le_logb_of_le h2 (by norm_num) (by exact_mod_cast hn)
  have hy : r ≤ y := Real.logb_le_logb_of_le h2 (by linarith) hx3
  have h0 : 0≤ y := by linarith
  have hconst : 14≤(D:ℝ)*y :=
    ((div_le_iff₀ hr).mp hD).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hσ : 1≤ σ := lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  obtain ⟨hL,hb,hS⟩ := hC n P.length σ hn hm hmn hσ hσn
  change _ ≤ (C:ℝ)*x at hL
  change _ ≤ (C:ℝ)*y at hb hS
  have hs := count_records_sum P T ω n hm hj
  have hcast : ((∑ i ∈ Finset.range j,((countHeader (lvl (seededBuild P T ω) i).c).length+
      countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c) : ℕ):ℝ) ≤
      (1364*(hashB σ P.length:ℝ)+14+2*(CounterProof.slotBits (kCnt σ P.length) n:ℝ))*(bigL σ P.length:ℝ) := by exact_mod_cast hs
  apply hcast.trans
  calc
    _ ≤ (((1366:ℝ)*C+D)*y)*(C*x) := mul_le_mul (by nlinarith) hL (by positivity) (by positivity)
    _ = _ := by change _ = (((1366*C+D)*C:ℕ):ℝ)*x*y; push_cast; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.CountPayloadRAM -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem packed_rate_word_fit (n bits E : ℕ) (hn : 3 ≤ n)
    (rate : (bits:ℝ) ≤ E*Real.logb 2 n*Real.logb 2 (Real.logb 2 n)) :
    bits < 2^((ell E+2)*ell n) := by
  let L := ell n
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have two : (1:ℝ) < 2 := by norm_num
  have large : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have nx : 0 < x := Real.logb_pos two large
  have powLog : Real.logb 2 ((2:ℝ)^L) = (L:ℝ) := by
    rw [Real.logb_pow,Real.logb_self_eq_one two,mul_one]
  have nPow : (n:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (MainProof.lt_pow_ell n).le
  have lPow : (L:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have hx : x ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two (lt_trans (by norm_num) large) nPow).trans_eq powLog
  have hy : y ≤ (L:ℝ) :=
    (Real.logb_le_logb_of_le two nx (hx.trans lPow)).trans_eq powLog
  have size : bits ≤ E*(L*L) := by
    have hp : x*y ≤ (L:ℝ)*L := (mul_le_mul_of_nonneg_left hy nx.le).trans
      (mul_le_mul_of_nonneg_right hx (by positivity))
    have bound : (bits:ℝ) ≤ (E:ℝ)*((L:ℝ)*L) :=
      rate.trans ((mul_assoc (E:ℝ) x y).le.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    exact_mod_cast bound
  have exp : ell E+L+L ≤ (ell E+2)*L := by
    have h := Nat.mul_le_mul_left (ell E) (MainProof.ell_pos n)
    change ell E*1 ≤ ell E*L at h
    rw [mul_one] at h
    rw [Nat.add_mul,two_mul]
    omega
  calc
    bits ≤ E*(L*L) := size
    _ ≤ E*(2^L*2^L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
    _ < 2^(ell E)*(2^L*2^L) := Nat.mul_lt_mul_of_pos_right (MainProof.lt_pow_ell E) (by positivity)
    _ = 2^(ell E+L+L) := by rw [pow_add,pow_add,mul_assoc]
    _ ≤ 2^((ell E+2)*L) := Nat.pow_le_pow_right (by decide) exp

theorem count_records_offsets_fit (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ n : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length),
      3 ≤ n → 1 ≤ P.length → P.length ≤ n → σ ≤ n^k →
      ∀ j ≤ topIndex (seededBuild P T ω),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T ω) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T ω) i).c)) <
          2^(cw*ell n) := by
  obtain ⟨E,rate⟩ := count_records_rate k
  refine ⟨ell E+2,?_⟩
  intro σ n P T ω hn hm hmn alphabet j hj
  exact packed_rate_word_fit n _ E hn (rate P T ω hn hm hmn alphabet j hj)

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLayout -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks MachineProof

theorem startBit_succ (width : ℕ → ℕ) (i : ℕ) :
    startBit width (i+1)=startBit width i+width i := Finset.sum_range_succ ..

theorem startBit_mono (width : ℕ → ℕ) : Monotone (startBit width) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [startBit_succ]; omega

end ExactPatternStream.PackedRAM
end

/- Stage.FieldArithmetic -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof

theorem residual_square_fits (k n m σ : ℕ) (hmn : m≤ n) (hn : 3≤ n) (hσ : σ≤ n^k) :
    let p : ℕ := residualPrime n m σ
    p*p ≤ 2^((2*(64*(k+1)+33))*ell n) := by
  let C := 64*(k+1)+33
  let p : ℕ := residualPrime n m σ
  have h2 : (1:ℝ)<2 := by norm_num
  have hp : (0:ℝ)< p := by exact_mod_cast (residualPrime n m σ).property.pos
  have hnpos : (0:ℝ)< n := by exact_mod_cast (by omega : 0< n)
  have hlog := (residualPrime_bounds k n m σ hmn hn hσ).2
  have hell := MainProof.lt_pow_ell n
  have hlogn := Real.logb_le_logb_of_le h2 hnpos
    (show (n:ℝ)≤(2:ℝ)^(ell n) by exact_mod_cast hell.le)
  rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one] at hlogn
  have hcap : p≤2^(C*ell n) := by
    have hh : Real.logb 2 p ≤ Real.logb 2 ((2:ℝ)^(C*ell n)) := by
      rw [Real.logb_pow,Real.logb_self_eq_one h2,mul_one,Nat.cast_mul]
      exact hlog.trans (mul_le_mul_of_nonneg_left hlogn (by positivity))
    exact_mod_cast (Real.logb_le_logb h2 hp (by positivity)).mp hh
  calc
    p*p ≤ 2^(C*ell n)*2^(C*ell n) := Nat.mul_le_mul hcap hcap
    _ = _ := by rw [←pow_add]; congr 1; dsimp [C]; ring

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedLabelRAM -/
section
namespace ExactPatternStream.MachineProof
open SoundProof ImplementationProof

theorem seeded_label_word_fits (k n m σ i : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n)
    (small : n ≤ 2*m) (nonempty : 1 ≤ σ) (alphabet : σ ≤ n^k) :
    levelBits σ m i ≤ (2*(64*(k+1)+33))*ell n := by
  let A := Nat.clog 2 (m+σ)
  let L := bigL σ m
  let w := (2*(64*(k+1)+33))*ell n
  let p : ℕ := residualPrime n m σ
  have A2 : 2 ≤ A := by
    by_contra! insufficient
    have b : m+σ ≤ 2^A := Nat.le_pow_clog (by decide) _
    have h : 2^A ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qBound : Nat.clog 2 L ≤ 2*A := by
    apply Nat.clog_le_of_le_pow
    change 8*A ≤ 2^(2*A)
    rcases Nat.eq_or_lt_of_le A2 with h | h
    · rw [← h]
      decide
    · calc
        8*A ≤ 8*2^A := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
        _ = 2^(3+A) := by rw [pow_add]; rfl
        _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) (by omega)
  have pAbove : 2^(4*L) < p := (residualPrime_bounds k n m σ hmn hn alphabet).1
  have pSquare : p*p ≤ 2^w := residual_square_fits k n m σ hmn hn alphabet
  have squareBelow : 2^(8*L) < p*p := by
    rw [show 8*L=4*L+4*L by omega,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt pAbove pAbove
  have wLarge : 8*L < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (squareBelow.trans_le pSquare)
  have LA : L=8*A := rfl
  obtain ⟨_,root,rest⟩ := packed_widths nonempty (by omega : 1 ≤ m)
  cases i with
  | zero =>
    apply root.trans
    change L ≤ w
    omega
  | succ j =>
    apply (rest (j+1) (by omega)).trans
    change 2*(16*Nat.clog 2 L) ≤ w
    omega

end ExactPatternStream.MachineProof
end

/- Stage.SeedVector -/
section
namespace ExactPatternStream.ImplementationProof
open MainProof

theorem seed_moduli_fit (k n m σ : ℕ) (hmn : m ≤ n) (hn : 3 ≤ n) (hσ : σ ≤ n^k) :
    let w := (64*(k+2)+2)*ell n
    hashPrime (hashB σ m) < 2^w ∧ (residualPrime n m σ : ℕ) < 2^w := by
  dsimp only
  let e := ell n
  have ep : 1≤ e := ell_pos n
  have nle : n≤2^e := (lt_pow_ell n).le
  have pos : 1≤ n := by omega
  have mle : m≤ n^(k+1) := hmn.trans (Nat.le_self_pow (by omega) n)
  have sle : σ≤ n^(k+1) := hσ.trans (Nat.pow_le_pow_right pos (by omega))
  have clog : Nat.clog 2 (m+σ) ≤ 1+e*(k+1) := by
    apply Nat.clog_le_of_le_pow
    calc
      m+σ ≤ 2*n^(k+1) := by omega
      _ ≤ 2*(2^e)^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nle _)
      _ = _ := by rw [pow_add 2 1 (e*(k+1)),pow_one,pow_mul]
  have large : bigL σ m ≤ 8*(1+e*(k+1)) := Nat.mul_le_mul_left _ clog
  have logSelf : Nat.clog 2 (bigL σ m) ≤ bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have qle : hashQ (hashB σ m) ≤ 8*bigL σ m := by unfold hashQ hashB; omega
  let X := 2^(hashQ (hashB σ m)-1)
  obtain ⟨r,hr,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul X (by dsimp [X]; positivity)
  have hash : hashPrime (hashB σ m) ≤ 2^(hashQ (hashB σ m)+1) := calc
    _ ≤ r := Nat.find_min' _ ⟨hlo.le,hr⟩
    _ ≤ 2*X := hhi
    _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have res : (residualPrime n m σ : ℕ) ≤ 2^(4*bigL σ m+1) := by
    simpa [residualPrime,pow_succ'] using (firstPrimeAbove_spec (x:=2^(4*bigL σ m)) (by positivity)).2.2
  have cap : 8*bigL σ m+1 < (64*(k+2)+2)*e := by nlinarith
  dsimp [e] at cap
  exact ⟨hash.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    res.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.PackedArena -/
section
namespace ExactPatternStream.PackedRAM
open DynBrooks

theorem packed_area_interval {base bits w a : ℕ} :
    a∈packedArea base bits w ↔ base≤ a ∧ a< base+(bits+w-1)/w := by
  constructor
  · intro mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have pos := Finset.mem_range.mp hj
    omega
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨a-base,Finset.mem_range.mpr (by omega),?_⟩
    omega

theorem record_guard_write {base bits w offset : ℕ} (pos : 0< w) (within : offset≤ bits) :
    base+offset/w ∈ guardedRecordArea base bits w ∧
    base+offset/w+1 ∈ guardedRecordArea base bits w := by
  have cmp : offset/w ≤ (bits+w-1)/w := Nat.div_le_div_right (by omega)
  have words : (bits+2*w+w-1)/w = (bits+w-1)/w+2 := by
    rw [show bits+2*w+w-1=(bits+w-1)+2*w by omega,Nat.add_mul_div_right _ _ pos]
  have first : base ≤ base+offset/w := Nat.le_add_right _ _
  constructor
  · exact packed_area_interval.mpr ⟨first,by rw [words]; omega⟩
  · exact packed_area_interval.mpr ⟨first.trans (Nat.le_succ _),by rw [words]; omega⟩

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionJobBankEncoding -/
section
namespace ExactPatternStream.HashProof

theorem projection_bank_budget (b q d : Nat) (hb : 4≤ b) (hq : 2*q≤ b) :
    d*(4*q+2)+4*q+(d+1)*(4*q+2)≤10*b*(d+1) := by
  have frame : 4*q+2≤3*b := by omega
  have pad : 4*q≤2*b := by omega
  calc
    _ ≤ d*(3*b)+2*b+(d+1)*(3*b) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left d frame) pad)
        (Nat.mul_le_mul_left (d+1) frame)
    _ ≤ _ := by
      rw [Nat.succ_mul d (3*b),Nat.mul_left_comm d 3 b,Nat.mul_add  (10*b) d 1,
        Nat.mul_one,Nat.mul_assoc 10 b d,Nat.mul_comm d b]
      omega

end ExactPatternStream.HashProof
end

/- Stage.ExpansionAlign -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem shift_mono (c p : ℕ) (zs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    padShift c i p zs  ≤  padShift c j p zs := by
  induction zs generalizing p with
  | nil => rfl
  | cons a zs ih =>
    simp only [padShift]
    split_ifs <;> first | omega | exact Nat.add_le_add_left (ih _) _

theorem rho_strict {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u : α) (c : ℕ) (v : α) : StrictMono (padRho S A u c v) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (shift_mono c 0 _ hij.le)

end ExactPatternStream.CompletenessProof
end

/- Stage.LeafPrefix -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem leaves_append (P T : List ParseTree) : leavesOf (P++T)=leavesOf P ++ leavesOf T := by
  simp [leavesOf]

theorem prefix_split {A : Type*} (s : List A) (i j : ℕ) (h : i ≤ j) :
    s.take j=s.take i++slice s i j := by
  unfold slice
  rw [← List.take_add, Nat.add_sub_of_le h]

end ExactPatternStream.CompletenessProof
end

/- Stage.ForestGroups -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem chunk_cover {A : Type*} (S : List A) (g : ℕ) :
    (chunks id S g).flatten ++ slice S ((S.length/g)*g) S.length = S := by
  have aux (q : ℕ) : ((List.range q).map (fun j => slice S (j*g) ((j+1)*g))).flatten=S.take (q*g) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact (prefix_split S _ _ (Nat.mul_le_mul_right _ (by omega))).symm
  change ((List.range _).map _).flatten ++ _=_
  simp only [id_eq]
  rw [aux]
  have tail : slice S ((S.length/g)*g) S.length=S.drop ((S.length/g)*g) := List.take_of_length_le (by simp)
  rw [tail,List.take_append_drop]

theorem parent_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (zs : List (Bool×ParseTree)) :
    (parentNode F i u v c zs).leaves=leavesOf (zs.map Prod.snd) := by
  change ParseTree.leavesChildren zs=_
  induction zs with
  | nil => rfl
  | cons p zs ih => cases p; simp [ParseTree.leavesChildren,leavesOf] at *; exact ih

theorem covered_leaves (F : GroupHash) (i : ℕ) (u v : Label) (c : ℕ) (Z : List (Bool×ParseTree)) :
    let g:=c+2
    leavesOf (chunks (parentNode F i u v c) Z g) ++ leavesOf ((slice Z ((Z.length/g)*g) Z.length).map Prod.snd) =
      leavesOf (Z.map Prod.snd) := by
  let g:=c+2
  let C:=chunks id Z g
  let R:=slice Z ((Z.length/g)*g) Z.length
  have cover : C.flatten++R=Z := chunk_cover Z g
  have he (cs : List (List (Bool×ParseTree))) :
      leavesOf (cs.map (parentNode F i u v c))=leavesOf (cs.flatten.map Prod.snd) := by
    induction cs with
    | nil => rfl
    | cons x xs ih =>
      change (parentNode F i u v c x).leaves ++ leavesOf (xs.map (parentNode F i u v c))=_
      rw [parent_leaves,ih,List.flatten_cons,List.map_append,leaves_append]
  have hmap : chunks (parentNode F i u v c) Z g=C.map (parentNode F i u v c) := by simp [C,chunks,List.map_map]
  change leavesOf (chunks _ Z g) ++ leavesOf (R.map Prod.snd)=_
  rw [hmap,he,← leaves_append,← List.map_append,cover]

end ExactPatternStream.CompletenessProof
end

/- Stage.PadGeometry -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92PadGeometry_trigger_separation {α : Type*} [DecidableEq α]
    {S : List α} {A : List Bool} {u v : α} {c x y : ℕ} (huv : u ≠ v)
    (hx : x ∈ trigOcc S A u c v) (hy : y ∈ trigOcc S A u c v) (hxy : x < y) :
    x + c + 1 ≤ y := by
  simp [trigOcc] at hx hy
  by_contra! h
  obtain ⟨hxl, hxw, _⟩ := hx
  obtain ⟨hyl, hyw, _⟩ := hy
  have h₁ : c < (slice S x (x + c + 1)).length := by simp [slice]; omega
  have he₁ := List.getElem_of_eq hxw h₁
  have hj : x + c - y < c := by omega
  have h₂ : x + c - y < (slice S y (y + c + 1)).length := by simp [slice]; omega
  have he₂ := List.getElem_of_eq hyw h₂
  have hv : S[x + c] = v := by simpa [slice, List.getElem_append] using he₁
  have hu : S[y + (x + c - y)] = u := by simpa [slice, List.getElem_append, hj] using he₂
  have hind : y + (x + c - y) = x + c := by omega
  exact huv (by simpa [hind, hv] using hu.symm)

private theorem lemma92PadGeometry_slice_len {α : Type*} (S : List α) {p y : ℕ} (hy : y ≤ S.length) :
    (slice S p y).length = y-p := by simp [slice]; omega

private theorem lemma92PadGeometry_valid_tail {α : Type*} {S : List α} {u v : α} {c p a : ℕ} {xs : List ℕ}
    (h : lemma92PadGeometry_Valid S u v c p (a::xs)) : lemma92PadGeometry_Valid S u v c (a+c+1) xs :=
  ⟨(List.pairwise_cons.mp h.sep).2, fun z hz =>
    ⟨(List.pairwise_cons.mp h.sep).1 z hz, (h.at_pos z (by simp [hz])).2⟩⟩

private theorem lemma92PadGeometry_valid_triggers {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v : α) (c : ℕ) (hne : u ≠ v) : lemma92PadGeometry_Valid S u v c 0 (trigOcc S A u c v) := by
  have h : (trigOcc S A u c v).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨h.imp_of_mem (fun hx hy hxy => lemma92PadGeometry_trigger_separation hne hx hy hxy), ?_⟩
  intro a ha
  simp [trigOcc] at ha
  exact ⟨by omega, by omega, ha.2.1⟩

private theorem lemma92PadGeometry_piece_len {α : Type*} (S : List α) (u v hash : α) (c p a : ℕ) (ha : a ≤ S.length) :
    (lemma92PadGeometry_piece S u v hash c p a).length = (a-p) + c + 1 + padCount c (a-p) := by
  simp [lemma92PadGeometry_piece, lemma92PadGeometry_slice_len S ha]; omega

private theorem lemma92PadGeometry_marks_len {n : ℕ} (hn : 0 < n) : (lemma92PadGeometry_marks n).length = n := by simp [lemma92PadGeometry_marks]; omega

private theorem lemma92PadGeometry_loop_lengths {α : Type*} (S : List α) (u v z : α) (c p : ℕ) (xs : List ℕ)
    (hv : lemma92PadGeometry_Valid S u v c p xs) (hp : p ≤ S.length) :
    let R:=padLoop S u c v z p xs
    R.1.length=S.length-p+padShift c S.length p xs ∧ R.2.length=R.1.length := by
  induction xs generalizing p with
  | nil => simp [padLoop,padShift,lemma92PadGeometry_slice_len]
  | cons a xs ih =>
    obtain ⟨hpa,he,_⟩ := hv.at_pos a (.head _)
    have hh := ih (a+c+1) (lemma92PadGeometry_valid_tail hv) he
    let Y:=lemma92PadGeometry_piece S u v z c p a
    let R:=padLoop S u c v z (a+c+1) xs
    have hy : Y.length=a-p+c+1+padCount c (a-p) := lemma92PadGeometry_piece_len S u v z c p a (by omega)
    change (Y++R.1).length=_ ∧ (lemma92PadGeometry_marks Y.length++R.2).length=(Y++R.1).length
    simp only [List.length_append,lemma92PadGeometry_marks_len (show 0< Y.length by omega),padShift,if_pos he]
    change R.1.length=_ ∧ R.2.length=R.1.length at hh
    omega

theorem pad_sizes {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c : ℕ) (hne : u≠v) :
    let R:=pad S A u c v z
    R.1.length=padRho S A u c v S.length ∧ R.2.length=R.1.length+1 := by
  have hh := lemma92PadGeometry_loop_lengths S u v z c 0 _ (lemma92PadGeometry_valid_triggers S A u v c hne) (Nat.zero_le _)
  simpa [pad,padRho] using And.intro hh.1 hh.2

private theorem lemma92PadGeometry_shift_at_start (c x : ℕ) (xs : List ℕ) (hx : ∀ z ∈ xs, x ≤ z) :
    padShift c x x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons z zs =>
    have := hx z (by simp)
    simp only [padShift, if_neg (show ¬ z+c+1 ≤ x by omega)]

private theorem lemma92PadGeometry_split_at_trigger {α : Type*} (S : List α) (u v hash : α) (c a p y : ℕ)
    (xs : List ℕ) (h : lemma92PadGeometry_Valid S u v c p xs) (ha : a ∈ xs) (hy : a+c+1 ≤ y) :
    let x := a+c+1
    ∃ (tail : List ℕ) (U : List α) (J : List Bool),
      (∀ z, z ∈ tail ↔ z ∈ xs ∧ x ≤ z) ∧ lemma92PadGeometry_Valid S u v c x tail ∧
      (padLoop S u c v hash p xs).1 = U ++ (padLoop S u c v hash x tail).1 ∧
      (padLoop S u c v hash p xs).2 = J ++ true :: (padLoop S u c v hash x tail).2 ∧
      U.length = x-p+padShift c x p xs ∧ J.length+1 = U.length ∧
      padShift c y p xs = padShift c x p xs + padShift c y x tail := by
  dsimp only
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz, hend, _⟩ := h.at_pos z (by simp)
    let Y := lemma92PadGeometry_piece S u v hash c p z
    have hlen : Y.length = (z-p)+c+1+padCount c (z-p) := lemma92PadGeometry_piece_len S u v hash c p z (by omega)
    have hvalid := lemma92PadGeometry_valid_tail h
    rcases List.mem_cons.mp ha with heq|ha'
    · subst a
      have hzero := lemma92PadGeometry_shift_at_start c (z+c+1) zs (fun k hk => (hvalid.at_pos k hk).1)
      refine ⟨zs, Y, List.replicate (Y.length-1) false, ?_, hvalid, rfl, ?_, ?_, ?_, ?_⟩
      · intro k
        constructor
        · intro hk
          exact ⟨List.mem_cons_of_mem _ hk, (hvalid.at_pos k hk).1⟩
        · rintro ⟨hk, hle⟩
          rcases List.mem_cons.mp hk with rfl|hk
          · omega
          · exact hk
      · change ((List.replicate (Y.length-1) false ++ [true]) ++ _) = _
        simp [List.append_assoc]
      · simp only [padShift, le_refl, if_true, hzero, Nat.add_zero]; omega
      · simp; omega
      · simp only [padShift, if_pos hy, le_refl, if_true, hzero, Nat.add_zero]
    · have hza : z+c+1 ≤ a := (hvalid.at_pos a ha').1
      obtain ⟨tail,U,J,hm,hv,hu,hj,hlU,hlJ,hshift⟩ := ih (z+c+1) hvalid ha'
      refine ⟨tail, Y++U, lemma92PadGeometry_marks Y.length ++ J, ?_, hv, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [hm, List.mem_cons]
        constructor
        · rintro ⟨hk,hle⟩
          exact ⟨Or.inr hk, hle⟩
        · rintro ⟨(rfl|hk),hle⟩
          · omega
          · exact ⟨hk,hle⟩
      · change Y ++ (padLoop S u c v hash (z+c+1) zs).1 = _
        simp only [hu, List.append_assoc]
      · change lemma92PadGeometry_marks Y.length ++ (padLoop S u c v hash (z+c+1) zs).2 = _
        simp only [hj, List.append_assoc]
      · simp only [List.length_append, padShift, if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega
      · rw [List.length_append, lemma92PadGeometry_marks_len (by omega), List.length_append]; omega
      · simp only [padShift, if_pos (show z+c+1 ≤ y by omega), if_pos (show z+c+1 ≤ a+c+1 by omega)]
        omega

private theorem lemma92PadGeometry_piece_dvd (c x : ℕ) : c+2 ∣ x+c+1+padCount c x := by
  have h := Int.dvd_emod_sub_self (x:=1-(x:ℤ)) (m:=(c:ℤ)+2)
  have hnon := Int.emod_nonneg (1-(x:ℤ)) (show (c:ℤ)+2≠0 by omega)
  have he : (padCount c x:ℤ)= (1-(x:ℤ))%((c:ℤ)+2) := Int.toNat_of_nonneg hnon
  have h' := dvd_add (dvd_refl ((c:ℤ)+2)) h
  have hh : (c:ℤ)+2 ∣ (x:ℤ)+c+1+(padCount c x:ℤ)  := by
    rw [he,show (x:ℤ)+c+1+((1-(x:ℤ))%((c:ℤ)+2)) =
      ((c:ℤ)+2)+(((1-(x:ℤ))%((c:ℤ)+2))-(1-(x:ℤ))) by ring]
    exact h'
  exact_mod_cast hh

private theorem lemma92PadGeometry_trigger_dvd_aux {α : Type*} (S : List α) (u v : α) (c p a : ℕ)
    (xs : List ℕ) (hv : lemma92PadGeometry_Valid S u v c p xs) (ha : a∈xs) :
    c+2 ∣ a+c+1-p+padShift c (a+c+1) p xs := by
  induction xs generalizing p with
  | nil => simp at ha
  | cons z zs ih =>
    obtain ⟨hpz,_,_⟩ := hv.at_pos z (.head _)
    have hval := lemma92PadGeometry_valid_tail hv
    rcases List.mem_cons.mp ha with rfl|hz
    · rw [padShift,if_pos le_rfl,lemma92PadGeometry_shift_at_start _ _ _ (fun k hk => (hval.at_pos k hk).1)]
      convert lemma92PadGeometry_piece_dvd c (a-p) using 1 <;> omega
    · have hza := (hval.at_pos a hz).1
      have hi := ih _ hval hz
      rw [padShift,if_pos (by omega)]
      have eqn : a+c+1-p+(padCount c (z-p)+padShift c (a+c+1) (z+c+1) zs) =
          (z-p+c+1+padCount c (z-p)) + (a+c+1-(z+c+1)+padShift c (a+c+1) (z+c+1) zs) := by omega
      rw [eqn]; exact dvd_add (lemma92PadGeometry_piece_dvd c (z-p)) hi

theorem trigger_boundary {α : Type*} [DecidableEq α] (S : List α) (A : List Bool)
    (u v z : α) (c a : ℕ) (hne : u≠v) (ha : a∈trigOcc S A u c v) :
    let e := padRho S A u c v (a+c+1)
    c+2 ∣ e ∧ (pad S A u c v z).2.getD e false=true := by
  have hv := lemma92PadGeometry_valid_triggers S A u v c hne
  have hdiv := lemma92PadGeometry_trigger_dvd_aux S u v c 0 a _ hv ha
  obtain ⟨tail,U,J,_,_,_,hJ,hUlen,hJlen,_⟩ := lemma92PadGeometry_split_at_trigger S u v z c a 0 (a+c+1) _ hv ha le_rfl
  have hlen : padRho S A u c v (a+c+1)=(false::J).length := by
    simp only [padRho,List.length_cons] ; omega
  refine ⟨by simpa [padRho] using hdiv,?_⟩
  unfold pad
  dsimp only
  rw [hJ,hlen]
  change ((false::J) ++ true::_).getD (false::J).length false=true
  simp [List.getD_eq_getElem?_getD]

end ExactPatternStream.CompletenessProof
end

/- Stage.LevelShape -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

theorem payload_spec (S : List ParseTree) (A : List Bool) (i w : ℕ) (u : Label) (c : ℕ) (v : Label)
    (hne : u≠v) :
    let H:=paddedNodes S A i w u c v
    let C:=paddedBits S A i u c v
    let Z:=payload S A i w u c v
    C.length=H.length+1 ∧ Z.length=H.length ∧ Z.map Prod.snd=H := by
  let H:=paddedNodes S A i w u c v
  let C:=paddedBits S A i u c v
  have hz := pad_sizes (labels S) A u v (.marker i) c hne
  have hh : C.length=H.length+1 := by
    change (pad _ _ _ _ _ _).2.length=(expand S _ _).length+1
    rw [hz.2,hz.1]; simp [expand,labels]
  refine ⟨hh,?_,?_⟩
  · change (C.zip H).length=H.length; simp [hh]
  · change (C.zip H).map Prod.snd=H
    simp [List.map_snd_zip,hh]

end ExactPatternStream.CompletenessProof
end

/- Stage.ActiveTrigger -/
section
namespace ExactPatternStream.CompletenessProof
open ExactPatternStream

private theorem lemma92ActiveTrigger_run_prefix (s : List Label) (u : Label) :
    s.take (s.takeWhile (· = u)).length=List.replicate (s.takeWhile (· = u)).length u := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases he : a=u
    · subst a; simp [List.takeWhile_cons,List.replicate_succ,ih]
    · simp [List.takeWhile_cons,he]

theorem run_word (s : List Label) (u : Label) (c : ℕ) (hc : runLength s u=c) (hv : c+2 ≤ s.length) :
    slice s 1 (c+2)=List.replicate c u++[s.getD (c+1) default] := by
  let X:=s.drop 1
  have hp := lemma92ActiveTrigger_run_prefix X u
  have hx : (X.takeWhile (·=u)).length=c := hc
  rw [hx] at hp
  have h : c< X.length := by simp [X]; omega
  change X.take (c+2-1)=_
  rw [show c+2-1=c+1 by omega,List.take_succ_eq_append_getElem h,hp]
  simp [X,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show c+1< s.length by omega),Nat.add_comm]

theorem first_trigger_image (S : List Label) (A : List Bool) (u v : Label) (c : ℕ)
    (ha : 1∈trigOcc S A u c v) (h0 : A.getD 0 false=false) :
    padRho S A u c v (c+2)=c+2 := by
  let U:=trigOcc S A u c v
  have hsort : U.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have hzero : 0∉U := by
    intro hz
    have h := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    change A.getD 0 false=true at h
    rw [h0] at h
    contradiction
  change 1∈U at ha
  unfold padRho
  change c+2+padShift c (c+2) 0 U=_
  cases he : U with
  | nil => rw [he] at ha; simp at ha
  | cons x xs =>
    rw [he] at ha hsort hzero
    have h1 : x=1 := by
      rcases List.mem_cons.mp ha with h|h
      · omega
      · have := (List.pairwise_cons.mp hsort).1 _ h
        have hx : x≠0 := by rintro rfl; exact hzero (.head _)
        omega
    subst x
    have hb : ∀ z∈xs, 1< z := (List.pairwise_cons.mp hsort).1
    have hz : padShift c (c+2) (1+c+1) xs=0 := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        have hy := hb y (.head _)
        simp [padShift,show ¬y+c+1 ≤ c+2 by omega]
    simp [padShift,show 1+c+1 ≤ c+2 by omega,hz,padCount]

end ExactPatternStream.CompletenessProof
end

/- Stage.PatternBoundary -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

theorem pattern_boundary (F : GroupHash) (i w : ℕ) (P : List ParseTree) (A : List Bool)
    (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true)
    (hl : (labels P).length ≠ 1)
    (hs : runLength (labels P) ((labels P).getD 1 default) ≠ (labels P).length-1) :
    let u:=(labels P).getD 1 default
    let c:=runLength (labels P) u
    let v:=(labels P).getD (c+1) default
    let G:=padGroup F i w u c v P A
    u≠v ∧ c+2≤ P.length ∧ padRho (labels P) A u c v (c+2)=c+2 ∧
      G.2.2.2.2.2.1.getD 0 false=false ∧ G.2.2.2.2.2.1.getD 1 false=true := by
  let ls:=labels P
  let u:=ls.getD 1 default
  let c:=runLength ls u
  let v:=ls.getD (c+1) default
  let g:=c+2
  let p:=padGroup F i w u c v P A
  let Z:=payload P A i w u c v
  let D:=paddedBits P A i u c v
  obtain ⟨hc,hg,huv⟩ := trigger_parameters ls hl hs
  change 1 ≤ c at hc
  change g ≤ ls.length at hg
  change u≠v at huv
  have hgs : c+2 ≤ P.length := by simpa [ls,labels,g] using hg
  have hword : slice ls 1 g=List.replicate c u++[v] := run_word ls u c rfl hg
  have htP : 1∈trigOcc ls A u c v := by
    simp only [trigOcc,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by dsimp [g] at hg; omega,by simpa [show 1+c+1=g by dsimp [g]; omega] using hword,h1⟩
  have hstart := first_trigger_image ls A u v c htP h0
  have hactive := (trigger_boundary ls A u v (.marker i) c 1 huv htP).2
  rw [show 1+c+1=c+2 by omega,hstart] at hactive
  have bits : D.getD g false=true := hactive
  have hz : g ≤ Z.length := by
    have hEnd := (payload_spec P A i w u c v huv).2.1
    have hh := (rho_strict ls A u c v).monotone hg
    change padRho ls A u c v g  ≤  padRho ls A u c v ls.length at hh
    rw [hstart] at hh
    simpa [Z,payload,paddedNodes,expand,ls,labels] using hh.trans_eq
      (by simpa [paddedNodes,expand,ls,labels] using hEnd.symm :
        padRho ls A u c v ls.length=(payload P A i w u c v).length)
  have hQ : 1 ≤ Z.length/g := (Nat.le_div_iff_mul_le (show 0< g by dsimp [g]; omega)).mpr (by simpa using hz)
  have hzero : p.2.2.2.2.2.1.getD 0 false=false := by
    change (groupedBits D (Z.length/g) g).getD 0 false=false
    simp [groupedBits,D,paddedBits,pad,List.getD]
  have hone : p.2.2.2.2.2.1.getD 1 false=true := by
    change (groupedBits D (Z.length/g) g).getD 1 false=true
    simpa [groupedBits,List.getD_eq_getElem?_getD,show 1< Z.length/g+1 by omega] using bits
  exact ⟨huv,hgs,hstart,hzero,hone⟩

end ExactPatternStream.SoundProof
end

/- Stage.Adjacent -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92Adjacent_core_first (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) : Core (lvl (buildFrom F fuel i w P A T C RP RT sP sT) 0) w P T A C sP sT := by
  cases fuel with
  | zero => constructor <;> rfl
  | succ f => rw [buildFrom]; dsimp only; split_ifs <;> constructor <;> rfl

private theorem lemma92Adjacent_tail_index {L : Level} {B : List Level} {j : ℕ} (hj : j+1< topIndex (L::B)) : j< topIndex B := by
  simp [topIndex] at *; omega

private theorem lemma92Adjacent_all_pairs (F : GroupHash) (fuel i w : ℕ) (P T : List ParseTree) (A C : List Bool)
    (RP RT sP sT : List ParseTree) (h0 : A.getD 0 false=false) (h1 : A.getD 1 false=true) :
    let B:=buildFrom F fuel i w P A T C RP RT sP sT
    ∀ j< topIndex B, Adjacent F (lvl B j) (lvl B (j+1)) := by
  dsimp only
  induction fuel generalizing i w P T A C RP RT sP sT with
  | zero => simp [buildFrom,topIndex]
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · simp [topIndex]
    · simp [topIndex]
    · obtain ⟨hne,hg,hr,hz,ho⟩:=pattern_boundary F i w P A h0 h1 hl hs
      intro j hj; cases j with
      | zero =>
        refine ⟨hne,hg,?_,hr,rfl,rfl,rfl,rfl,rfl,?_⟩
        · let u:=(labels P).getD 1 default
          let c:=runLength (labels P) u
          exact run_word (labels P) u c rfl (show c+2≤(labels P).length by rw [show (labels P).length=P.length by simp [labels]]; exact hg)
        · apply lemma92Adjacent_core_first
      | succ j => exact ih _ _ _ _ _ _ _ _ _ _ hz ho j (lemma92Adjacent_tail_index hj)

theorem adjacent (F : GroupHash) (P T : List ℕ) (j : ℕ) (hj : j< topIndex (build F P T)) :
    Adjacent F (lvl (build F P T) j) (lvl (build F P T) (j+1)) :=
  lemma92Adjacent_all_pairs F (P.length+2) 0 1 _ _ _ _ [] [] [] [] rfl (by simp [List.getD]) j hj

end ExactPatternStream.SoundProof
end

/- Stage.HashReaderWords -/
section
namespace ExactPatternStream.HashProof
open ExactPatternStream DynBrooks MachineProof ImplementationProof

theorem hash_prime_square_fits (b w : ℕ) (hb : 4≤ b) (hw : b≤ w) : hashPrime b*hashPrime b≤2^w := by
  have cap := (prime_interval b hb).2
  calc
    _ ≤ 2^(hashQ b)*2^(hashQ b) := Nat.mul_le_mul cap cap
    _ = 2^(hashQ b+hashQ b) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [hashQ]; omega)

end ExactPatternStream.HashProof
end

/- Stage.ReverseGeometry -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof

theorem parent_facts (F : GroupHash) (L D : Level) (h : Adjacent F L D) : ParentFacts L D := by
  let Z:=payload L.P L.AP L.i L.w L.u L.c L.v
  let W:=payload L.T L.AT L.i L.w L.u L.c L.v
  let f:=parentNode F L.i L.u L.v L.c
  obtain ⟨_,hlenZ,hz⟩:=payload_spec L.P L.AP L.i L.w L.u L.c L.v h.distinct
  obtain ⟨_,hlenW,hw⟩:=payload_spec L.T L.AT L.i L.w L.u L.c L.v h.distinct
  change Z.length=(pforest L).length at hlenZ
  change W.length=(tforest L).length at hlenW
  change Z.map Prod.snd=pforest L at hz
  change W.map Prod.snd=tforest L at hw
  obtain ⟨hp,ht,hA,hC,hsp,hst,hwidth⟩:=h.next
  change D.P=chunks f Z L.g at hp
  change D.T=chunks f W L.g at ht
  change D.stackP=tailNodes Z L.g++L.stackP at hsp
  change D.stackT=tailNodes W L.g++L.stackT at hst
  have tail : tailNodes Z L.g=rightPart L := by simp [rightPart,pcut,←hz,tailNodes,slice]
  have cover:=covered_leaves F L.i L.u L.v L.c W
  change leavesOf (chunks f W L.g)++leavesOf (tailNodes W L.g)=leavesOf (W.map Prod.snd) at cover
  rw [hw] at cover
  constructor
  · rw [hp]; simp [chunks,hlenZ]
  · rw [ht]; simp [chunks,hlenW]
  · exact hwidth
  · simp only [Level.Res,hsp,tail,leaves_append]
  · simp only [Level.Tbar,ht,hst,leaves_append,←List.append_assoc,cover]
  · change D.AT=groupedBits _ (W.length/L.g) L.g at hC
    rwa [hlenW] at hC

end ExactPatternStream.SoundProof
end

/- Stage.LevelDimensions -/
section
namespace ExactPatternStream.SoundProof
open ExactPatternStream CompletenessProof ResidualProof

private theorem lemma92LevelDimensions_positions (F : GroupHash) (fuel i w : ℕ) (P : List ParseTree) (AP : List Bool)
    (T : List ParseTree) (AT : List Bool) (RP RT sP sT : List ParseTree) :
    let B:=buildFrom F fuel i w P AP T AT RP RT sP sT
    ∀ j< B.length, (lvl B j).i=i+j ∧ j≤ fuel ∧ (lvl B j).P.length≤ P.length := by
  dsimp only
  induction fuel generalizing i w P AP T AT RP RT sP sT with
  | zero => intro j hj; have he : j=0 := by simpa [buildFrom] using hj
            subst j; exact ⟨rfl,le_rfl,le_rfl⟩
  | succ fuel ih =>
    rw [buildFrom]; dsimp only
    split_ifs with hl hs
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; have he : j=0 := by simpa using hj
      subst j; exact ⟨rfl,Nat.zero_le _,le_rfl⟩
    · intro j hj; cases j with
      | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
      | succ j =>
        obtain ⟨idn,lim,sz⟩:=ih _ _ _ _ _ _ _ _ _ _ j (Nat.lt_of_succ_lt_succ hj)
        have step:=parent_length F i w _ (runLength (labels P) ((labels P).getD 1 default)) _ P AP (trigger_parameters (labels P) hl hs).2.2
        exact ⟨idn.trans (by omega),by omega,sz.trans (by nlinarith)⟩

theorem dimensions (F : GroupHash) (P T : List ℕ) (i : ℕ) (hi : i≤ topIndex (build F P T)) :
    let B:=build F P T
    (lvl B i).i=i ∧ topIndex B≤ P.length+2 ∧ (lvl B i).P.length≤ P.length+1 := by
  let B:=build F P T
  have hn : B≠[] := by apply buildFrom_ne_nil
  have hh : topIndex B< B.length := by have:=List.length_pos_iff.mpr hn; unfold topIndex; omega
  have all:=lemma92LevelDimensions_positions F (P.length+2) 0 1 (.base Leaf.guard false :: P.map (fun a => ParseTree.base (.sym a) true))
    (false :: List.replicate (P.length+1) true) (T.map (fun a => ParseTree.base (.sym a) true))
    (List.replicate (T.length+1) true) [] [] [] []
  have now:=all i (hi.trans_lt hh)
  exact ⟨by simpa [build] using now.1,(all _ hh).2.1,by simpa [build] using now.2.2⟩

end ExactPatternStream.SoundProof
end

/- Stage.SeedFirstAddressBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow

theorem first_record_address_bounds {k n m σ j w : ℕ} (hm : 1≤ m) (mn : m≤ n) (npos : 3≤ n)
    (alph : 1≤ σ) (alphabet : σ≤ n^k) (trigger : j≤ m)
    (word : (2048*(k+1))*ell n≤ w) :
    0< w ∧ 544<2^w ∧ 2≤ m+σ ∧ 4*(m+σ)<2^w ∧ 4*(j+2)<2^w ∧
    512+68*(8*Nat.clog 2 (m+σ))+1<2^w ∧ 2*Nat.clog 2 (j+2)+1<2^w := by
  let e:=ell n
  let a:=(k+1)*e
  have ep : 1≤ e := le_max_left _ _
  have ea : e≤ a := Nat.le_mul_of_pos_left _ (by omega)
  have spacious : 2048*a≤ w := by simpa only [a,e,Nat.mul_assoc] using word
  have nBound : n+1≤2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have mBound : m≤2^a := (mn.trans (by omega : n≤2^e)).trans (Nat.pow_le_pow_right (by decide) ea)
  have σBound : σ≤2^a := calc
    σ ≤ (2^e)^k := alphabet.trans (Nat.pow_le_pow_left (by omega : n≤2^e) _)
    _ = 2^(e*k) := by rw [pow_mul]
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a];rw [Nat.mul_comm e k,Nat.succ_mul];omega)
  have b4 : 16*(2^a)≤2^w := calc
    _ = 2^(a+4) := by rw [pow_add];omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have powPos : 0<2^a := Nat.two_pow_pos _
  have mlog : Nat.clog 2 (m+σ)≤ a+1 := Nat.clog_le_of_le_pow (by rw [pow_succ];omega)
  have jlog : Nat.clog 2 (j+2)≤ a+2 := Nat.clog_le_of_le_pow (by rw [pow_add];omega)
  have wlt : w<2^w := Nat.lt_two_pow_self
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.ProjectionRegionBudget -/
section
namespace ExactPatternStream.HashProof
open ImplementationProof

theorem projection_workspace_bits (D b : ℕ) (hb : 4 ≤ b) :
    projectionRegionBits D b + projectionJobBits D b ≤ 10*b*(D+1) := by
  have q : 2*hashQ b ≤ b := by unfold hashQ; omega
  exact projection_bank_budget b (hashQ b) D hb q

theorem projection_workspace_fits {σ m : ℕ} (hσ : 1 ≤ σ) (hm : 1 ≤ m)
    (B : List Level) (i : ℕ) (long : hashB σ m < hashInputWidth σ m B i) :
    let b := hashB σ m
    let D := hashRounds (hashInputWidth σ m B i) b
    projectionRegionBits D b + projectionJobBits D b ≤ countHashBits σ m i (lvl B i).c := by
  dsimp only
  let L := hashInputWidth σ m B i
  let b := hashB σ m
  let d := Nat.clog 2 ((lvl B i).c+2)
  have large : 1 < bigL σ m := by
    unfold bigL
    have h : 0 < Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    omega
  have hb : 4 ≤ b := by
    have h : 0 < Nat.clog 2 (bigL σ m) := Nat.clog_pos (by decide) large
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  let tail := 3*d + (if i=0 then bigL σ m else 0)
  have castTail : (tail:ℝ) = 3*(d:ℝ) + (if i=0 then (bigL σ m:ℝ) else 0) := by
    dsimp [tail]
    split_ifs <;> push_cast <;> rfl
  have logle : Real.logb 2 (2+(L:ℝ)/b) ≤ (tail:ℝ) := by
    rw [castTail]
    exact packed_level_log hσ hm B i
  let total := projectionRegionBits (hashRounds L b) b + projectionJobBits (hashRounds L b) b
  have hcast : (total:ℝ) ≤ (10*b*(hashRounds L b+1):ℕ) := by
    exact_mod_cast projection_workspace_bits (hashRounds L b) b hb
  have rate := hcast.trans (projection_bits_le long hb)
  have final : (total:ℝ) ≤ (countHashBits σ m i (lvl B i).c:ℝ) := by
    change (total:ℝ) ≤ ((170*b*tail:ℕ):ℝ)
    push_cast
    exact rate.trans (mul_le_mul_of_nonneg_left logle (by positivity))
  exact_mod_cast final

end ExactPatternStream.HashProof
end

/- Stage.SeedRowWidth -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open MainProof HashProof

theorem width_from_headers {k n m σ : ℕ} (hm : 1≤ m) (hmn : m≤ n) (hn : 3≤ n)
    (hσ : 1≤ σ) (bound : σ≤ n^k) :
    let w:=(8*(64*(k+2)+2))*ell n
    let q:=hashQ (hashB σ m)
    2*blockLen σ m<2^w ∧ 0< q ∧ 2*q< w ∧ hashPrime (hashB σ m)≤2^q ∧ (hashPrime (hashB σ m))^2<2^w := by
  let d:=(64*(k+2)+2)*ell n
  let w:=8*d
  have width_eq : (8*(64*(k+2)+2))*ell n=w := by simp [w,d,Nat.mul_assoc]
  dsimp only
  rw [width_eq]
  have cover : 2^(4*bigL σ m)<2^d :=
    (residualPrime_bounds k n m σ hmn hn bound).1.trans (seed_moduli_fit k n m σ hmn hn bound).2
  have ll : 4*bigL σ m< d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cover
  have logle : Nat.clog 2 (bigL σ m)≤ bigL σ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨_,r,hs⟩:=packed_widths hσ hm
  have raw : levelBits σ m 0< w := by dsimp [w]; omega
  have node : levelBits σ m 1< w := by
    have hn:=hs 1 (by decide)
    unfold hashB at hn
    dsimp [w]; omega
  have header : m+3 ≤ 2^(ell n+1) := by rw [pow_succ]; have:=lt_pow_ell n; omega
  have bp : Nat.clog 2 (bigL σ m)>0 := by
    have a : 0< Nat.clog 2 (m+σ) := Nat.clog_pos (by decide) (by omega)
    apply Nat.clog_pos (by decide)
    unfold bigL; omega
  have b4 : 4≤ hashB σ m := by unfold hashB; omega
  have qpos : 0< hashQ (hashB σ m) := by unfold hashQ; omega
  have lo : ell n≤ d := by
    have := Nat.le_mul_of_pos_left (ell n) (show 0<64*(k+2)+2 by omega)
    exact this
  have dpos : 2≤ d := by
    have :=Nat.mul_le_mul_left (64*(k+2)+2) (ell_pos n)
    dsimp [d]; omega
  have cnt : Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2 ≤ 2*w := by
    simp [levelBits] at raw node
    omega
  have width_bits : 2*w≤2^(d+4) := by
    have cover : d≤2^d := Nat.lt_two_pow_self.le
    dsimp [w]; rw [pow_add]; norm_num; omega
  have block : 2*blockLen σ m<2^w := calc
    _ ≤ 2 * (2^(ell n+1) * 2^(d+4)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul header (cnt.trans width_bits))
    _ = 2^(1+(ell n+1)+(d+4)) := by simp only [pow_add,pow_one,Nat.mul_assoc]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by dsimp [w]; omega)
  have hb : 2+hashB σ m+bCnt σ m< w := by simpa [levelBits] using node
  have both : 2*hashQ (hashB σ m)< w := by unfold hashQ; omega
  have pcap:=(prime_interval _ b4).2
  refine ⟨block,qpos,both,pcap,?_⟩
  calc
    _ ≤ (2^(hashQ (hashB σ m)))^2 := Nat.pow_le_pow_left pcap _
    _ = 2^(2*hashQ (hashB σ m)) := by rw [←pow_mul,Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) both

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.HashRoundCountBounds -/
section
namespace ExactPatternStream.ImplementationProof.SeedRow
open SoundProof ResidualProof

theorem row_count_condition {σ m g i : ℕ} (arity : g ≤ m+1) :
    g*levelBits σ m i + hashB σ m + 4 ≤ blockLen σ m := by
  let H := Nat.clog 2 (σ+2)+hashB σ m+bCnt σ m+2
  have width : levelBits σ m i ≤ H := by unfold levelBits; dsimp [H]; split <;> omega
  have inside : g*levelBits σ m i ≤ (m+1)*H := Nat.mul_le_mul arity width
  have spare : hashB σ m+4 ≤ 2*H := by dsimp [H]; omega
  change _ ≤ (m+3)*H
  rw [show m+3=(m+1)+2 by omega,Nat.add_mul]
  omega

theorem promoted_count_room {σ k n w : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1 ≤ P.length) (hmn : P.length ≤ n) (hn : 3 ≤ n) (hs : 1 ≤ σ) (bound : σ ≤ n^k)
    (wide : (8*(64*(k+2)+2))*ell n ≤ w) {i : ℕ} (hi : i < topIndex (seededBuild P T s)) :
    let B := seededBuild P T s
    2*(hashInputWidth σ P.length B i+hashB σ P.length+4) < 2^w := by
  let L := lvl (seededBuild P T s) i
  have dim := dimensions (seededF s) (rawStr P) (rawStr T) i hi.le
  have hg := (adjacent (seededF s) (rawStr P) (rawStr T) i hi).span.trans dim.2.2
  have groupSize : L.g ≤ P.length+1 := by simpa [L,rawStr,seededBuild] using hg
  have cap := (width_from_headers hm hmn hn hs bound).1
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact (Nat.mul_le_mul_left 2 (row_count_condition (σ:=σ) (i:=i) groupSize)).trans_lt (cap.trans_le pow)

end ExactPatternStream.ImplementationProof.SeedRow
end

/- Stage.OutputClock -/
section
namespace ExactPatternStream.OutputClock
open DynBrooks MachineProof

theorem width_cap (n : ℕ) : 4*n < 2^(4*ell n) := by
  have h := MainProof.lt_pow_ell n
  have hp := MainProof.ell_pos n
  have e : 4 ≤ 2^(3*ell n) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ 3*ell n)
  calc
    _ < 4*2^(ell n) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ 2^(3*ell n)*2^(ell n) := Nat.mul_le_mul_right _ e
    _ = _ := by rw [←pow_add]; congr 1; omega

end ExactPatternStream.OutputClock
end

/- Stage.UniformPhysicalWidths -/
section
namespace ExactPatternStream.ImplementationProof
open MachineProof

theorem uniform_physical_widths (k : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n P.length σ
      p*p ≤ 2^w ∧ 4*P.length < 2^w ∧
      ∀ j ≤ topIndex (seededBuild P T seed),
        (∑ i ∈ Finset.range j,
          ((countHeader (lvl (seededBuild P T seed) i).c).length+
            countPayloadBits σ P.length n i (lvl (seededBuild P T seed) i).c)) < 2^w := by
  obtain ⟨offsetWidth,offsets⟩ := count_records_offsets_fit k
  let arithmetic := 2*(64*(k+1)+33)
  let cw := max (max 4 arithmetic) offsetWidth
  refine ⟨cw,?_⟩
  intro σ P T seed hm lengths hn alpha
  let n := T.length
  have more (a : ℕ) (bound : a ≤ cw) : 2^(a*ell n) ≤ 2^(cw*ell n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ bound)
  have arithBound : arithmetic ≤ cw := le_trans (le_max_right 4 arithmetic) (le_max_left ..)
  have clockBound : 4 ≤ cw := le_trans (le_max_left 4 arithmetic) (le_max_left ..)
  have offsetBound : offsetWidth ≤ cw := le_max_right ..
  refine ⟨(residual_square_fits k n P.length σ lengths hn alpha).trans (more _ arithBound),
    ((Nat.mul_le_mul_left 4 lengths).trans_lt (OutputClock.width_cap n)).trans_le (more _ clockBound),?_⟩
  intro j hj
  exact (offsets P T seed hn hm lengths alpha j hj).trans_le (more _ offsetBound)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainedNodeWidth -/
section
namespace ExactPatternStream.ImplementationProof
open ExactPatternStream SoundProof CompletenessProof ResidualProof

theorem trained_width_product {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    let B := seededBuild P T ω
    (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g := by
  let B := seededBuild P T ω
  change i≤ topIndex B at hi
  change (lvl B i).w=∏ j ∈ Finset.range i,(lvl B j).g
  induction i with
  | zero =>
    change (lvl (build (seededF ω) (rawStr P) (rawStr T)) 0).w=_
    unfold build; rw [buildFrom]; dsimp only
    split_ifs <;> simp [lvl,lastLevel]
  | succ i ih =>
    have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i (by omega : i< topIndex B)
    have next : (lvl B (i+1)).w=(lvl B i).w*(lvl B i).g := (parent_facts _ _ _ adj).width
    rw [Finset.prod_range_succ,next,ih (by omega)]

theorem trained_width_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i≤ topIndex (seededBuild P T ω)) :
    (lvl (seededBuild P T ω) i).w<2^(4*ell T.length) := by
  let B := seededBuild P T ω
  let n := T.length
  change i≤ topIndex B at hi
  change (lvl B i).w<2^(4*ell n)
  have entire : (∏ j ∈ Finset.range (topIndex B),(lvl B j).g)≤(P.length+1)^3 := by
    simpa [B,seededBuild,rawStr,Level.g] using group_sizes_product (seededF ω) (rawStr P) (rawStr T)
  have prefix_bound : (Finset.range i).prod (fun j=>(lvl B j).g) ≤
      (Finset.range (topIndex B)).prod (fun j=>(lvl B j).g) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hi) (fun j _ _ => by simp [Level.g])
  have word : n+1 ≤ 2^ell n :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have high : ell n>0 := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  calc
    _ = ∏ j ∈ Finset.range i,(lvl B j).g := trained_width_product P T ω i hi
    _ ≤ (P.length+1)^3 := prefix_bound.trans entire
    _ ≤ (2^ell n)^3 := Nat.pow_le_pow_left ((Nat.add_le_add_right hmn 1).trans word) _
    _ < 2^(4*ell n) := by
      rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide : 1<2); omega

theorem trained_count_field_fits {σ : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length≤ T.length) (i : ℕ) (hi : i< topIndex (seededBuild P T ω)) :
    Nat.clog 2 ((lvl (seededBuild P T ω) i).c+2)≤4*ell T.length := by
  let B := seededBuild P T ω
  have pos : 0<(∏ j ∈ Finset.range i,(lvl B j).g) :=
    Finset.prod_pos fun j _ => by simp [Level.g]
  have small := trained_width_fits P T ω hmn (i+1) hi
  rw [trained_width_product P T ω (i+1) hi,Finset.prod_range_succ] at small
  have cg : (lvl B i).g ≤ (∏ j ∈ Finset.range i,(lvl B j).g)*(lvl B i).g :=
    Nat.le_mul_of_pos_left _ pos
  exact Nat.clog_le_of_le_pow ((cg.trans_lt small).le)

end ExactPatternStream.ImplementationProof
end

/- Stage.TrainingPromotionFit -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks SoundProof

theorem promotion_word_fit {σ w : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length)
    (hmn : P.length ≤ T.length) (word : 4 * ell T.length ≤ w)
    (i : ℕ) (hi : i < topIndex (seededBuild P T ω)) :
    let L := lvl (seededBuild P T ω) i
    L.c + 2 < 2^w ∧ L.w * (L.c + 2) < 2^w ∧
      (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl (seededBuild P T ω) (i+1)).w := by
  let B := seededBuild P T ω
  let L := lvl B i
  have adj := adjacent (seededF ω) (rawStr P) (rawStr T) i hi
  have next : (lvl B (i+1)).w = L.w * (L.c+2) := (parent_facts _ _ _ adj).width
  have small := (trained_width_fits P T ω hmn (i+1) hi).trans_le
    (Nat.pow_le_pow_right (show 0 < 2 by decide) word)
  change (lvl B (i+1)).w < 2^w at small
  rw [next] at small
  have pos : 0 < L.w := by
    change 0 < (lvl B i).w
    rw [trained_width_product P T ω i hi.le]
    exact Finset.prod_pos fun j _ => by simp [Level.g]
  refine ⟨(Nat.le_mul_of_pos_left _ pos).trans_lt small, small, ?_⟩
  change (BitVec.ofNat w (L.w * (L.c + 2))).toNat = (lvl B (i+1)).w
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact next.symm

end ExactPatternStream.ImplementationProof
end

/- Stage.RecordArenaArithmetic -/
section
namespace ExactPatternStream.PackedRAM

theorem arena_address_margin (old registerWidth L registers reserve bits : ℕ)
    (lpos : 1≤ L) (regs : registers<2^registerWidth)
    (seed : reserve<17*(old*L)) (data : bits<2^(old*L)) :
    let w := arenaWordFactor old registerWidth*L
    4*L≤ w ∧ 0< w ∧ 2<2^w ∧ 2^(old*L)≤2^w ∧
      registers+reserve+1+(bits+w-1)/w+1<2^w := by
  let D := max (old+5) (max registerWidth 4)
  let w := (D+3)*L
  let cap := 2^(D*L)
  have reserved : old+5≤ D := le_max_left _ _
  have fourth : 4≤ D := (le_max_right registerWidth 4).trans (le_max_right (old+5) _)
  have minReg : registerWidth≤ D := (le_max_left registerWidth 4).trans (le_max_right (old+5) _)
  have four : 4*L≤ w := Nat.mul_le_mul_right _ (fourth.trans (Nat.le_add_right D 3))
  have positive : 0< w := Nat.mul_pos (by omega) lpos
  have capPos : 0< cap := Nat.pow_pos (by decide)
  have grow : old*L+5≤ D*L := by
    have hw := Nat.mul_le_mul_right L reserved
    rw [Nat.add_mul] at hw
    omega
  have capLarge : 8*cap≤2^w := by
    have exponents : D*L+3≤ w := by
      dsimp [w]
      rw [Nat.add_mul]
      omega
    calc
      8*cap = 2^(D*L+3) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) exponents
  have oldCap : 2^(old*L)≤ cap := Nat.pow_le_pow_right (by decide) (by omega)
  have capFit : cap≤2^w := (Nat.le_mul_of_pos_left cap (by decide)).trans capLarge
  have big : 2<2^w := by
    have lower : 4≤ w := (Nat.le_mul_of_pos_right 4 lpos).trans four
    exact (show 2<2^4 by decide).trans_le (Nat.pow_le_pow_right (by decide) lower)
  have room : reserve< cap := calc
    reserve < 17*(old*L) := seed
    _ ≤ 17*2^(old*L) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 32*2^(old*L) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(old*L+5) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
    _ ≤ cap := Nat.pow_le_pow_right (by decide) grow
  have regsFit : registers< cap := regs.trans_le (Nat.pow_le_pow_right (by decide)
    (minReg.trans (Nat.le_mul_of_pos_right _ lpos)))
  have bitsFit : bits< cap := data.trans_le oldCap
  have round : (bits+w-1)/w≤ bits := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    rw [Nat.succ_mul]
    have help := Nat.le_mul_of_pos_right bits positive
    omega
  refine ⟨four,positive,big,oldCap.trans capFit,?_⟩
  change registers+reserve+1+(bits+w-1)/w+1<2^w
  omega

end ExactPatternStream.PackedRAM
end

/- Stage.RecordArenaWidth -/
section
namespace ExactPatternStream.PackedRAM
open ImplementationProof

theorem uniform_record_arena_width (k registers : ℕ) :
    ∃ cw : ℕ, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let m := P.length
      let n := T.length
      let w := cw*ell n
      let p : ℕ := residualPrime n m σ
      let B := seededBuild P T seed
      let bits := fun j => ∑ i ∈ Finset.range j,
        ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
      p*p ≤ 2^w ∧ 4*m<2^w ∧ 0< w ∧ 2<2^w ∧
      (∀ j ≤ topIndex B, bits j<2^w ∧ ∀ group : ℕ,
        let base := recordsBaseAfterSeeds registers (68*bigL σ m) group
        base+(bits j+w-1)/w+1<2^w) ∧
      ∀ i< topIndex B,
        2*i<2^w ∧ (lvl B i).c<2^w ∧ (countHeader (lvl B i).c).length ≤ w := by
  obtain ⟨C,old⟩ := uniform_physical_widths k
  let cw := arenaWordFactor C (ell registers)
  refine ⟨cw,?_⟩
  intro σ P T seed hm hmn hn hσ
  let m := P.length
  let n := T.length
  let L := ell n
  let w := cw*L
  let p : ℕ := residualPrime n m σ
  let B := seededBuild P T seed
  let bits := fun j => ∑ i ∈ Finset.range j,
    ((countHeader (lvl B i).c).length+countPayloadBits σ m n i (lvl B i).c)
  change m ≤ n at hmn
  change 3 ≤ n at hn
  have lpos : 1 ≤ L := MainProof.ell_pos n
  obtain ⟨prime,clock,offset⟩ := old P T seed hm hmn hn hσ
  change p*p ≤ 2^(C*L) at prime
  have ppos : 0< p := (residualPrime n m σ).property.pos
  have logCap : 4*bigL σ m< C*L := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    exact (residualPrime_bounds k n m σ hmn hn hσ).1.trans_le
      ((Nat.le_mul_of_pos_left p ppos).trans prime)
  have seedCap : 68*bigL σ m<17*(C*L) := by omega
  have regs := MainProof.lt_pow_ell registers
  have widths (j : ℕ) (hj : j ≤ topIndex B) :=
    arena_address_margin C (ell registers) L registers (68*bigL σ m) (bits j)
      lpos regs seedCap (offset j hj)
  obtain ⟨four,pos,big,extend,_⟩ := widths 0 (Nat.zero_le _)
  change 4*L ≤ w at four
  refine ⟨prime.trans extend,clock.trans_le extend,pos,big,?_,?_⟩
  · intro j hj
    refine ⟨(offset j hj).trans_le extend,?_⟩
    intro group
    have cap := (widths j hj).2.2.2.2
    change registers+68*bigL σ m+1+(bits j+w-1)/w+1 < 2^w at cap
    have frac : (68*bigL σ m)/group ≤ 68*bigL σ m := Nat.div_le_self (68*bigL σ m) group
    change registers+(68*bigL σ m)/group+1+(bits j+w-1)/w+1<2^w
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left frac registers) 1) _) 1).trans_lt cap
  · intro i hi
    change i < topIndex B at hi
    have dimensions := SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i hi.le
    have depth : topIndex B ≤ m+2 := by simpa [B,m,seededBuild,rawStr] using dimensions.2.1
    have loop_bound (j h m₀ n₀ : ℕ) (h₁ : j < h) (h₂ : h ≤ m₀+2)
        (h₃ : m₀ ≤ n₀) (h₄ : 3 ≤ n₀) : 2*j ≤ 4*n₀ := by omega
    have loops := loop_bound i (topIndex B) m n hi depth hmn hn
    have count := (promotion_word_fit P T seed hmn four i hi).1
    change (lvl B i).c+2 < 2^w at count
    refine ⟨(loops.trans_lt (OutputClock.width_cap n)).trans_le
      (Nat.pow_le_pow_right (by decide) four),(Nat.le_add_right _ 2).trans_lt count,?_⟩
    have span := (SoundProof.adjacent (seededF seed) (rawStr P) (rawStr T) i hi).span
    have limit : (lvl B i).c+2 ≤ n+1 := by
      have level : (lvl B i).P.length ≤ m+1 := by
        simpa [B,m,seededBuild,rawStr] using dimensions.2.2
      exact span.trans (level.trans (Nat.succ_le_succ hmn))
    have field : Nat.clog 2 ((lvl B i).c+2) ≤ L :=
      (Nat.clog_mono_right 2 limit).trans (le_max_right _ _)
    change (countHeader (lvl B i).c).length ≤ w
    rw [countHeader_len]
    have header_fits (a l u : ℕ) (h₁ : a ≤ l) (h₂ : 4*l ≤ u) (h₃ : 1 ≤ l) : 2*a+1 ≤ u := by omega
    exact header_fits _ _ _ field four lpos

end ExactPatternStream.PackedRAM
end

/- Stage.ProjectionWorkspaceWidth -/
section
namespace ExactPatternStream.HashProof

theorem projection_shared_width (k n m σ : ℕ) (hm : 1 ≤ m) (hσ : 1 ≤ σ)
    (hmn : m ≤ n) (alphabet : σ ≤ n^k) :
    let b := hashB σ m
    let w := (2*(64*(k+1)+33))*ell n
    4*hashQ b+2 ≤ w ∧ b ≤ w ∧ hashPrime b*hashPrime b ≤ 2^w := by
  let l := ell n
  let a := (k+1)*l
  let t := Nat.clog 2 (m+σ)
  let b := hashB σ m
  let w := (2*(64*(k+1)+33))*l
  have lpos : 1 ≤ l := MainProof.ell_pos n
  have hn : n ≤ 2^l := (MainProof.lt_pow_ell n).le
  have el : l ≤ a := by
    dsimp only [a]
    rw [Nat.succ_mul]
    omega
  have ek : k*l ≤ a := by
    dsimp only [a]
    rw [Nat.succ_mul]
    omega
  have nk : n^k ≤ 2^(k*l) := by
    rw [Nat.mul_comm k l,Nat.pow_mul]
    exact Nat.pow_le_pow_left hn k
  have x := hmn.trans (hn.trans (Nat.pow_le_pow_right (n:=2) (by decide) el))
  have y := alphabet.trans (nk.trans (Nat.pow_le_pow_right (n:=2) (by decide) ek))
  have sum : m+σ ≤ 2^(a+1) := by rw [Nat.pow_succ]; omega
  have atmost : a+1 ≤ (k+2)*l := by
    change (k+1)*l+1 ≤ (k+1+1)*l
    rw [Nat.succ_mul (k+1) l]
    omega
  have bound : t ≤ (k+2)*l := (Nat.clog_le_of_le_pow (b:=2) sum).trans atmost
  have big : bigL σ m ≤ 2^(t+3) := by
    change 8*t ≤ 2^(t+3)
    rw [Nat.pow_add,Nat.mul_comm 8 t]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have bcap : b ≤ 16*(t+3) :=
    Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (b:=2) big)
  have bmin : 4 ≤ b := by
    have hb := (ImplementationProof.packed_widths hσ hm).1
    change 1 ≤ 16*Nat.clog 2 (bigL σ m) at hb
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  have digits : 4*hashQ b+2 ≤ w := by
    have coefficients : 32*(k+2)+98 ≤ 2*(64*(k+1)+33) := by omega
    have left : 4*hashQ b+2 ≤ 32*((k+2)*l)+98 := by
      unfold hashQ
      omega
    calc
      _ ≤ 32*((k+2)*l)+98 := left
      _ ≤ (32*(k+2)+98)*l := by
        rw [Nat.add_mul (32*(k+2)) 98 l,Nat.mul_assoc 32 (k+2) l]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ ≤ w := Nat.mul_le_mul_right _ coefficients
  have b_le : b ≤ w := by
    apply le_trans _ digits
    unfold hashQ
    omega
  exact ⟨digits,b_le,hash_prime_square_fits b w bmin b_le⟩

end ExactPatternStream.HashProof
end

/- Stage.ProjectionCountedPlacement -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem projection_kernel_in_arena {w base offset d q bits registers : ℕ}
    (hw : 0 < w) (scratch : 38 ≤ registers) (endBound : offset+d*(4*q+2) ≤ bits) :
    jobKernelCells w base offset d q ⊆ Finset.range registers ∪ guardedRecordArea base bits w := by
  intro r hr
  rcases Finset.mem_union.mp hr with small|cell
  · exact Finset.mem_union_left _ ((Finset.range_mono scratch) small)
  · apply Finset.mem_union_right
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp cell
    have bound:= (packed_area_interval.mp
      (show base+(offset+d*(4*q+2))/w+1 ∈ guardedRecordArea base bits w from
        (record_guard_write (base:=base) hw endBound).2)).2
    apply packed_area_interval.mpr
    exact ⟨(Nat.le_add_right _ _).trans lo,hi.trans_lt bound⟩

theorem counted_projection_placement (k registers : ℕ) (scratch : 38 ≤ registers) :
    ∃ floor : ℕ, ∀ cw ≥ floor, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → 3 ≤ T.length → σ ≤ T.length^k →
      let B:=seededBuild P T seed
      let n:=T.length
      let m:=P.length
      let w:=cw*ell n
      let b:=hashB σ m
      let q:=hashQ b
      let p:=hashPrime b
      let stride:=4*q+2
      let len:=fun j=>(countHeader (lvl B j).c).length+countPayloadBits σ m n j (lvl B j).c
      ∀ height ≤ topIndex B, ∀ i < height, b < hashInputWidth σ m B i →
      let d:=hashRounds (hashInputWidth σ m B i) b
      let h:=countHashBits σ m i (lvl B i).c
      let start:=startBit len i+(countHeader (lvl B i).c).length
      let frames:=start+h
      let jobs:=frames+projectionRegionBits d b
      3 ≤ w ∧ stride ≤ w ∧ p ≤ 2^q ∧ p*p ≤ 2^w ∧ 2*(d+1) < 2^w ∧
      ProjectionBanksApart d q frames jobs ∧ jobs+(d+1)*stride ≤ start+2*h ∧
      jobs+d*stride < 2^w ∧ frames+d*stride < 2^w ∧
      ∀ group, let base:=recordsBaseAfterSeeds registers (68*bigL σ m) group
        base+(jobs+d*stride)/w+1 < 2^w ∧ base+(frames+d*stride)/w+1 < 2^w ∧
        jobKernelCells w base jobs d q ∪ jobKernelCells w base frames d q ⊆
          Finset.range registers ∪ guardedRecordArea base (startBit len height) w := by
  obtain ⟨C,arena⟩:=uniform_record_arena_width k registers
  let A:=2*(64*(k+1)+33)
  refine ⟨max C A,?_⟩
  intro cw multiple σ P T seed hm hmN hn alphabet B n m w b q p stride len height live i ix long d h start frames jobs
  have nonempty : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have minB : 4 ≤ b := by
    have pos:= (packed_widths nonempty hm).1
    change 1 ≤ 16*Nat.clog 2 (bigL σ m) at pos
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  let prev:=C*ell n
  have liftA : A*ell n ≤ w := Nat.mul_le_mul_right _ ((le_max_right C A).trans multiple)
  have liftC : prev ≤ w := Nat.mul_le_mul_right _ ((le_max_left C A).trans multiple)
  have grow : 2^prev ≤ 2^w := Nat.pow_le_pow_right (by decide) liftC
  obtain ⟨width,bfit,mul⟩:=projection_shared_width k n m σ hm nonempty hmN alphabet
  obtain ⟨_,_,positive,_,fits,_⟩:=arena P T seed hm hmN hn alphabet
  change 0 < prev at positive
  let endAt:=startBit len (i+1)
  obtain ⟨endFit,cap⟩:=fits (i+1) (ix.trans_le live)
  change endAt < 2^prev at endFit
  have workspace:=projection_workspace_fits nonempty hm B i long
  change projectionRegionBits d b + (d+1)*stride ≤ h at workspace
  have fitsBuffer : jobs+(d+1)*stride ≤ start+2*h := by dsimp only [jobs,frames]; omega
  have inLevel : start+2*h ≤ endAt := by
    dsimp only [start,endAt]
    rw [startBit_succ]
    dsimp only [len,countPayloadBits,h]
    omega
  have framesBefore : frames+d*stride ≤ jobs := by
    change frames+d*stride ≤ frames+(d*stride+4*q)
    omega
  have jobsEnd : jobs+d*stride ≤ endAt := by
    have all := fitsBuffer.trans inLevel
    rw [Nat.succ_mul] at all
    omega
  have framesEnd : frames+d*stride ≤ endAt :=
    framesBefore.trans ((Nat.le_add_right _ _).trans jobsEnd)
  have dFits : 2*(d+1) ≤ endAt := by
    have twice:=Nat.mul_le_mul_left (d+1) (show 2 ≤ stride by dsimp only [stride]; omega)
    rw [Nat.mul_comm (d+1) 2] at twice
    exact twice.trans ((Nat.le_add_left _ jobs).trans (fitsBuffer.trans inLevel))
  have finishAt : endAt ≤ startBit len height := startBit_mono len ix
  have enough : 3 ≤ w := (show 3 ≤ b by omega).trans (bfit.trans liftA)
  refine ⟨enough,width.trans liftA,(prime_interval b minB).2,
    mul.trans (Nat.pow_le_pow_right (by decide) liftA),dFits.trans_lt (endFit.trans_le grow),
    Or.inl framesBefore,fitsBuffer,jobsEnd.trans_lt (endFit.trans_le grow),framesEnd.trans_lt (endFit.trans_le grow),?_⟩
  intro group base
  have guard:=cap group
  change base+(endAt+prev-1)/prev+1 < 2^prev at guard
  have bound (a : ℕ) (h : a ≤ endAt) : base+a/w+1 < 2^w := by
    have div : a/w ≤ (endAt+prev-1)/prev :=
      (Nat.div_le_div_left liftC positive).trans (Nat.div_le_div_right (by omega))
    exact (Nat.add_le_add_right (Nat.add_le_add_left div base) 1).trans_lt (guard.trans_le grow)
  exact ⟨bound _ jobsEnd,bound _ framesEnd,
    Finset.union_subset (projection_kernel_in_arena (by omega) scratch (jobsEnd.trans finishAt))
      (projection_kernel_in_arena (by omega) scratch (framesEnd.trans finishAt))⟩

end ExactPatternStream.HashProof
end

/- Stage.CounterSlotWidth -/
section
namespace ExactPatternStream.CounterProof

theorem counter_slot_width_fit (k n m σ : ℕ) (hmn : m ≤ n) (hσ : σ ≤ n^k) :
    let w := (2*(64*(k+1)+33))*ell n
    slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w := by
  let e := ell n
  let w := (2*(64*(k+1)+33))*e
  have ePos : 1 ≤ e := le_max_left _ _
  have nFit : n+1 ≤ 2^e :=
    (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  let b := (k+1)*e
  have nBound : n ≤ 2^b := by
    exact (Nat.le_of_succ_le nFit).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have sBound : σ ≤ 2^b := by
    calc
      σ ≤ n^k := hσ
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_succ_le nFit) _
      _ ≤ 2^b := by
        rw [←pow_mul,Nat.mul_comm e k]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have total : m+σ ≤ 2^(b+1) := by rw [pow_succ]; omega
  have big : bigL σ m ≤ 8*(b+1) := by
    unfold bigL
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow total)
  have prec : kCnt σ m ≤ 4*bigL σ m :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1<2)).le
  have exponent : Nat.clog 2 (Nat.log 2 n+1) ≤ e :=
    Nat.clog_le_of_le_pow ((Nat.add_le_add_right (Nat.log_le_self 2 n) 1).trans nFit)
  have wf : w=128*b+66*e := by dsimp [w,b]; ring
  have extra : e+1 ≤ w := by omega
  change slotBits (kCnt σ m) n + 1 ≤ w ∧ 2*n < 2^w
  constructor
  · unfold slotBits
    omega
  · have nBelow : n < 2^e := nFit
    calc
      2*n < 2*2^e := Nat.mul_lt_mul_of_pos_left nBelow (by decide)
      _ = 2^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ 2^w := Nat.pow_le_pow_right (by decide) extra

end ExactPatternStream.CounterProof
end

/- Stage.TextLaneStackRate -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM SeedRow

private theorem lemma92TextLaneStackRate_height_le_record_end (σ m n : ℕ) (counts : ℕ→ℕ) (height : ℕ) :
    height≤ startBit (countRecordBits σ m n counts) height := by
  induction height with
  | zero => omega
  | succ j ih =>
    rw [startBit_succ]
    have pos : 0< countRecordBits σ m n counts j:=by simp only [countRecordBits,countPayloadBits];omega
    omega

theorem text_reset_word_bounds (k : ℕ) : ∃ W : ℕ, ∀ {σ w : ℕ} (P T : List (Fin σ))
    (seed : Seeds σ P.length),1≤ P.length → P.length≤ T.length → 3≤ T.length → σ≤ T.length^k →
    W*ell T.length≤ w → ∀ h,h≤ topIndex (seededBuild P T seed) →
    let counts:=trainedCounts (seededBuild P T seed)
    let bits:=trainedHeapBits σ P.length T.length (seededBuild P T seed) h
    2<2^w ∧ 2*h<2^w ∧ (∀ i< h,counts i<2^w) ∧ (∀ i< h,3*Nat.clog 2 (counts i+2)+1≤ w) ∧
      2*bits<2^w ∧ promotionHeapBase w σ P.length+bits/w+1<2^w := by
  obtain ⟨A,offsets⟩:=count_records_offsets_fit k
  let M:=max A (2048*(k+1))
  refine ⟨M+2,?_⟩
  intro σ w P T seed hm mn hn alphabet wide h live counts bits
  let n:=T.length
  let u:=M*ell n
  have epos:=MainProof.ell_pos n
  have uWide : u+2≤ w:=by change (M+2)*ell n≤ w at wide;rw [Nat.add_mul] at wide;dsimp [u];omega
  have spare : 4*(2^u)≤2^w:=by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) uWide
    rw [pow_add] at p;omega
  have whole : bits<2^u:=(offsets P T seed hn hm mn alphabet h live).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hp : h≤ bits:=lemma92TextLaneStackRate_height_le_record_end σ P.length n counts h
  have σpos : 1≤ σ:=lt_of_le_of_lt (Nat.zero_le _) (P[0]'hm).isLt
  have first:=(first_record_address_bounds (j:=0) hm mn hn σpos alphabet (Nat.zero_le _)
    (Nat.mul_le_mul_right (ell n) (le_max_right A (2048*(k+1))))).2.2.2.2.2.1
  change 512+68*bigL σ P.length+1<2^u at first
  have wide' : 2048*ell n≤ w:=
    (Nat.mul_le_mul_right _ (show 2048≤ M from (by omega : 2048≤2048*(k+1)).trans (le_max_right ..))).trans (by omega)
  have small (i : ℕ) (hi : i< h) : Nat.clog 2 (counts i+2)≤4*ell n:=
    trained_count_field_fits P T seed mn i (hi.trans_le live)
  refine ⟨by omega,by omega,?_,fun i hi=> by have q:=small i hi;omega,by omega,?_⟩
  · intro i hi
    have q:=small i hi
    have p:=(Nat.le_pow_clog (by decide : 1<2) (counts i+2)).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (counts i+2)≤ w by omega))
    omega
  · unfold promotionHeapBase recordsBaseAfterSeeds
    have a:=Nat.div_le_self (68*bigL σ P.length) (w/(2*hashQ (hashB σ P.length)))
    have b:=Nat.div_le_self bits w
    omega

end ExactPatternStream.ImplementationProof
end

/- Stage.EmittedLastChild -/
section
namespace ExactPatternStream.ImplementationProof
open CounterProof SoundProof CompletenessProof

theorem emitted_child_word_bounds {σ w exponent : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length) (hn : 3≤ T.length)
    (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) :
    let L := lvl (seededBuild P T seed) j
    let g := L.c+2
    let n := T.length
    levelBits σ P.length L.i≤ w ∧ hashB σ P.length≤ w ∧ slotBits (kCnt σ P.length) n+1≤ w ∧
    n<2^w ∧ 4*P.length<2^w ∧ 2*Nat.clog 2 g<2^w := by
  intro L g n
  have nonempty : 1≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have f0 := (MachineProof.seeded_label_word_fits exponent n P.length σ L.i hmn hn short nonempty alphabet).trans word
  have f1 := (MachineProof.seeded_label_word_fits exponent n P.length σ (j+1) hmn hn short nonempty alphabet).trans word
  have hash : hashB σ P.length≤ w := by simp [levelBits] at f1; omega
  have slot := (counter_slot_width_fit exponent n P.length σ hmn alphabet).1.trans word
  have size : L.P.length≤ P.length+1 := by
    simpa [L,seededBuild,rawStr] using (dimensions (seededF seed) (rawStr P) (rawStr T) j live.le).2.2
  have ar : g≤ n+1 := (adjacent (seededF seed) (rawStr P) (rawStr T) j live).span.trans
    (size.trans (Nat.succ_le_succ hmn))
  have low : Nat.clog 2 g≤ g := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have ep := MainProof.ell_pos n
  have four : 4*ell n≤ w := (Nat.mul_le_mul_right (ell n) (show 4≤2*(64*(exponent+1)+33) by omega)).trans word
  have cap : n+1≤2^ell n := MainProof.lt_pow_ell n
  have big : 4*(n+1)<2^w := by
    calc
      4*(n+1)≤4*2^ell n := Nat.mul_le_mul_left _ cap
      _ = 2^(ell n+2) := by rw [Nat.pow_add,Nat.mul_comm]
      _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨f0,hash,slot,by omega,by omega,by omega⟩

end ExactPatternStream.ImplementationProof
end

/- Stage.CountedChildArena -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem trained_payload_end (σ m n : ℕ) (B : List Level) (i h : ℕ) (inside : i< h) :
    trainedPayloadStart σ m n B i+countPayloadBits σ m n i (lvl B i).c≤ trainedHeapBits σ m n B h := by
  change _≤ startBit _ h
  apply le_trans _ (startBit_mono (countRecordBits σ m n (trainedCounts B)) inside)
  simp only [trainedPayloadStart,startBit_succ,countRecordBits,trainedCounts,Nat.add_assoc]
  rfl

end ExactPatternStream.ImplementationProof
end

/- Stage.ProjectionGroupPlacement -/
section
namespace ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof

theorem counted_group_placement (k registers : ℕ) :
    ∃ floor : ℕ, ∀ cw ≥ floor, ∀ {σ : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length),
      1 ≤ P.length → P.length ≤ T.length → T.length ≤ 2*P.length → 3 ≤ T.length → σ ≤ T.length^k →
      let B:=seededBuild P T seed
      let m:=P.length
      let n:=T.length
      let b:=hashB σ m
      let q:=hashQ b
      let w:=cw*ell n
      let len:=fun j=>(countHeader (lvl B j).c).length+countPayloadBits σ m n j (lvl B j).c
      ∀ height ≤ topIndex B, ∀ i < height, b < hashInputWidth σ m B i →
      let d:=hashRounds (hashInputWidth σ m B i) b
      let cap:=countHashBits σ m i (lvl B i).c
      let start:=startBit len i+(countHeader (lvl B i).c).length
      let endBit:=start+cap+cap
      4 ≤ b ∧ 4*q+2 ≤ w ∧ b ≤ w ∧ levelBits σ m i ≤ w ∧
      2*((lvl B i).c+2) < 2^w ∧ q*(2*d) ≤ cap ∧
      d*(4*q+2)+4*q+(d+1)*(4*q+2) ≤ cap ∧ endBit ≤ startBit len height ∧
      endBit < 2^w ∧ ∀ group, let base:=recordsBaseAfterSeeds registers (68*bigL σ m) group
        base+endBit/w+1 < 2^w := by
  obtain ⟨C,arena⟩:=uniform_record_arena_width k registers
  let A:=2*(64*(k+1)+33)
  refine ⟨max C A,?_⟩
  intro cw fit σ P T seed hm hmn small hn alpha B m n b q w len height live i ix long d cap start endBit
  let w₀:=C*ell n
  have fromC : w₀ ≤ w := Nat.mul_le_mul_right _ ((le_max_left C A).trans fit)
  have fromA : A*ell n ≤ w := Nat.mul_le_mul_right _ ((le_max_right C A).trans fit)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) fromC
  have sym : 1 ≤ σ := (Nat.zero_le _).trans_lt (P[0]'hm).isLt
  obtain ⟨stride,hashFits,_⟩:=projection_shared_width k n m σ hm sym hmn alpha
  have hLabel := (seeded_label_word_fits k n m σ i hmn hn small sym alpha).trans fromA
  have ordinary : 4 ≤ b := by
    have pos := (packed_widths sym hm).1
    change 1 ≤ 16*Nat.clog 2 (bigL σ m) at pos
    change 4 ≤ 16*Nat.clog 2 (bigL σ m)
    omega
  have liveI:=ix.trans_le live
  have dim:=(SoundProof.dimensions (seededF seed) (rawStr P) (rawStr T) i liveI.le).2.2
  have levelSize : (lvl B i).P.length ≤ m+1 := by simpa [B,m,seededBuild,rawStr] using dim
  have span := (SoundProof.adjacent (seededF seed) (rawStr P) (rawStr T) i liveI).span
  change (lvl B i).c+2 ≤ (lvl B i).P.length at span
  have capacity:=projection_workspace_fits sym hm B i long
  change d*(4*q+2)+4*q+(d+1)*(4*q+2) ≤ cap at capacity
  have seedCapacity : q*(2*d) ≤ cap := calc
    q*(2*d) = d*(2*q) := by ring
    _ ≤ d*(4*q+2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ cap := by omega
  have headerEnd : endBit ≤ startBit len (i+1) := by
    dsimp only [endBit,start,cap]
    rw [startBit_succ]
    dsimp only [len,countPayloadBits]
    omega
  have inside:=headerEnd.trans (startBit_mono len ix)
  obtain ⟨_,four,positive,_,records,_⟩:=arena P T seed hm hmn hn alpha
  change 4*m < 2^w₀ at four
  change 0 < w₀ at positive
  have signed : 2*((lvl B i).c+2) < 2^w := by
    have h:=span.trans levelSize
    exact (show 2*((lvl B i).c+2) ≤ 4*m by omega).trans_lt (four.trans_le pow)
  obtain ⟨end0,address⟩:=records height live
  change startBit len height < 2^w₀ at end0
  refine ⟨ordinary,stride.trans fromA,hashFits.trans fromA,hLabel,signed,seedCapacity,capacity,
    inside,(inside.trans_lt end0).trans_le pow,?_⟩
  intro group base
  have bound:=address group
  change base+(startBit len height+w₀-1)/w₀+1 < 2^w₀ at bound
  have div : endBit/w ≤ (startBit len height+w₀-1)/w₀ :=
    (Nat.div_le_div_left fromC positive).trans (Nat.div_le_div_right (by omega))
  exact (Nat.add_le_add_right (Nat.add_le_add_left div base) 1).trans_lt (bound.trans_le pow)

end ExactPatternStream.HashProof
end

/- Stage.CountedChildBounds -/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem counted_child_bounds (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, CountedChildBounds w σ P.length T.length i (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) := by
  obtain ⟨U,reset⟩:=text_reset_word_bounds k
  obtain ⟨V,place⟩:=counted_group_placement k 512
  obtain ⟨R,region⟩:=counted_projection_placement k 512 (by decide)
  let D:=2*(64*(k+1)+33)
  let E:=8*(64*(k+2)+2)
  refine ⟨U+V+R+D+E+2,?_⟩
  intro cw big σ P T s hm mn twice hn alphabet B w h ht i hi
  let L:=lvl B i
  let m:=P.length
  let n:=T.length
  let b:=hashB σ m
  let base:=promotionHeapBase w σ m
  let start:=trainedPayloadStart σ m n B i
  let bits:=trainedHeapBits σ m n B h
  let arena:=trainedParentArena w σ m n B h
  have live:=hi.trans_le ht
  have dim : L.i=i:=(dimensions (seededF s) (rawStr P) (rawStr T) i live.le).1
  have ep:=MainProof.ell_pos n
  have extra : D*ell n+2≤ w:=by
    have t:=Nat.mul_le_mul_right (ell n) (show D+2≤ cw by omega)
    rw [Nat.add_mul] at t;change D*ell n+2≤ cw*ell n;omega
  have raw:=emitted_child_word_bounds P T s hm mn twice hn alphabet (w:=D*ell n) (le_refl _) i live
  obtain ⟨_,_,slot,_,larger,_⟩:=raw
  obtain ⟨_,_,_,metaFits,endBits,addresses⟩:=reset P T s hm mn hn alphabet
    (Nat.mul_le_mul_right _ (show U≤ cw by omega)) h ht
  have alg : 1≤ σ:=(Nat.zero_le _).trans_lt (P[0]'hm).isLt
  have size : L.g≤ m+1:=by
    have lim:=(adjacent (seededF s) (rawStr P) (rawStr T) i live).span.trans
      (dimensions (seededF s) (rawStr P) (rawStr T) i live.le).2.2
    simpa [B,L,m,seededBuild,rawStr] using lim
  have bitsEnd:=trained_payload_end σ m n B i h hi
  change start+countPayloadBits σ m n i L.c≤ bits at bitsEnd
  change 2*bits<2^w at endBits
  change base+bits/w+1<2^w at addresses
  have safe : 512≤ base:=(Nat.le_add_right _ _).trans (Nat.le_succ _)
  have power := Nat.pow_le_pow_right (by decide : 0<2) (by omega : D*ell n≤ w)
  have wide : E*ell n≤ w:=Nat.mul_le_mul_right _ (by omega)
  have signed : 2*(L.c+2)<2^w:=by
    change L.c+2≤ m+1 at size
    change 4*m<2^(D*ell n) at larger
    omega
  refine ⟨safe,by omega,metaFits i hi,by omega,signed,(bitsEnd.trans_lt (show bits<2^w by omega)),
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right (c:=w) bitsEnd) base) 1).trans_lt addresses,?_⟩
  intro isLong
  have longMode : b< hashInputWidth σ m B i:=isLong
  obtain ⟨ordinary,stride,_,width,_,_,space,_,endFit,_⟩:=
    place cw (by omega) P T s hm mn twice hn alphabet h ht i hi longMode
  obtain ⟨_,_,_,prime,depth,apart,both,jobEnd,frameEnd,cap⟩:=
    region cw (by omega) P T s hm mn hn alphabet h ht i hi longMode
  obtain ⟨jobAddr,frameAddr,cells⟩:=cap (w/(2*hashQ b))
  have key:=SeedRow.promoted_count_room (n:=n) P T s hm mn hn alg alphabet wide live
  let d:=childProjectionDepth σ m i L.c
  let q:=hashQ b
  let size:=countHashBits σ m i L.c
  change d*(4*q+2)+4*q+(d+1)*(4*q+2)≤ size at space
  have fit : ChildProjectionFits w σ m i L.c base start:=
    ⟨alg,width,by change d*(4*q+2)+4*q≤ size;omega,key,endFit,
      ⟨apart,ordinary,stride,(by omega),prime,depth,jobEnd,jobAddr,frameEnd,frameAddr⟩⟩
  refine ⟨fit,both,?_⟩
  have regionIn : Finset.range 512∪guardedRecordArea base bits w⊆arena:=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
  apply Finset.union_subset ((Finset.range_mono (by decide : 60≤512)).trans (Finset.subset_union_left.trans Finset.subset_union_left))
  exact cells.trans regionIn

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM HashProof CounterProof SoundProof CompletenessProof OnlineReport

theorem solution (k : ℕ) : ∃ W : ℕ, ∀ cw≥ W, ∀ {σ : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length),
    1≤ P.length → P.length≤ T.length → T.length≤2*P.length → 3≤ T.length → σ≤ T.length^k →
    let B:=seededBuild P T s
    let w:=cw*ell T.length
    ∀ h≤ topIndex B, ∀ i< h, CountedChildBounds w σ P.length T.length i (promotionHeapBase w σ P.length)
      (trainedPayloadStart σ P.length T.length B i) (lvl B i) (trainedParentArena w σ P.length T.length B h) :=
  @ExactPatternStream.ImplementationProof.counted_child_bounds k
