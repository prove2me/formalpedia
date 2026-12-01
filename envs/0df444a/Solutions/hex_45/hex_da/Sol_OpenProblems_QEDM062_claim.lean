-- Prove2me | solution 1 for OpenProblems.QEDM062.claim
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T04:41:05.718839+00:00
-- url     : https://prove2.me/submissions/48c09e17-b4e8-4b56-90b6-6f9393815089

import Definitions.hex_75.hex_e1.Def_QED_M062

namespace OpenProblems.QEDM062

lemma near_nb_iff : ∀ l : List (Fin 4), NonBacktracking l ↔ l.IsChain (· ≠ ·)
  | [] => by simp [NonBacktracking]
  | [_] => by simp [NonBacktracking]
  | a::b::l => by simp only [NonBacktracking,List.isChain_cons_cons,near_nb_iff (b::l)]

def nearNext (i : Fin 3) (b : Bool) : Fin 3 :=
  if b then i+1 else i+2

lemma near_next_ne (i : Fin 3) (b : Bool) : nearNext i b ≠ i := by
  fin_cases i <;> cases b <;> decide

lemma near_next_inj (i : Fin 3) : Function.Injective (nearNext i) := by
  fin_cases i <;> decide

def nearWalk (i : Fin 3) : List Bool → List (Fin 4)
  | [] => [i.castSucc]
  | b::w => i.castSucc :: nearWalk (nearNext i b) w

@[simp] lemma near_walk_head (i : Fin 3) (w : List Bool) :
    (nearWalk i w).head? = some i.castSucc := by
  cases w <;> rfl

@[simp] lemma near_walk_length (i : Fin 3) (w : List Bool) :
    (nearWalk i w).length = w.length+1 := by
  induction w generalizing i with
  | nil => rfl
  | cons b l ih => simp [nearWalk,ih]

lemma near_walk_nb (i : Fin 3) (w : List Bool) : NonBacktracking (nearWalk i w) := by
  rw [near_nb_iff]
  induction w generalizing i with
  | nil => simp [nearWalk]
  | cons b l ih =>
    rw [nearWalk,List.isChain_cons]
    refine ⟨?_,ih _⟩
    intro j hj
    rw [near_walk_head,Option.mem_some_iff] at hj
    subst j
    intro he
    exact near_next_ne i b (Fin.castSucc_injective _ he).symm

lemma near_walk_lt (i : Fin 3) (w : List Bool) : ∀ j ∈ nearWalk i w, j.val < 3 := by
  induction w generalizing i with
  | nil => simpa [nearWalk] using i.isLt
  | cons b l ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact i.isLt
    · exact ih _ j hj

lemma near_walk_inj (i : Fin 3) : Function.Injective (nearWalk i) := by
  intro u
  induction u generalizing i with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b bs =>
      have hh := congrArg List.length h
      simp only [near_walk_length,List.length_nil,List.length_cons] at hh
      omega
  | cons b bs ih =>
    intro v h
    cases v with
    | nil =>
      have hh := congrArg List.length h
      simp only [near_walk_length,List.length_nil,List.length_cons] at hh
      omega
    | cons c cs =>
      have htl : nearWalk (nearNext i b) bs = nearWalk (nearNext i c) cs :=
        (List.cons.inj h).2
      have hh := congrArg List.head? htl
      simp only [near_walk_head,Option.some.injEq] at hh
      have hbc : b = c := near_next_inj i (Fin.castSucc_injective _ hh)
      subst c
      rw [ih _ htl]

def nearAct {X : Type*} (r : Fin 4 → X → X) : List (Fin 4) → X → X
  | [] => id
  | a::l => r a ∘ nearAct r l

lemma nearAct_append {X : Type*} (r : Fin 4 → X → X) (u v : List (Fin 4)) :
    nearAct r (u++v) = nearAct r u ∘ nearAct r v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,nearAct,ih,Function.comp_assoc]

lemma nearAct_reverse_cancel {X : Type*} (r : Fin 4 → X → X)
    (inv : ∀ i : Fin 4, Function.Involutive (r i)) (w : List (Fin 4)) (x : X) :
    nearAct r w.reverse (nearAct r w x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons,nearAct_append,nearAct,Function.comp_apply,id_eq]
    rw [inv i _]
    exact ih

lemma near_short_word {X : Type*} (r : Fin 4 → X → X)
    (inv : ∀ i : Fin 4, Function.Involutive (r i))
    (u v : List (Fin 4)) (hu : NonBacktracking u) (hv : NonBacktracking v)
    (hlen : u.length = v.length) (hne : u ≠ v)
    (hual : ∀ i ∈ u, i.val < 3) (hval : ∀ i ∈ v, i.val < 3) :
    ∃ w : List (Fin 4), NonBacktracking w ∧ 1 ≤ w.length ∧
      w.length ≤ u.length+v.length ∧ (∀ i ∈ w, i.val < 3) ∧
      nearAct r w = nearAct r u.reverse ∘ nearAct r v := by
  induction u generalizing v with
  | nil => have he : v = [] := List.length_eq_zero_iff.mp hlen.symm; exact (hne he.symm).elim
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      by_cases h : a = b
      · subst b
        have huc : u.IsChain (· ≠ ·) := (List.isChain_cons.mp ((near_nb_iff _).mp hu)).2
        have hvc : v.IsChain (· ≠ ·) := (List.isChain_cons.mp ((near_nb_iff _).mp hv)).2
        obtain ⟨w,hw,hn,hl,hal,heq⟩ := ih v ((near_nb_iff _).mpr huc)
          ((near_nb_iff _).mpr hvc) (by simpa using hlen)
          (fun he => hne (congrArg (List.cons a) he))
          (fun i hi => hual i (List.mem_cons_of_mem _ hi))
          (fun i hi => hval i (List.mem_cons_of_mem _ hi))
        refine ⟨w,hw,hn,by simpa using hl.trans (by omega),hal,?_⟩
        funext x
        rw [heq,List.reverse_cons,nearAct_append]
        simp only [nearAct,Function.comp_apply,id_eq]
        rw [inv a _]
      · have hb : ((a::u).reverse).IsChain (· ≠ ·) :=
          List.isChain_reverse.mpr (((near_nb_iff _).mp hu).imp fun _ _ h' => h'.symm)
        refine ⟨(a::u).reverse++(b::v),?_,by simp; omega,by simp; omega,?_,nearAct_append r _ _⟩
        · rw [near_nb_iff,List.reverse_cons, List.append_assoc]
          exact List.isChain_append_cons_cons.mpr
            ⟨by simpa [List.reverse_cons] using hb, h, (near_nb_iff _).mp hv⟩
        · intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact hual i (List.mem_reverse.mp hi)
          · exact hval i hi

end OpenProblems.QEDM062

namespace OpenProblems.QEDM062

open scoped Quaternion

noncomputable section

def nearCoord (q : ℍ) (i : Fin 4) : ℝ := Quaternion.equivTuple ℝ q i

lemma near_coord_sq_sum (q : ℍ) : (∑ i : Fin 4, nearCoord q i ^ 2) = ‖q‖^2 := by
  have hh := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def'] at hh
  simp [nearCoord,Fin.sum_univ_succ]
  nlinarith

lemma near_coord_abs (q : ℍ) (i : Fin 4) : |nearCoord q i| ≤ ‖q‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [← near_coord_sq_sum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (nearCoord q j)) (Finset.mem_univ i)

lemma near_coord_sub (p q : ℍ) (i : Fin 4) :
    nearCoord (p-q) i = nearCoord p i - nearCoord q i := by
  fin_cases i <;> rfl

lemma near_pivot_exists (q : ℍ) (hq : ‖q‖=1) :
    ∃ i : Fin 4, (1/2:ℝ) ≤ |nearCoord q i| := by
  by_contra! h
  have hb (i : Fin 4) : nearCoord q i ^ 2 < 1/4 := by
    have hh := h i
    have hp := mul_pos (sub_pos.mpr hh) (show 0 < (1/2:ℝ)+|nearCoord q i| by positivity)
    nlinarith [sq_abs (nearCoord q i)]
  have he := near_coord_sq_sum q
  rw [hq] at he
  have hfour : (∑ i : Fin 4, nearCoord q i ^ 2) =
      nearCoord q 0 ^ 2 + nearCoord q 1 ^ 2 + nearCoord q 2 ^ 2 + nearCoord q 3 ^ 2 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hfour,one_pow] at he
  nlinarith [hb 0,hb 1,hb 2,hb 3]

def nearPivot (q : ℍ) (hq : ‖q‖=1) : Fin 4 :=
  Classical.choose (near_pivot_exists q hq)

lemma near_pivot_spec (q : ℍ) (hq : ‖q‖=1) :
    (1/2:ℝ) ≤ |nearCoord q (nearPivot q hq)| :=
  Classical.choose_spec (near_pivot_exists q hq)

def nearBin (m : ℕ) (x : ℝ) (hx : |x| ≤ 1) : Fin (2*m+1) :=
  ⟨⌊(m:ℝ)*(x+1)⌋₊, by
    have hu : (m:ℝ)*(x+1) ≤ (2*m:ℕ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (by positivity : 0 ≤ (m:ℝ))]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le hu)⟩

lemma near_bin_bound (m : ℕ) (hm : 0 < m) (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : nearBin m x hx = nearBin m y hy) : |x-y| ≤ 1/(m:ℝ) := by
  have hh := congrArg Fin.val h
  change ⌊(m:ℝ)*(x+1)⌋₊ = ⌊(m:ℝ)*(y+1)⌋₊ at hh
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hx₀ : 0 ≤ (m:ℝ)*(x+1) := mul_nonneg hp.le (by linarith [(abs_le.mp hx).1])
  have hy₀ : 0 ≤ (m:ℝ)*(y+1) := mul_nonneg hp.le (by linarith [(abs_le.mp hy).1])
  have hxl := Nat.floor_le hx₀
  have hyl := Nat.floor_le hy₀
  have hxu := Nat.lt_floor_add_one ((m:ℝ)*(x+1))
  have hyu := Nat.lt_floor_add_one ((m:ℝ)*(y+1))
  rw [hh] at hxl hxu
  apply abs_le.mpr
  constructor
  · have hd : y-x ≤ 1/(m:ℝ) := (le_div_iff₀ hp).mpr (by nlinarith)
    linarith
  · exact (le_div_iff₀ hp).mpr (by nlinarith)

abbrev NearGrid (m : ℕ) := Fin 4 × Bool × (Fin 3 → Fin (2*m+1))

def nearCell (m : ℕ) (q : ℍ) (hq : ‖q‖=1) : NearGrid m :=
  let i := nearPivot q hq
  (i,decide (0 ≤ nearCoord q i),
    fun j => nearBin m (nearCoord q (i.succAbove j))
      ((near_coord_abs q _).trans_eq hq))

lemma near_pivot_diff (p q : ℍ) (hp : ‖p‖=1) (hq : ‖q‖=1) (i : Fin 4)
    (ha : (1/2:ℝ) ≤ |nearCoord p i|) (hb : (1/2:ℝ) ≤ |nearCoord q i|)
    (hsg : (0 ≤ nearCoord p i ↔ 0 ≤ nearCoord q i)) {e : ℝ} (he : 0 ≤ e)
    (hd : ∀ j : Fin 4, j ≠ i → |nearCoord p j-nearCoord q j| ≤ e) :
    |nearCoord p i-nearCoord q i| ≤ 6*e := by
  classical
  have hcap (j : Fin 4) (hj : j ≠ i) :
      |nearCoord p j^2-nearCoord q j^2| ≤ 2*e := by
    rw [show nearCoord p j^2-nearCoord q j^2 =
      (nearCoord p j-nearCoord q j)*(nearCoord p j+nearCoord q j) by ring,abs_mul]
    have hs := (abs_add_le (nearCoord p j) (nearCoord q j)).trans
      (add_le_add ((near_coord_abs p j).trans_eq hp) ((near_coord_abs q j).trans_eq hq))
    calc
      _ ≤ e*(1+1) := mul_le_mul (hd j hj) hs (abs_nonneg _) he
      _ = 2*e := by ring
  have hsumP := Finset.sum_erase_add (s:=Finset.univ) (fun j => nearCoord p j^2) (Finset.mem_univ i)
  have hsumQ := Finset.sum_erase_add (s:=Finset.univ) (fun j => nearCoord q j^2) (Finset.mem_univ i)
  rw [near_coord_sq_sum,hp,one_pow] at hsumP
  rw [near_coord_sq_sum,hq,one_pow] at hsumQ
  have hsum : (∑ j ∈ Finset.univ.erase i, (nearCoord p j^2-nearCoord q j^2)) =
      nearCoord q i^2-nearCoord p i^2 := by rw [Finset.sum_sub_distrib]; linarith
  have hsq : |nearCoord p i^2-nearCoord q i^2| ≤ 6*e := by
    rw [abs_sub_comm,← hsum]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, |nearCoord p j^2-nearCoord q j^2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 2*e := Finset.sum_le_sum
        (fun j hj => hcap j (Finset.mem_erase.mp hj).1)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        norm_num
        ring
  have happ : |nearCoord p i+nearCoord q i| = |nearCoord p i|+|nearCoord q i| := by
    by_cases hn : 0 ≤ nearCoord p i
    · have hq₀ := hsg.mp hn
      simp only [abs_of_nonneg hn,abs_of_nonneg hq₀,abs_of_nonneg (add_nonneg hn hq₀)]
    · have hm := le_of_not_ge hn
      have hq₀ := le_of_not_ge (fun h => hn (hsg.mpr h))
      simp only [abs_of_nonpos hm,abs_of_nonpos hq₀,abs_of_nonpos (add_nonpos hm hq₀),neg_add_rev]
      ring
  rw [show nearCoord p i^2-nearCoord q i^2 =
    (nearCoord p i-nearCoord q i)*(nearCoord p i+nearCoord q i) by ring,abs_mul] at hsq
  have hs : (1:ℝ) ≤ |nearCoord p i+nearCoord q i| := by rw [happ]; linarith
  exact (le_mul_of_one_le_right (abs_nonneg _) hs).trans hsq

lemma near_cell_bound (m : ℕ) (hm : 0 < m) (p q : ℍ) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (h : nearCell m p hp = nearCell m q hq) : ‖p-q‖ ≤ 12/(m:ℝ) := by
  let i := nearPivot p hp
  have hi : nearPivot q hq = i := (congrArg Prod.fst h).symm
  have hs : (0 ≤ nearCoord p i ↔ 0 ≤ nearCoord q i) := by
    have he := congrArg (fun x : NearGrid m => x.2.1) h
    change decide (0 ≤ nearCoord p i) = decide (0 ≤ nearCoord q (nearPivot q hq)) at he
    rw [hi] at he
    exact decide_eq_decide.mp he
  have key (j : Fin 4) (hj : j ≠ i) : |nearCoord p j-nearCoord q j| ≤ 1/(m:ℝ) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
    have hbin := congrArg Fin.val (congrFun (congrArg (fun x : NearGrid m => x.2.2) h) j)
    change ⌊(m:ℝ)*(nearCoord p (i.succAbove j)+1)⌋₊ =
      ⌊(m:ℝ)*(nearCoord q ((nearPivot q hq).succAbove j)+1)⌋₊ at hbin
    rw [hi] at hbin
    exact near_bin_bound m hm _ _ ((near_coord_abs p _).trans_eq hp)
      ((near_coord_abs q _).trans_eq hq) (Fin.ext hbin)
  have ha := near_pivot_spec p hp
  have hb := near_pivot_spec q hq
  rw [hi] at hb
  have H := near_pivot_diff p q hp hq i ha hb hs (by positivity) key
  have hdiv : 0 ≤ (1:ℝ)/(m:ℝ) := by positivity
  have hL (j : Fin 4) : |nearCoord (p-q) j| ≤ 6*(1/(m:ℝ)) := by
    rw [near_coord_sub]
    by_cases hj : j=i
    · simpa only [hj] using H
    · exact (key j hj).trans (by linarith)
  have hS (j : Fin 4) : nearCoord (p-q) j ^ 2 ≤ (6*(1/(m:ℝ)))^2 := by
    have hh := hL j
    have hProd := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 6*(1/(m:ℝ))+|nearCoord (p-q) j| by positivity)
    nlinarith [sq_abs (nearCoord (p-q) j)]
  have hf : ‖p-q‖^2 ≤ (12/(m:ℝ))^2 := by
    rw [← near_coord_sq_sum]
    calc
      _ ≤ ∑ _j : Fin 4, (6*(1/(m:ℝ)))^2 := Finset.sum_le_sum (fun j _ => hS j)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  rw [← abs_of_nonneg (norm_nonneg (p-q))]
  exact abs_le_of_sq_le_sq hf (by positivity)

end
end OpenProblems.QEDM062

namespace OpenProblems.QEDM062

open scoped Quaternion

noncomputable section

abbrev NearR3 := Fin 3 → ℝ

def nearAlpha : ℝ := (Real.sqrt 3)⁻¹

lemma near_alpha_sq : nearAlpha^2 = (1:ℝ)/3 := by
  unfold nearAlpha
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

def nearUnit (i : Fin 4) : ℍ :=
  ⟨0,nearAlpha*P0 i 0,nearAlpha*P0 i 1,nearAlpha*P0 i 2⟩

lemma near_unit_norm (i : Fin 4) : ‖nearUnit i‖ = 1 := by
  have hh := Quaternion.normSq_eq_norm_mul_self (nearUnit i)
  have he : Quaternion.normSq (nearUnit i) = 1 := by
    rw [Quaternion.normSq_def']
    fin_cases i <;> norm_num [nearUnit,P0,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,
      mul_pow,near_alpha_sq] <;> nlinarith [near_alpha_sq]
  rw [he] at hh
  nlinarith [norm_nonneg (nearUnit i),sq_nonneg (‖nearUnit i‖-1)]

lemma near_star_unit (i : Fin 4) : star (nearUnit i) = -nearUnit i := by
  ext
  · rw [Quaternion.re_star,Quaternion.re_neg]
    change (0:ℝ) = -0
    norm_num
  all_goals rfl

def nearR (i : Fin 4) : ℍ →ₗ[ℝ] ℍ where
  toFun x := nearUnit i*x*nearUnit i
  map_add' x y := by simp [mul_add,add_mul]
  map_smul' a x := by simp [mul_smul_comm,smul_mul_assoc]

@[simp] lemma nearR_apply (i : Fin 4) (x : ℍ) :
    nearR i x = nearUnit i*x*nearUnit i := rfl

lemma nearR_involutive (i : Fin 4) : Function.Involutive (nearR i) := by
  have h : nearUnit i*star (nearUnit i) = 1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,near_unit_norm]
    norm_num
  have hs : nearUnit i*nearUnit i = -1 := by
    rw [near_star_unit,mul_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  intro x
  simp only [nearR_apply]
  calc
    nearUnit i*(nearUnit i*x*nearUnit i)*nearUnit i =
        (nearUnit i*nearUnit i)*x*(nearUnit i*nearUnit i) := by simp only [mul_assoc]
    _ = x := by simp [hs]

lemma nearR_norm (i : Fin 4) (x : ℍ) : ‖nearR i x‖ = ‖x‖ := by
  simp [nearR_apply,norm_mul,near_unit_norm]

def nearLinAct : List (Fin 4) → ℍ →ₗ[ℝ] ℍ
  | [] => LinearMap.id
  | a::w => (nearR a).comp (nearLinAct w)

lemma nearLinAct_eq (w : List (Fin 4)) :
    ⇑(nearLinAct w) = nearAct (fun i => nearR i) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [nearLinAct,LinearMap.coe_comp,nearAct,ih]

lemma nearAct_norm (w : List (Fin 4)) (x : ℍ) :
    ‖nearAct (fun i => nearR i) w x‖ = ‖x‖ := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa only [nearAct,Function.comp_apply,nearR_norm] using ih

def nearProd (w : List (Fin 4)) : ℍ := (w.map nearUnit).prod

lemma nearProd_norm (w : List (Fin 4)) : ‖nearProd w‖ = 1 := by
  induction w with
  | nil => simp [nearProd]
  | cons a w ih =>
    change ‖nearUnit a*nearProd w‖ = 1
    rw [norm_mul,near_unit_norm,ih,mul_one]

lemma nearAct_quat (w : List (Fin 4)) (x : ℍ) :
    nearAct (fun i => nearR i) w x = (-1:ℍ)^w.length * (nearProd w*x*star (nearProd w)) := by
  induction w with
  | nil => simp [nearAct,nearProd]
  | cons a w ih =>
    change nearUnit a*(nearAct (fun i => nearR i) w x)*nearUnit a =
      (-1:ℍ)^(w.length+1) * ((nearUnit a*nearProd w)*x*star (nearUnit a*nearProd w))
    rw [ih,pow_succ',star_mul,near_star_unit]
    rcases (Nat.even_or_odd w.length) with h | h
    · simp [h.neg_one_pow, mul_assoc]
    · simp [h.neg_one_pow, mul_assoc]

lemma nearAct_pair_bound (u v : List (Fin 4)) (hlen : u.length = v.length) (x : ℍ) :
    ‖nearAct (fun i => nearR i) u x - nearAct (fun i => nearR i) v x‖ ≤
      2*‖nearProd u-nearProd v‖*‖x‖ := by
  rw [nearAct_quat,nearAct_quat,← hlen,← mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  let a := nearProd u
  let b := nearProd v
  change ‖a*x*star a-b*x*star b‖ ≤ 2*‖a-b‖*‖x‖
  rw [show a*x*star a-b*x*star b=(a-b)*x*star a+b*x*(star a-star b) by
    simp only [sub_mul,mul_sub]; abel]
  calc
    _ ≤ ‖(a-b)*x*star a‖+‖b*x*(star a-star b)‖ := norm_add_le _ _
    _ = _ := by
      have ha : ‖a‖=1 := nearProd_norm u
      have hb : ‖b‖=1 := nearProd_norm v
      rw [← star_sub]
      simp only [norm_mul,Quaternion.norm_star,ha,hb,one_mul,mul_one]
      ring

def nearEncode : NearR3 →ₗ[ℝ] ℍ where
  toFun z := ⟨0,z 0,z 1,z 2⟩
  map_add' x y := by ext <;> first | rfl | change (0:ℝ) = 0+0; norm_num
  map_smul' a x := by ext <;> first | rfl | change (0:ℝ) = a*0; ring

@[simp] lemma nearEncode_apply (z : NearR3) : nearEncode z = ⟨0,z 0,z 1,z 2⟩ := rfl

lemma near_encode_le_norm (z : NearR3) : ‖z‖ ≤ ‖nearEncode z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h := Quaternion.normSq_eq_norm_mul_self (nearEncode z)
  rw [Quaternion.normSq_def'] at h
  change (0:ℝ)^2+z 0^2+z 1^2+z 2^2 = ‖nearEncode z‖*‖nearEncode z‖ at h
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  fin_cases i
  · change z 0^2 ≤ ‖nearEncode z‖^2
    nlinarith [sq_nonneg (z 1),sq_nonneg (z 2)]
  · change z 1^2 ≤ ‖nearEncode z‖^2
    nlinarith [sq_nonneg (z 0),sq_nonneg (z 2)]
  · change z 2^2 ≤ ‖nearEncode z‖^2
    nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]

def nearAnchor : NearR3 := P0 3
def nearRelative (z : NearR3) : ℍ := nearEncode (z-nearAnchor)

lemma near_p0_total : (∑ j : Fin 4,P0 j) = 0 := by
  funext k
  fin_cases k <;> norm_num [Fin.sum_univ_succ,P0]

lemma near_p0_erase (i : Fin 4) : (∑ j ∈ Finset.univ.erase i,P0 j) = -P0 i := by
  have hs := Finset.sum_erase_add (s:=Finset.univ) P0 (Finset.mem_univ i)
  rw [near_p0_total] at hs
  exact eq_neg_of_add_eq_zero_left hs

lemma near_relative_reflect_same (P : Fin 4 → NearR3) (i : Fin 4) :
    nearRelative (reflectStep P i i) =
      (2/3:ℝ) • (∑ j ∈ Finset.univ.erase i,nearRelative (P j)) - nearRelative (P i) := by
  rw [reflectStep,Function.update_self]
  simp only [nearRelative,map_sub,map_smul,map_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  module


lemma nearSandwich_pure (q x : ℍ) (hq : q.re = 0) (hx : x.re = 0) :
    q*x*q =
      ⟨0,
        (q.imI^2+q.imJ^2+q.imK^2)*x.imI -
          2*(q.imI*x.imI+q.imJ*x.imJ+q.imK*x.imK)*q.imI,
        (q.imI^2+q.imJ^2+q.imK^2)*x.imJ -
          2*(q.imI*x.imI+q.imJ*x.imJ+q.imK*x.imK)*q.imJ,
        (q.imI^2+q.imJ^2+q.imK^2)*x.imK -
          2*(q.imI*x.imI+q.imJ*x.imJ+q.imK*x.imK)*q.imK⟩ := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,
      Quaternion.imK_mul,hq,hx] <;> ring

lemma near_base_reflect (i j : Fin 4) (hi : i.val < 3) :
    nearRelative (reflectStep P0 i j) = nearR i (nearRelative (P0 j)) := by
  by_cases he : j=i
  · subst j
    rw [reflectStep,Function.update_self,near_p0_erase,nearR_apply,
      nearSandwich_pure (nearUnit i) (nearRelative (P0 i)) rfl rfl]
    have ha := near_alpha_sq
    fin_cases i <;> norm_num at hi
    all_goals
      apply Quaternion.ext <;>
        norm_num [nearR_apply,nearUnit,nearRelative,nearEncode_apply,nearAnchor,P0,Matrix.cons_val_two,Matrix.cons_val_three,
          Matrix.vecHead,Matrix.vecTail,Pi.sub_apply,
          Pi.smul_apply,Pi.neg_apply,smul_eq_mul,Quaternion.re_mul,Quaternion.imI_mul,
          Quaternion.imJ_mul,Quaternion.imK_mul] <;> nlinarith
  · rw [reflectStep,Function.update_of_ne he,nearR_apply,
      nearSandwich_pure (nearUnit i) (nearRelative (P0 j)) rfl rfl]
    have ha := near_alpha_sq
    fin_cases i <;> norm_num at hi
    all_goals
      fin_cases j <;> try contradiction
      all_goals
        first
        | exact (he rfl).elim
        | apply Quaternion.ext <;>
            norm_num [nearR_apply,nearUnit,nearRelative,nearEncode_apply,nearAnchor,P0,Matrix.cons_val_two,Matrix.cons_val_three,
          Matrix.vecHead,Matrix.vecTail,Pi.sub_apply,
              Quaternion.re_mul,Quaternion.imI_mul,
              Quaternion.imJ_mul,Quaternion.imK_mul] <;> nlinarith

lemma near_pose_step (P : Fin 4 → NearR3) (L : ℍ →ₗ[ℝ] ℍ)
    (hpose : ∀ j, nearRelative (P j) = L (nearRelative (P0 j))) (i j : Fin 4) :
    nearRelative (reflectStep P i j) = L (nearRelative (reflectStep P0 i j)) := by
  by_cases h : j=i
  · subst j
    simp only [near_relative_reflect_same,hpose,map_sub,map_smul,map_sum]
  · simpa only [reflectStep,Function.update_of_ne h] using hpose j

lemma near_chain_coordinate (w : List (Fin 4)) (hw : ∀ i ∈ w, i.val < 3) (j : Fin 4) :
    nearRelative (chainEnd w j) = nearAct (fun i => nearR i) w (nearRelative (P0 j)) := by
  induction w using List.reverseRecOn generalizing j with
  | nil => rfl
  | append_singleton w a ih =>
    have h : ∀ i ∈ w, i.val < 3 := fun i hi => hw i (List.mem_append_left _ hi)
    have ha : a.val < 3 := hw a (List.mem_append_right _ (List.mem_singleton_self a))
    have hwj (j : Fin 4) : nearRelative (chainEnd w j) = nearLinAct w (nearRelative (P0 j)) := by
      change _ = (⇑(nearLinAct w)) _
      rw [nearLinAct_eq]
      exact ih h j
    have hend : chainEnd (w++[a]) = reflectStep (chainEnd w) a := by
      simp [chainEnd,List.foldl_append]
    rw [hend,near_pose_step _ _ hwj,near_base_reflect a j ha,nearAct_append]
    simp only [nearAct,Function.comp_apply,id_eq,← nearLinAct_eq w]

end
end OpenProblems.QEDM062

namespace OpenProblems.QEDM062

open scoped Quaternion

noncomputable section

private lemma near_factor_growth (k : ℕ) :
    (27+5*k)*27^k ≤ 27*32^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ 27,pow_succ 32]
    calc
      _ = ((27+5*(k+1))*27)*27^k := by ring
      _ ≤ ((27+5*k)*32)*27^k := Nat.mul_le_mul_right _ (by omega)
      _ = ((27+5*k)*27^k)*32 := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right 32 ih

private lemma near_cardinality (k : ℕ) (hk : 5000 ≤ k) :
    Fintype.card (NearGrid (3^k)) < Fintype.card (Fin (5*k-1) → Bool) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hp : (0:ℕ) < 27^k := by positivity
  have hh : 432*27^k < 32^k := by
    have H := near_factor_growth k
    have hh := Nat.mul_lt_mul_of_pos_right (show 27*432 < 27+5*k by omega) hp
    have he : 27*(432*27^k) < 27*32^k := by
      exact (by simpa only [Nat.mul_assoc] using hh.trans_le H)
    exact Nat.lt_of_mul_lt_mul_left he
  have hpow : 2*2^(5*k-1) = 32^k := by
    rw [←pow_succ',show 5*k-1+1=5*k by omega,pow_mul]
    norm_num
  have hcube : 4*2*(2*3^k+1)^3 ≤ 216*27^k := by
    calc
      _ ≤ 4*2*(3*(3^k))^3 := by
        have h : 0 < 3^k := by positivity
        gcongr
        omega
      _ = _ := by
        rw [mul_pow,←pow_mul, Nat.mul_comm k 3,pow_mul]
        norm_num
        ring
  have hres : 2*(4*2*(2*3^k+1)^3) < 2*2^(5*k-1) := by
    rw [hpow]
    have hn := Nat.mul_le_mul_left 2 hcube
    exact hn.trans_lt (by simpa only [←Nat.mul_assoc] using hh)
  simp only [Nat.mul_assoc] at hres ⊢
  omega

private def nearBinaryWord (k : ℕ) (b : Fin (5*k-1) → Bool) : List (Fin 4) :=
  nearWalk 0 (List.ofFn b)

private lemma near_relative_vertex_norm (j : Fin 4) : ‖nearRelative (P0 j)‖ ≤ 4 := by
  have h := Quaternion.normSq_eq_norm_mul_self (nearRelative (P0 j))
  have hs : Quaternion.normSq (nearRelative (P0 j)) ≤ 16 := by
    rw [Quaternion.normSq_def']
    fin_cases j <;> norm_num [nearRelative,nearEncode_apply,nearAnchor,P0,Pi.sub_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  by_contra! hh
  have hp := mul_pos (sub_pos.mpr hh) (show 0 < ‖nearRelative (P0 j)‖+4 by positivity)
  nlinarith

private lemma near_match_bound (u v w : List (Fin 4)) (hlen : u.length=v.length)
    (hw : ∀ i ∈ w,i.val<3)
    (hAct : nearAct (fun i => nearR i) w =
      nearAct (fun i => nearR i) u.reverse ∘ nearAct (fun i => nearR i) v) :
    matchDist (chainEnd w) P0 ≤ 8*‖nearProd u-nearProd v‖ := by
  unfold matchDist
  apply ciInf_le_of_le (Set.finite_range _).bddBelow (Equiv.refl _)
  apply ciSup_le
  intro j
  change dist (chainEnd w j) (P0 j) ≤ _
  rw [dist_eq_norm]
  apply (near_encode_le_norm _).trans
  have H : nearEncode (chainEnd w j-P0 j) =
      nearRelative (chainEnd w j)-nearRelative (P0 j) := by
    simp only [nearRelative,map_sub]
    abel
  rw [H,near_chain_coordinate w hw,hAct,Function.comp_apply]
  let x := nearRelative (P0 j)
  change ‖nearAct (fun i => nearR i) u.reverse (nearAct (fun i => nearR i) v x)-x‖ ≤ _
  have hx := nearAct_reverse_cancel (fun i => nearR i) nearR_involutive u x
  have he :
      nearAct (fun i => nearR i) u.reverse (nearAct (fun i => nearR i) v x) - x =
      nearAct (fun i => nearR i) u.reverse
        (nearAct (fun i => nearR i) v x-nearAct (fun i => nearR i) u x) := by
    rw [← nearLinAct_eq u.reverse,map_sub,nearLinAct_eq u.reverse,hx]
  rw [he,nearAct_norm]
  calc
    _ ≤ 2*‖nearProd v-nearProd u‖*‖x‖ := nearAct_pair_bound v u hlen.symm x
    _ ≤ 8*‖nearProd u-nearProd v‖ := by
      rw [norm_sub_rev (nearProd v) (nearProd u)]
      have hp := mul_le_mul_of_nonneg_left (near_relative_vertex_norm j)
        (show 0 ≤ 2*‖nearProd u-nearProd v‖ by positivity)
      nlinarith

private lemma near_quaternion_pair (k : ℕ) (hk : 5000 ≤ k) :
    ∃ w : List (Fin 4), NonBacktracking w ∧ 1 ≤ w.length ∧ w.length ≤ 10*k ∧
      matchDist (chainEnd w) P0 ≤ 96/(3:ℝ)^k := by
  let m := (3:ℕ)^k
  let enc (b : Fin (5*k-1) → Bool) : NearGrid m :=
    nearCell m (nearProd (nearBinaryWord k b)) (nearProd_norm _)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt enc (near_cardinality k hk)
  let u := nearBinaryWord k a
  let v := nearBinaryWord k b
  have hlen (c : Fin (5*k-1) → Bool) : (nearBinaryWord k c).length = 5*k := by
    simp [nearBinaryWord]
    omega
  have hu : NonBacktracking u := near_walk_nb _ _
  have hv : NonBacktracking v := near_walk_nb _ _
  have hne : u ≠ v := by
    intro huv
    exact hab (List.ofFn_injective (near_walk_inj _ huv))
  have hl : u.length = v.length := (hlen a).trans (hlen b).symm
  obtain ⟨w,hw,hne',hwlen,hal,hAct⟩ := near_short_word (fun i => nearR i)
    nearR_involutive u v hu hv hl hne (near_walk_lt _ _) (near_walk_lt _ _)
  have hlo : w.length ≤ 10*k := by
    change w.length ≤ u.length+v.length at hwlen
    have ha : u.length = 5*k := hlen a
    have hb : v.length = 5*k := hlen b
    omega
  have hh : ‖nearProd u-nearProd v‖ ≤ 12/(m:ℝ) :=
    near_cell_bound m (by dsimp [m]; positivity) _ _ _ _ he
  refine ⟨w,hw,hne',hlo,(near_match_bound u v w hl hal hAct).trans ?_⟩
  have hcast : (m:ℝ)=(3:ℝ)^k := by dsimp [m]; norm_cast
  rw [hcast] at hh
  calc
    _ ≤ 8*(12/(3:ℝ)^k) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

theorem _root_.solution : Claim := by
  refine ⟨1/132,by norm_num,50000,?_⟩
  intro n hn
  let k := n/10
  have hk : 5000 ≤ k := by dsimp [k]; omega
  have hlen : 10*k ≤ n := by dsimp [k]; omega
  have hnear : n ≤ 10*k+9 := by dsimp [k]; omega
  obtain ⟨w,hw,hnon,hwlen,hd⟩ := near_quaternion_pair k hk
  refine ⟨w,hw,hnon,hwlen.trans hlen,hd.trans ?_⟩
  have hc : (5:ℝ)-(k:ℝ) ≤ -(1/12+1/132)*(n:ℝ) := by
    have hk' : (5000:ℝ) ≤ k := by exact_mod_cast hk
    have hn' : (n:ℝ) ≤ 10*(k:ℝ)+9 := by exact_mod_cast hnear
    linarith
  calc
    _ ≤ (3:ℝ)^((5:ℝ)) / (3:ℝ)^(k:ℝ) := by
      rw [Real.rpow_natCast,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
      gcongr
      norm_num
    _ = (3:ℝ)^((5:ℝ)-(k:ℝ)) := (Real.rpow_sub (by norm_num) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc

end
end OpenProblems.QEDM062
