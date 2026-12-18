-- Prove2me | solution 1 for OptCorrEqEFG.bilinear_welfare_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:14.385886+00:00
-- url     : https://prove2.me/submissions/5db41773-556d-454c-8de7-e0056c228b0d

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
open OptCorrEqEFG.BilinearGame HZFixp.Main
namespace Hansen
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
variable (S : System)

private theorem block_length {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (hf : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [hf,ih,Nat.add_mul,Nat.add_comm]

private theorem block_at {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (hf : ∀ a, (f a).length=n) (k j : ℕ) (hk : k<l.length) (hj : j<n) (d : β) :
    (l.flatMap f).getD (k*n+j) d = (f l[k]).getD j d := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero => simp only [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero];exact List.getD_append _ _ _ _ ((hf a) ▸ hj)
    | succ k =>
      have hz : (k+1)*n+j - (f a).length = k*n+j := by rw [hf,Nat.add_mul];omega
      rw [List.flatMap_cons,List.getD_append_right _ _ _ _ (by rw [hf,Nat.add_mul];omega),hz]
      exact ih k (by simpa using hk)

private theorem row_len (p : Fin 3) (r : Fin (S.k+S.k)) :
    ((List.finRange S.n).flatMap fun i => (List.finRange S.n).map (utility S p r i)).length = S.n*S.n := by
  simpa using block_length (List.finRange S.n) (fun i => (List.finRange S.n).map (utility S p r i)) S.n (fun _ => by simp)

private theorem table_len (p : Fin 3) : (table S p).length = (S.k+S.k)*S.n*S.n := by
  unfold table;rw [block_length _ _ _ (row_len S p),List.length_finRange,Nat.mul_assoc]

private theorem valid (hn : 0 < S.n) (hk : 0 < S.k) : (normal S).IsInstance := by
  refine ⟨rfl,?_,by simp [normal],?_⟩
  · simp [normal];omega
  · rintro t ht
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp ht
    exact table_len S p

private theorem payoff (p : Fin 3) (s : ∀ i, Fin ((normal S).ms i)) :
    (normal S).payoff p s = (utility S p (s 0) (s 1) (s 2) : ℝ) := by
  let r : Fin (S.k+S.k) := s 0
  let i : Fin S.n := s 1
  let j : Fin S.n := s 2
  have htab : (normal S).tables.getD p.val [] = table S p := by
    fin_cases p <;> rfl
  unfold NashData.payoff;rw [htab]
  change (((table S p).getD (r.val*(S.n*S.n)+i.val*S.n+j.val) 0 : ℚ) : ℝ) = _
  congr 1
  unfold table
  rw [Nat.add_assoc,block_at _ _ _ (row_len S p) r.val (i.val*S.n+j.val) (by simpa using r.isLt)
    (by nlinarith [Nat.mul_le_mul_right S.n i.isLt,j.isLt])]
  simp only [List.getElem_finRange]
  rw [block_at _ _ S.n (fun _ => by simp) i.val j.val (by simpa using i.isLt) j.isLt]
  simp [List.getD_eq_getElem?_getD,j.isLt,r,i,j] <;> rfl

private abbrev Profile := (p : Fin 3) → Fin ((normal S).ms p)
private abbrev Mixed := (p : Fin 3) → Fin ((normal S).ms p) → ℝ
private def joinProfile (r : Fin (S.k+S.k)) (i j : Fin S.n) : Profile S :=
  Fin.cons r (Fin.cons i (Fin.cons j (fun z => z.elim0)))
private def joinMixed (z : Fin (S.k+S.k) → ℝ) (x y : Fin S.n → ℝ) : Mixed S :=
  Fin.cons z (Fin.cons x (Fin.cons y (fun u => u.elim0)))
private def coordinates : (Fin (S.k+S.k) × Fin S.n × Fin S.n) ≃ Profile S where
  toFun p := joinProfile S p.1 p.2.1 p.2.2
  invFun s := (s 0,s 1,s 2)
  left_inv := fun _ => rfl
  right_inv := by intro s;funext p;fin_cases p <;> rfl

private def signedValue (z : Fin (S.k+S.k) → ℝ) (x y : Fin S.n → ℝ) : ℝ :=
  ∑ t : Fin S.k, (z (finSumFinEquiv (.inl t)) - z (finSumFinEquiv (.inr t))) * value S t x y

private theorem score (σ : Mixed S) (p : Fin 3) :
    AGT.expectedPayoff (normal S).payoff σ p =
      (if p=0 then 2 else -2) * signedValue S (σ 0) (σ 1) (σ 2) := by
  unfold AGT.expectedPayoff
  rw [← (coordinates S).sum_comp]
  simp only [Fintype.sum_prod_type,AGT.profileProb,Fin.prod_univ_three,payoff]
  change (∑ r : Fin (S.k+S.k), ∑ i : Fin S.n, ∑ j : Fin S.n,
    (σ 0 r * σ 1 i * σ 2 j) * (utility S p r i j : ℝ)) = _
  rw [← finSumFinEquiv.sum_comp]
  rw [Fintype.sum_sum_type]
  unfold signedValue value
  simp only [utility,entry,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Int.cast_neg,
    Rat.cast_mul,apply_ite Rat.cast,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_intCast,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro t _
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  split_ifs <;> norm_num <;> ring

private def point {n : ℕ} (i : Fin n) (j : Fin n) : ℝ := if i=j then 1 else 0
private theorem point_lot {n : ℕ} (i : Fin n) : AGT.IsLottery (point i) := by
  constructor
  · intro j;unfold point;split <;> norm_num
  · simp [point]

private theorem score_pos (t : Fin S.k) (x y : Fin S.n → ℝ) :
    signedValue S (point (finSumFinEquiv (.inl t))) x y = value S t x y := by
  simp only [signedValue,point,EmbeddingLike.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,if_false,sub_zero,zero_sub,neg_mul,Finset.sum_neg_distrib,ite_mul,one_mul,zero_mul]
  simp
private theorem score_neg (t : Fin S.k) (x y : Fin S.n → ℝ) :
    signedValue S (point (finSumFinEquiv (.inr t))) x y = -value S t x y := by
  simp only [signedValue,point,EmbeddingLike.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,if_false,sub_zero,zero_sub,neg_mul,Finset.sum_neg_distrib,ite_mul,one_mul,zero_mul]
  simp

private theorem classification (hk : 0 < S.k) :
    Feasible S ↔ ∃ σ : Mixed S, AGT.IsMixedNash (normal S).payoff σ ∧
      0 ≤ ∑ p : Fin 3, AGT.expectedPayoff (normal S).payoff σ p := by
  constructor
  · rintro ⟨x,y,hx,hy,hq⟩
    let z : Fin (S.k+S.k) → ℝ := fun _ => ((S.k+S.k : ℕ) : ℝ)⁻¹
    have hz : AGT.IsLottery z := by
      have hc : (0:ℝ) < ((S.k+S.k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.k+S.k)
      exact ⟨fun _ => inv_nonneg.mpr hc.le,by simpa only [z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using mul_inv_cancel₀ hc.ne'⟩
    let σ := joinMixed S z x y
    have zeroZ (a b : Fin S.n → ℝ) : signedValue S z a b = 0 := by simp [signedValue,z]
    have zeroXY (a : Fin (S.k+S.k) → ℝ) : signedValue S a x y = 0 := by simp [signedValue,hq]
    have zeroP (p : Fin 3) : AGT.expectedPayoff (normal S).payoff σ p = 0 := by
      rw [score];change _ * signedValue S z x y = 0;rw [zeroZ,mul_zero]
    refine ⟨σ,⟨?_,?_⟩,by simp [zeroP]⟩
    · intro p;fin_cases p
      · exact hz
      · exact hx
      · exact hy
    · intro p b hb
      rw [zeroP,score]
      fin_cases p
      · simp only [Function.update_self,Function.update_of_ne (by decide : (1:Fin 3)≠0),
          Function.update_of_ne (by decide : (2:Fin 3)≠0)]
        change _ * signedValue S b x y ≤ 0;rw [zeroXY,mul_zero]
      · simp only [Function.update_self,Function.update_of_ne (by decide : (0:Fin 3)≠1),
          Function.update_of_ne (by decide : (2:Fin 3)≠1)]
        change _ * signedValue S z b y ≤ 0;rw [zeroZ,mul_zero]
      · simp only [Function.update_self,Function.update_of_ne (by decide : (0:Fin 3)≠2),
          Function.update_of_ne (by decide : (1:Fin 3)≠2)]
        change _ * signedValue S z x b ≤ 0;rw [zeroZ,mul_zero]
  · rintro ⟨σ,hσ,hw⟩
    refine ⟨σ 1,σ 2,hσ.1 1,hσ.1 2,?_⟩
    intro t
    let u := signedValue S (σ 0) (σ 1) (σ 2)
    have hu : u ≤ 0 := by
      rw [Fin.sum_univ_three] at hw
      simp only [score,if_pos rfl,if_true,if_neg (by decide : (1:Fin 3)≠0),
        if_neg (by decide : (2:Fin 3)≠0)] at hw
      dsimp only [u];linarith
    have best (a : Fin (S.k+S.k)) : signedValue S (point a) (σ 1) (σ 2) ≤ u := by
      have h := hσ.2 0 (point a) (point_lot a)
      simp only [score,if_pos rfl,if_true,Function.update_self,Function.update_of_ne (by decide : (1:Fin 3)≠0),
        Function.update_of_ne (by decide : (2:Fin 3)≠0)] at h
      dsimp only [u];linarith
    have hp := best (finSumFinEquiv (.inl t))
    have hn := best (finSumFinEquiv (.inr t))
    rw [score_pos] at hp
    rw [score_neg] at hn
    linarith
end Hansen

open OptCorrEqEFG.BilinearGame in
theorem solution (S : System) (hn : 0 < S.n) (hk : 0 < S.k) :
    (normal S).IsInstance ∧
      (Feasible S ↔ ∃ σ : (i : Fin 3) → Fin ((normal S).ms i) → ℝ,
        AGT.IsMixedNash (normal S).payoff σ ∧ 0 ≤ ∑ i, AGT.expectedPayoff (normal S).payoff σ i) :=
  ⟨Hansen.valid S hn hk,Hansen.classification S hk⟩
