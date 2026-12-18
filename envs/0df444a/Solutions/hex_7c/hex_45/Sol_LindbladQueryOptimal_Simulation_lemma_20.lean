-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:07:18.630768+00:00
-- url     : https://prove2.me/submissions/51603613-8dd9-45bc-8b0b-bd497dedd3ea

import Definitions.hex_0e.hex_3e.Def_LindbladQueryOptimal_Simulation_Combined

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

namespace L20

variable {r m : ℕ} {s E : Type} [Fintype s] [Fintype E]

def active (j : Fin r) (h : History r m) : Prop := ∀ k : Fin r, j ≤ k → h k = 0

def jlab (k : Fin m) : Fin (m + 1) := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

lemma jlab_ne_zero (k : Fin m) : jlab k ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [jlab] at this

lemma jlab_inj {k k' : Fin m} (h : jlab k = jlab k') : k = k' := by
  have := congrArg Fin.val h
  simp only [jlab] at this
  exact Fin.ext (by omega)

lemma pos_jump (j : Fin r) (h : History r m) (k : Fin m) (x : s) :
    localPosition (a := s) (e := E) j h (.inl (.inr (k, x))) =
      .inl (Function.update h j (jlab k), x) := rfl

lemma pos_inj (j : Fin r) (h : History r m) (hh : active j h) :
    Function.Injective (localPosition (a := s) (e := E) j h) := by
  intro u v huv
  rcases u with (x | ⟨k, x⟩) | z <;> rcases v with (x' | ⟨k', x'⟩) | z'
  · simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv; rw [huv.2]
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh j le_rfl] at this
    exact absurd this.symm (jlab_ne_zero k')
  · simp [localPosition] at huv
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh j le_rfl] at this
    exact absurd this (jlab_ne_zero k)
  · rw [pos_jump, pos_jump] at huv
    simp only [Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, Function.update_self] at this
    rw [jlab_inj this, huv.2]
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at huv; rw [huv.2.2]

lemma pos_disj (j : Fin r) (h1 h2 : History r m) (hh1 : active j h1) (hh2 : active j h2)
    (hne : h1 ≠ h2) (u v : Sum (LocalPublic m s) E) :
    localPosition (a := s) (e := E) j h1 u ≠ localPosition (a := s) (e := E) j h2 v := by
  intro huv
  rcases u with (x | ⟨k, x⟩) | z <;> rcases v with (x' | ⟨k', x'⟩) | z'
  · simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv; exact hne huv.1
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh1 j le_rfl] at this
    exact absurd this.symm (jlab_ne_zero k')
  · simp [localPosition] at huv
  · rw [pos_jump] at huv
    simp only [localPosition, Sum.inl.injEq, Prod.mk.injEq] at huv
    have := congrFun huv.1 j
    rw [Function.update_self, hh2 j le_rfl] at this
    exact absurd this (jlab_ne_zero k)
  · rw [pos_jump, pos_jump] at huv
    simp only [Sum.inl.injEq, Prod.mk.injEq] at huv
    apply hne
    funext i
    by_cases hi : i = j
    · subst hi; rw [hh1 i le_rfl, hh2 i le_rfl]
    · have := congrFun huv.1 i
      rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp [localPosition] at huv
  · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at huv; exact hne huv.2.1

lemma emb_apply (j : Fin r) (h : History r m) (w : Total r m s E) (u : Sum (LocalPublic m s) E) :
    localEmbedding (a := s) (e := E) j h w u = if w = localPosition j h u then 1 else 0 := rfl

lemma embH_apply (j : Fin r) (h : History r m) (u : Sum (LocalPublic m s) E) (w : Total r m s E) :
    (localEmbedding (a := s) (e := E) j h)ᴴ u w = if w = localPosition j h u then 1 else 0 := by
  rw [Matrix.conjTranspose_apply, emb_apply]
  split_ifs <;> simp

lemma sum_pos_eq (j : Fin r) (h h0 : History r m) (hh : active j h) (hh0 : active j h0)
    (u'' : Sum (LocalPublic m s) E) (f : Sum (LocalPublic m s) E → ℂ) :
    (∑ v, f v * (if localPosition (a := s) (e := E) j h0 u'' = localPosition j h v then 1 else 0)) =
      if h = h0 then f u'' else 0 := by
  by_cases hhh : h = h0
  · subst hhh
    rw [if_pos rfl, Finset.sum_eq_single u'']
    · simp
    · intro v _ hv
      rw [if_neg (fun hc => hv ((pos_inj j h hh0 hc).symm)), mul_zero]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [if_neg hhh]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [if_neg (fun hc => pos_disj j h0 h hh0 hh (Ne.symm hhh) u'' v hc), mul_zero]

lemma lifted_col (R : Op (Sum (LocalPublic m s) E)) (j : Fin r) (h0 : History r m) (hh0 : active j h0)
    (w : Total r m s E) (u'' : Sum (LocalPublic m s) E) :
    liftedRotation R j w (localPosition j h0 u'') =
      ∑ u, (if w = localPosition j h0 u then R u u'' else 0) := by
  unfold liftedRotation
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  have h1 : ∀ h : History r m, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * R * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w (localPosition j h0 u'') =
      if h = h0 then ∑ u, (if w = localPosition j h0 u then R u u'' else 0) else 0 := by
    intro h
    by_cases hh : ∀ k : Fin r, j ≤ k → h k = 0
    · rw [if_pos hh, Matrix.mul_apply]
      simp only [embH_apply]
      rw [sum_pos_eq j h h0 hh hh0 u'' (fun v => (localEmbedding (a := s) (e := E) j h * R : Matrix _ _ ℂ) w v)]
      by_cases hhh : h = h0
      · subst hhh
        rw [if_pos rfl, if_pos rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [emb_apply]; split_ifs <;> simp
      · rw [if_neg hhh, if_neg hhh]
    · have hne : h ≠ h0 := fun hc => hh (hc ▸ hh0)
      rw [if_neg hh, if_neg hne]; rfl
  have h2 : ∀ h : History r m, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w (localPosition j h0 u'') =
      if h = h0 then (if w = localPosition j h0 u'' then 1 else 0) else 0 := by
    intro h
    by_cases hh : ∀ k : Fin r, j ≤ k → h k = 0
    · rw [if_pos hh, Matrix.mul_apply]
      simp only [embH_apply]
      rw [sum_pos_eq j h h0 hh hh0 u'' (fun v => localEmbedding (a := s) (e := E) j h w v)]
      by_cases hhh : h = h0
      · subst hhh
        rw [if_pos rfl, if_pos rfl, emb_apply]
      · rw [if_neg hhh, if_neg hhh]
    · have hne : h ≠ h0 := fun hc => hh (hc ▸ hh0)
      rw [if_neg hh, if_neg hne]; rfl
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_congr rfl (fun h _ => h2 h)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  ring

lemma lifted_id (R : Op (Sum (LocalPublic m s) E)) (j : Fin r) (w w'' : Total r m s E)
    (hw : ∀ h : History r m, active j h → ∀ u, localPosition (a := s) (e := E) j h u ≠ w'') :
    liftedRotation R j w w'' = if w = w'' then 1 else 0 := by
  unfold liftedRotation
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply]
  have hz : ∀ h : History r m, ∀ u, (localEmbedding (a := s) (e := E) j h)ᴴ u w'' = 0 ∨ ¬ active j h := by
    intro h u
    by_cases hh : active j h
    · left; rw [embH_apply, if_neg (fun hc => hw h hh u hc.symm)]
    · right; exact hh
  have h1 : ∀ h : History r m, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * R * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w w'' = 0 := by
    intro h
    split_ifs with hh
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      rcases hz h u with h0 | h0
      · rw [h0, mul_zero]
      · exact absurd hh h0
    · rfl
  have h2 : ∀ h : History r m, (if (∀ k : Fin r, j ≤ k → h k = 0) then
      localEmbedding (a := s) (e := E) j h * (localEmbedding (a := s) (e := E) j h)ᴴ else 0) w w'' = 0 := by
    intro h
    split_ifs with hh
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      rcases hz h u with h0 | h0
      · rw [h0, mul_zero]
      · exact absurd hh h0
    · rfl
  rw [Finset.sum_congr rfl (fun h _ => h1 h), Finset.sum_congr rfl (fun h _ => h2 h)]
  simp [Matrix.one_apply]

section Prod

variable {M : Type*} [Monoid M]

def prodFrom (F : ℕ → M) (j₀ : ℕ) : ℕ → M
  | 0 => 1
  | (k+1) => if j₀ ≤ k then F k * prodFrom F j₀ k else 1

lemma prodFrom_self (F : ℕ → M) (j : ℕ) : prodFrom F j j = 1 := by
  cases j with
  | zero => rfl
  | succ k => simp [prodFrom]

lemma prodFrom_succ (F : ℕ → M) (j₀ k : ℕ) (h : j₀ ≤ k) : prodFrom F j₀ (k+1) = F k * prodFrom F j₀ k := by
  simp [prodFrom, h]

lemma prodFrom_split (F : ℕ → M) (j₀ j : ℕ) (h1 : j₀ ≤ j) : ∀ k, j ≤ k → prodFrom F j₀ k = prodFrom F j k * prodFrom F j₀ j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [prodFrom_self, one_mul]
  | succ k hk ih =>
    rw [prodFrom_succ F j₀ k (le_trans h1 hk), prodFrom_succ F j k hk, ih, mul_assoc]

lemma foldl_eq_prodFrom (F : ℕ → M) : ∀ k : ℕ,
    (List.ofFn (fun i : Fin k => F i.val)).foldl (fun acc U => U * acc) 1 = prodFrom F 0 k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, prodFrom_succ F 0 k (Nat.zero_le _)]

end Prod

end L20

namespace L20

variable {r m : ℕ} {s E : Type} [Fintype s] [Fintype E]

section Global

def Fop (R : Op (Sum (LocalPublic m s) E)) (j : ℕ) : Op (Total r m s E) :=
  if h : j < r then liftedRotation R ⟨j, h⟩ else 1

lemma global_eq (R : Op (Sum (LocalPublic m s) E)) :
    globalRotation (r := r) R = prodFrom (Fop (r := r) R) 0 r := by
  unfold globalRotation
  rw [← foldl_eq_prodFrom (Fop (r := r) R) r]
  congr 2
  funext i
  simp [Fop, i.isLt]

lemma Fop_priv (R : Op (Sum (LocalPublic m s) E)) (j : ℕ) (t : Fin r) (h : History r m) (z : E)
    (hj : j ≠ t.val) (w : Total r m s E) :
    Fop (r := r) R j w (.inr (t, h, z)) = if w = .inr (t, h, z) then 1 else 0 := by
  unfold Fop
  split_ifs with hjr hw hw
  · rw [lifted_id]; rw [if_pos hw]
    intro h0 _ u hc
    rcases u with u | z'
    · simp [localPosition] at hc
      rcases u with x | ⟨k, x⟩ <;> simp at hc
    · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at hc
      exact hj (by rw [← hc.1])
  · rw [lifted_id]; rw [if_neg hw]
    intro h0 _ u hc
    rcases u with u | z'
    · simp [localPosition] at hc
      rcases u with x | ⟨k, x⟩ <;> simp at hc
    · simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at hc
      exact hj (by rw [← hc.1])
  · rw [hw, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hw]

lemma prod_priv (R : Op (Sum (LocalPublic m s) E)) (j₀ : ℕ) (t : Fin r) (h : History r m) (z : E) :
    ∀ k, j₀ ≤ k → (∀ i, j₀ ≤ i → i < k → i ≠ t.val) → ∀ w : Total r m s E,
      prodFrom (Fop (r := r) R) j₀ k w (.inr (t, h, z)) = if w = .inr (t, h, z) then 1 else 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _ w; rw [prodFrom_self, Matrix.one_apply]
  | succ k hk ih =>
    intro hne w
    rw [prodFrom_succ _ _ _ hk, Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w'' _ => by rw [ih (fun i h1 h2 => hne i h1 (by omega)) w''])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Fop_priv R k t h z (hne k hk (by omega)) w

lemma colR_inl (R : Op (Sum (LocalPublic m s) E)) (j : Fin r) (h0 : History r m)
    (u'' : Sum (LocalPublic m s) E) (h : History r m) (x' : s) :
    (∑ u, (if (.inl (h, x') : Total r m s E) = localPosition j h0 u then R u u'' else 0)) =
      (if h = h0 then R (.inl (.inl x')) u'' else 0) +
        ∑ k : Fin m, (if h = Function.update h0 j (jlab k) then R (.inl (.inr (k, x'))) u'' else 0) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e3 : ∑ z : E, (if (.inl (h, x') : Total r m s E) = localPosition j h0 (.inr z) then R (.inr z) u'' else 0) = 0 := by
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp [localPosition]
  rw [e3, add_zero]
  congr 1
  · by_cases hh : h = h0
    · subst hh
      rw [if_pos rfl, Finset.sum_eq_single x']
      · simp [localPosition]
      · intro b _ hb; simp [localPosition, Ne.symm hb]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [if_neg hh]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      simp [localPosition, hh]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hh : h = Function.update h0 j (jlab k)
    · rw [if_pos hh, Finset.sum_eq_single x']
      · rw [pos_jump, if_pos (by rw [hh])]
      · intro b _ hb
        rw [pos_jump, if_neg]
        intro hc
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
        exact hb hc.2.symm
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [if_neg hh]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [pos_jump, if_neg]
      intro hc
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hc
      exact hh hc.1

lemma colR_inr (R : Op (Sum (LocalPublic m s) E)) (j : Fin r) (h0 : History r m)
    (u'' : Sum (LocalPublic m s) E) (t : Fin r) (h : History r m) (z : E) :
    (∑ u, (if (.inr (t, h, z) : Total r m s E) = localPosition j h0 u then R u u'' else 0)) =
      if t = j ∧ h = h0 then R (.inr z) u'' else 0 := by
  rw [Fintype.sum_sum_type]
  have e1 : ∑ u : LocalPublic m s, (if (.inr (t, h, z) : Total r m s E) = localPosition j h0 (.inl u) then R (.inl u) u'' else 0) = 0 := by
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rcases u with x | ⟨k, x⟩
    · simp [localPosition]
    · rw [pos_jump]; simp
  rw [e1, zero_add]
  by_cases hc : t = j ∧ h = h0
  · rw [if_pos hc, Finset.sum_eq_single z]
    · rw [if_pos (by rw [hc.1, hc.2]; rfl)]
    · intro b _ hb
      rw [if_neg]
      intro he
      simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at he
      exact hb he.2.2.symm
    · intro he; exact absurd (Finset.mem_univ _) he
  · rw [if_neg hc]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [if_neg]
    intro he
    simp only [localPosition, Sum.inr.injEq, Prod.mk.injEq] at he
    exact hc ⟨he.1, he.2.1⟩

def pubCol (R : Op (Sum (LocalPublic m s) E)) (c : ℂ) (j₀ k : ℕ) (h0 : History r m) (x : s) :
    Total r m s E → ℂ
  | .inl (h, x') => if h = h0 ∧ x' = x then c ^ (k - j₀) else 0
  | .inr (t, h, z) => if h = h0 ∧ j₀ ≤ t.val ∧ t.val < k then c ^ (t.val - j₀) * R (.inr z) (.inl (.inl x)) else 0

end Global

end L20

namespace L20

variable {r m : ℕ} {s E : Type} [Fintype s] [Fintype E]

lemma prod_pub (R : Op (Sum (LocalPublic m s) E)) (c : ℂ)
    (hRa1 : ∀ x : s, R (.inl (.inl x)) (.inl (.inl x)) = c)
    (hRa2 : ∀ x x' : s, x' ≠ x → R (.inl (.inl x')) (.inl (.inl x)) = 0)
    (hRb : ∀ (k : Fin m) (x x' : s), R (.inl (.inr (k, x'))) (.inl (.inl x)) = 0)
    (j₀ : ℕ) (h0 : History r m) (hh0 : ∀ i : Fin r, j₀ ≤ i.val → h0 i = 0) (x : s) :
    ∀ k, j₀ ≤ k → k ≤ r → ∀ w : Total r m s E,
      prodFrom (Fop (r := r) R) j₀ k w (.inl (h0, x)) = pubCol R c j₀ k h0 x w := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ w
    rw [prodFrom_self, Matrix.one_apply]
    rcases w with ⟨h, x'⟩ | ⟨t, h, z⟩
    · simp only [pubCol, Sum.inl.injEq, Prod.mk.injEq, Nat.sub_self, pow_zero]
    · simp only [pubCol]
      rw [if_neg (by simp), if_neg (by omega)]
  | succ k hk ih =>
    intro hkr w
    have hkr' : k < r := by omega
    rw [prodFrom_succ _ _ _ hk, Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w'' _ => by rw [ih (by omega) w''])]
    rw [Fintype.sum_sum_type]
    have hact : active (⟨k, hkr'⟩ : Fin r) h0 := fun i hi => hh0 i (le_trans hk hi)
    have hF : Fop (r := r) R k = liftedRotation R ⟨k, hkr'⟩ := by simp [Fop, hkr']
    have e1 : ∑ p : History r m × s, Fop (r := r) R k w (.inl p) * pubCol R c j₀ k h0 x (.inl p) =
        Fop (r := r) R k w (.inl (h0, x)) * c ^ (k - j₀) := by
      rw [Finset.sum_eq_single (h0, x)]
      · simp [pubCol]
      · intro p _ hp
        rcases p with ⟨h, x'⟩
        simp only [pubCol]
        rw [if_neg (fun hc => hp (by rw [hc.1, hc.2])), mul_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have e2 : ∑ q : Fin r × History r m × E, Fop (r := r) R k w (.inr q) * pubCol R c j₀ k h0 x (.inr q) =
        ∑ q : Fin r × History r m × E, (if w = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rcases q with ⟨t, h, z⟩
      by_cases hq : h = h0 ∧ j₀ ≤ t.val ∧ t.val < k
      · rw [Fop_priv R k t h z (by omega) w]
        split_ifs <;> simp
      · simp only [pubCol]
        rw [if_neg hq, mul_zero]
        split_ifs <;> rfl
    rw [e1, e2]
    clear e1 e2
    have hpos : localPosition (a := s) (e := E) (⟨k, hkr'⟩ : Fin r) h0 (.inl (.inl x)) = .inl (h0, x) := rfl
    rw [hF, ← hpos, lifted_col R _ h0 hact w]
    rcases w with ⟨h, x'⟩ | ⟨t, h, z⟩
    · have e3 : ∑ q : Fin r × History r m × E, (if (.inl (h, x') : Total r m s E) = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) = 0 :=
        Finset.sum_eq_zero (fun q _ => by simp)
      rw [e3, add_zero, colR_inl]
      simp only [hRb, ite_self, Finset.sum_const_zero, add_zero]
      simp only [pubCol]
      have hsub : k + 1 - j₀ = (k - j₀) + 1 := by omega
      rw [hsub, pow_succ]
      by_cases hh : h = h0
      · by_cases hx : x' = x
        · subst hx; simp [hh, hRa1]; ring
        · simp [hh, hx, hRa2 x x' hx]
      · simp [hh]
    · have e3 : ∑ q : Fin r × History r m × E, (if (.inr (t, h, z) : Total r m s E) = .inr q then pubCol R c j₀ k h0 x (.inr q) else 0) =
          pubCol R c j₀ k h0 x (.inr (t, h, z)) := by
        rw [Finset.sum_eq_single (t, h, z)]
        · simp
        · intro q _ hq; rw [if_neg (fun hc => hq (Sum.inr.inj hc).symm)]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [e3, colR_inr]
      simp only [pubCol]
      by_cases htk : t.val = k
      · have ht : t = ⟨k, hkr'⟩ := Fin.ext htk
        by_cases hh : h = h0
        · rw [if_pos ⟨ht, hh⟩, if_neg (by omega), if_pos ⟨hh, by omega, by omega⟩, htk]
          ring
        · rw [if_neg (fun hc => hh hc.2), if_neg (fun hc => hh hc.1), if_neg (fun hc => hh hc.1)]
          ring
      · have ht : t ≠ ⟨k, hkr'⟩ := fun hc => htk (by rw [hc])
        rw [if_neg (fun hc => ht hc.1), zero_mul, zero_add]
        by_cases hc : h = h0 ∧ j₀ ≤ t.val ∧ t.val < k
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, by omega⟩]
        · rw [if_neg hc, if_neg (fun hc' => hc ⟨hc'.1, hc'.2.1, by omega⟩)]

lemma G_col (R : Op (Sum (LocalPublic m s) E)) (t' : Fin r) (h' : History r m)
    (hy : ∀ k : Fin r, t' ≤ k → h' k = 0) (z' : E) (w : Total r m s E) :
    globalRotation (r := r) R w (.inr (t', h', z')) =
      ∑ u, R u (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r w (localPosition t' h' u) := by
  rw [global_eq, prodFrom_split _ 0 (t'.val + 1) (Nat.zero_le _) r (by omega),
    prodFrom_succ _ 0 t'.val (Nat.zero_le _), Matrix.mul_apply]
  have hinner : ∀ w1 : Total r m s E, (Fop (r := r) R t'.val * prodFrom (Fop (r := r) R) 0 t'.val) w1 (.inr (t', h', z')) =
      ∑ u, (if w1 = localPosition t' h' u then R u (.inr z') else 0) := by
    intro w1
    rw [Matrix.mul_apply]
    rw [Finset.sum_congr rfl (fun w2 _ => by rw [prod_priv R 0 t' h' z' t'.val (Nat.zero_le _) (fun i _ hi => by omega) w2])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hF : Fop (r := r) R t'.val = liftedRotation R t' := by simp [Fop, t'.isLt]
    rw [hF]
    exact lifted_col R t' h' hy w1 (.inr z')
  rw [Finset.sum_congr rfl (fun w1 _ => by rw [hinner w1])]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

end L20

namespace L20

variable {r m : ℕ} {s E : Type} [Fintype s] [Fintype E]

lemma G_entry (R : Op (Sum (LocalPublic m s) E)) (c : ℂ)
    (hRa1 : ∀ x : s, R (.inl (.inl x)) (.inl (.inl x)) = c)
    (hRa2 : ∀ x x' : s, x' ≠ x → R (.inl (.inl x')) (.inl (.inl x)) = 0)
    (hRb : ∀ (k : Fin m) (x x' : s), R (.inl (.inr (k, x'))) (.inl (.inl x)) = 0)
    (t' : Fin r) (h' : History r m) (hy : ∀ k : Fin r, t' ≤ k → h' k = 0) (z' : E)
    (t : Fin r) (h : History r m) (z : E) :
    globalRotation (r := r) R (.inr (t, h, z)) (.inr (t', h', z')) =
      (if t = t' ∧ h = h' then R (.inr z) (.inr z') else 0) +
      (if h = h' ∧ t'.val < t.val then
        ∑ x, R (.inl (.inl x)) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0) +
      ∑ k : Fin m, (if h = Function.update h' t' (jlab k) ∧ t'.val < t.val then
        ∑ x, R (.inl (.inr (k, x))) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0) := by
  rw [G_col R t' h' hy z', Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hh'' : ∀ k : Fin m, ∀ i : Fin r, t'.val + 1 ≤ i.val → Function.update h' t' (jlab k) i = 0 := by
    intro k i hi
    have hne : i ≠ t' := fun hc => by rw [hc] at hi; omega
    rw [Function.update_of_ne hne]
    exact hy i (by rw [Fin.le_def]; omega)
  have hh' : ∀ i : Fin r, t'.val + 1 ≤ i.val → h' i = 0 := fun i hi => hy i (by rw [Fin.le_def]; omega)
  have e3 : ∑ z'' : E, R (.inr z'') (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inr z'')) = if t = t' ∧ h = h' then R (.inr z) (.inr z') else 0 := by
    have : ∀ z'' : E, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inr z'')) =
        if (.inr (t, h, z) : Total r m s E) = .inr (t', h', z'') then 1 else 0 :=
      fun z'' => prod_priv R (t'.val + 1) t' h' z'' r (by omega) (fun i hi _ => by omega) _
    simp only [this, mul_ite, mul_one, mul_zero]
    by_cases hc : t = t' ∧ h = h'
    · rw [if_pos hc, Finset.sum_eq_single z]
      · rw [if_pos (by rw [hc.1, hc.2])]
      · intro b _ hb; rw [if_neg (fun he => hb (by simp at he; exact he.2.2.symm))]
      · intro he; exact absurd (Finset.mem_univ _) he
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun he => hc (by simp at he; exact ⟨he.1, he.2.1⟩))])
  have e1 : ∑ x : s, R (.inl (.inl x)) (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inl (.inl x))) =
      if h = h' ∧ t'.val < t.val then
        ∑ x, R (.inl (.inl x)) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0 := by
    have : ∀ x : s, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inl (.inl x))) =
        pubCol R c (t'.val + 1) r h' x (.inr (t, h, z)) :=
      fun x => prod_pub R c hRa1 hRa2 hRb (t'.val + 1) h' hh' x r (by omega) le_rfl _
    simp only [this, pubCol]
    by_cases hc : h = h' ∧ t'.val < t.val
    · rw [if_pos hc]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [if_pos ⟨hc.1, by omega, t.isLt⟩]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun x _ => by rw [if_neg (fun hc' => hc ⟨hc'.1, by omega⟩), mul_zero])
  have e2 : ∑ k : Fin m, ∑ x : s, R (.inl (.inr (k, x))) (.inr z') * prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z))
      (localPosition t' h' (.inl (.inr (k, x)))) =
      ∑ k : Fin m, (if h = Function.update h' t' (jlab k) ∧ t'.val < t.val then
        ∑ x, R (.inl (.inr (k, x))) (.inr z') * (c ^ (t.val - (t'.val + 1)) * R (.inr z) (.inl (.inl x))) else 0) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : ∀ x : s, prodFrom (Fop (r := r) R) (t'.val + 1) r (.inr (t, h, z)) (localPosition t' h' (.inl (.inr (k, x)))) =
        pubCol R c (t'.val + 1) r (Function.update h' t' (jlab k)) x (.inr (t, h, z)) := by
      intro x
      rw [pos_jump]
      exact prod_pub R c hRa1 hRa2 hRb (t'.val + 1) _ (hh'' k) x r (by omega) le_rfl _
    simp only [this, pubCol]
    by_cases hc : h = Function.update h' t' (jlab k) ∧ t'.val < t.val
    · rw [if_pos hc]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [if_pos ⟨hc.1, by omega, t.isLt⟩]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero (fun x _ => by rw [if_neg (fun hc' => hc ⟨hc'.1, by omega⟩), mul_zero])
  rw [e1, e2, e3]
  ring

end L20

namespace L20

/-! ## Chunk 2: local blocks of the combined rotation -/

def Jm {α β : Type} (φ : β → α) : Matrix α β ℂ := Matrix.of (fun u b => if u = φ b then 1 else 0)

section stage
variable {α β : Type} [Fintype α] [Fintype β]

lemma Jm_mul_apply {κ : Type} (φ : β → α) (Y : Matrix β κ ℂ) (u : α) (v : κ) :
    (Jm φ * Y) u v = ∑ b, if u = φ b then Y b v else 0 := by
  rw [Matrix.mul_apply]; simp [Jm]

lemma mul_JmH_apply {κ : Type} (φ : β → α) (Y : Matrix κ β ℂ) (u : κ) (v : α) :
    (Y * (Jm φ)ᴴ) u v = ∑ b, if v = φ b then Y u b else 0 := by
  rw [Matrix.mul_apply]; simp [Jm, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]

lemma I1_ite (I1 : Op α) (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (u v : α) :
    I1 u v = if u = v then 1 else 0 := by
  split_ifs with h
  · subst h; exact hI1 u
  · exact hI0 u v h

lemma stage_col (φ : β → α) (hφ : Function.Injective φ) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (w : α) (b : β) :
    (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α) w (φ b) =
      ∑ b', if w = φ b' then X b' b else 0 := by
  rw [Matrix.add_apply, Matrix.sub_apply, mul_JmH_apply, mul_JmH_apply, I1_ite I1 hI1 hI0]
  have h1 : ∀ b'', (if φ b = φ b'' then (Jm φ * X) w b'' else 0) =
      if b'' = b then (Jm φ * X) w b else 0 := by
    intro b''
    by_cases hb : b'' = b
    · subst hb; simp
    · rw [if_neg (fun h => hb (hφ h).symm), if_neg hb]
  have h2 : ∀ b'', (if φ b = φ b'' then Jm φ w b'' else 0) =
      if b'' = b then Jm φ w b else 0 := by
    intro b''
    by_cases hb : b'' = b
    · subst hb; simp
    · rw [if_neg (fun h => hb (hφ h).symm), if_neg hb]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Jm_mul_apply]
  simp only [Jm, Matrix.of_apply]
  ring

lemma stage_off_row (φ : β → α) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (u v : α) (hu : ∀ b, u ≠ φ b) :
    (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α) u v = if u = v then 1 else 0 := by
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_assoc, Jm_mul_apply, Jm_mul_apply,
    I1_ite I1 hI1 hI0]
  simp [hu]

lemma stage_off_col (φ : β → α) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (u v : α) (hv : ∀ b, v ≠ φ b) :
    (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α) u v = if u = v then 1 else 0 := by
  rw [Matrix.add_apply, Matrix.sub_apply, mul_JmH_apply, mul_JmH_apply, I1_ite I1 hI1 hI0]
  simp [hv]

end stage

section maps
variable {n m aH : ℕ} {a : Fin m → ℕ}

def eh : Sum (Bits n) (Sum (Bits aH) (Bits aH)) →
    Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)
  | .inl z => .inl (.inl z)
  | .inr z => .inr (.inl z)

def ed : Sum (LocalPublic m (Bits n)) (Sum (StackRegister n m a) (StackRegister n m a)) →
    Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)
  | .inl z => .inl z
  | .inr z => .inr (.inr z)

lemma eh_inj : Function.Injective (eh (n := n) (m := m) (aH := aH) (a := a)) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> simp_all [eh]

lemma ed_inj : Function.Injective (ed (n := n) (m := m) (aH := aH) (a := a)) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> simp_all [ed]

lemma hStage_eq : (hStageEmbedding : Matrix (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a))
    (Sum (Bits n) (Sum (Bits aH) (Bits aH))) ℂ) = Jm eh := by
  ext x y
  rcases y with y | y <;> simp only [hStageEmbedding, Jm, eh, Matrix.of_apply] <;> split_ifs <;> simp_all

lemma dStage_eq : (dStageEmbedding : Matrix (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a))
    (Sum (LocalPublic m (Bits n)) (Sum (StackRegister n m a) (StackRegister n m a))) ℂ) = Jm ed := by
  ext x y
  rcases y with y | y <;> simp only [dStageEmbedding, Jm, ed, Matrix.of_apply] <;> split_ifs <;> simp_all

end maps

end L20

namespace L20

section stage2
variable {α β : Type} [Fintype α] [Fintype β]

lemma stage_on (φ : β → α) (hφ : Function.Injective φ) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (b b' : β) :
    (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α) (φ b) (φ b') = X b b' := by
  rw [stage_col φ hφ X I1 hI1 hI0 (φ b) b', Finset.sum_eq_single b]
  · rw [if_pos rfl]
  · intro b'' _ hb; rw [if_neg (fun h => hb (hφ h).symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_stage_col (φ : β → α) (hφ : Function.Injective φ) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (A : Op α) (u : α) (b : β) :
    (A * (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α)) u (φ b) =
      ∑ b', A u (φ b') * X b' b := by
  rw [Matrix.mul_apply]
  simp only [stage_col φ hφ X I1 hI1 hI0, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  rw [Finset.sum_ite_eq']; simp

lemma mul_stage_off (φ : β → α) (X : Op β) (I1 : Op α)
    (hI1 : ∀ u, I1 u u = 1) (hI0 : ∀ u v, u ≠ v → I1 u v = 0) (A : Op α) (u v : α) (hv : ∀ b, v ≠ φ b) :
    (A * (Jm φ * X * (Jm φ)ᴴ + (I1 - Jm φ * (Jm φ)ᴴ) : Op α)) u v = A u v := by
  rw [Matrix.mul_apply]
  simp only [stage_off_col φ X I1 hI1 hI0 _ v hv, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

end stage2

section comb
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

abbrev EHm : Matrix (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a))
    (Sum (Bits n) (Sum (Bits aH) (Bits aH))) ℂ := Jm (eh (n := n) (m := m) (aH := aH) (a := a))

abbrev EDm : Matrix (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a))
    (Sum (LocalPublic m (Bits n)) (Sum (StackRegister n m a) (StackRegister n m a))) ℂ :=
  Jm (ed (n := n) (m := m) (aH := aH) (a := a))

abbrev RHm : Op (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) :=
  EHm (n := n) (aH := aH) a * hRotation (n := n) (aH := aH) δH * (EHm (n := n) (aH := aH) a)ᴴ +
    (1 - EHm (n := n) (aH := aH) a * (EHm (n := n) (aH := aH) a)ᴴ)

abbrev RDm : Op (Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) :=
  EDm (n := n) (aH := aH) a * LindbladQueryOptimal.Simulation.rotation (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ)
    (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) δD *
    (EDm (n := n) (aH := aH) a)ᴴ +
    (1 - EDm (n := n) (aH := aH) a * (EDm (n := n) (aH := aH) a)ᴴ)

lemma comb_eq : combinedRotation (n := n) (aH := aH) a δH δD =
    RDm (n := n) (aH := aH) a δD * RHm (n := n) (aH := aH) a δH := by
  simp only [combinedRotation, hStage_eq, dStage_eq, RDm, RHm, EDm, EHm]

end comb

section entries
variable {n m aH : ℕ} {a : Fin m → ℕ} {δH δD : ℝ}

lemma hrot_11 (x' x : Bits n) : hRotation (n := n) (aH := aH) δH (.inl x') (.inl x) =
    (hCos δH : ℂ) * (if x' = x then 1 else 0) := by
  simp [hRotation, Matrix.one_apply]

lemma hrot_21 (p : Sum (Bits aH) (Bits aH)) (x : Bits n) :
    hRotation (n := n) (aH := aH) δH (.inr p) (.inl x) =
      (hSin δH : ℂ) * (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) p x := by
  simp [hRotation]

lemma hrot_12 (x : Bits n) (p : Sum (Bits aH) (Bits aH)) :
    hRotation (n := n) (aH := aH) δH (.inl x) (.inr p) =
      (-Complex.I * (hSin δH : ℂ)) *
        star ((hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) p x) := by
  simp [hRotation, Matrix.conjTranspose_apply]

lemma hrot_22 (p p' : Sum (Bits aH) (Bits aH)) :
    hRotation (n := n) (aH := aH) δH (.inr p) (.inr p') =
      (Complex.I • ((hCos δH : ℂ) • ((hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) *
        (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)ᴴ) + 1 -
        (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) *
        (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)ᴴ) :
          Op (Sum (Bits aH) (Bits aH))) p p' := by
  simp [hRotation]

end entries

end L20

namespace L20

section rotent
variable {a' b' e : Type} [Fintype a'] [Fintype b'] [Fintype e]
  {ia : DecidableEq a'} {ib : DecidableEq b'} {ie : DecidableEq e}
  (Bin : Matrix e a' ℂ) (Bout : Matrix e b' ℂ) (δ : ℝ)

lemma rot11 (x' x : a') : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inl (.inl x')) (.inl (.inl x)) =
    (Real.sqrt (1 - δ) : ℂ) * (if x' = x then 1 else 0) := by
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.one_apply]

lemma rot21 (b : b') (x : a') : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inl (.inr b)) (.inl (.inl x)) = 0 := by
  simp [LindbladQueryOptimal.Simulation.rotation]

lemma rot31 (w : Sum e e) (x : a') : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inr w) (.inl (.inl x)) =
    (Real.sqrt δ : ℂ) * V0 Bin w x := by
  simp [LindbladQueryOptimal.Simulation.rotation]

lemma rot13 (x : a') (w : Sum e e) : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inl (.inl x)) (.inr w) =
    (-Complex.I * (Real.sqrt δ : ℂ)) * star (V0 Bin w x) := by
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.conjTranspose_apply]

lemma rot23 (b : b') (w : Sum e e) : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inl (.inr b)) (.inr w) =
    -Complex.I * star (V1 Bout w b) := by
  simp [LindbladQueryOptimal.Simulation.rotation, Matrix.conjTranspose_apply]

lemma rot33 (w w' : Sum e e) : LindbladQueryOptimal.Simulation.rotation Bin Bout δ (.inr w) (.inr w') =
    (Complex.I • ((Real.sqrt (1 - δ) : ℂ) • (V0 Bin * (V0 Bin)ᴴ) + 1 - V0 Bin * (V0 Bin)ᴴ -
      V1 Bout * (V1 Bout)ᴴ) : Op (Sum e e)) w w' := by
  simp [LindbladQueryOptimal.Simulation.rotation]

end rotent

section ments
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "RD" => RDm (n := n) (aH := aH) a δD
local notation "RH" => RHm (n := n) (aH := aH) a δH
local notation "ROT" => LindbladQueryOptimal.Simulation.rotation (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ)
    (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) δD
local notation "HROT" => hRotation (n := n) (aH := aH) δH

lemma rd_pp (z z' : LocalPublic m (Bits n)) : RD (.inl z) (.inl z') = ROT (.inl z) (.inl z') := by
  simp only [RDm, EDm]; exact stage_on ed ed_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inl z) (.inl z')

lemma rd_pd (z : LocalPublic m (Bits n)) (w : Sum (StackRegister n m a) (StackRegister n m a)) :
    RD (.inl z) (.inr (.inr w)) = ROT (.inl z) (.inr w) := by
  simp only [RDm, EDm]; exact stage_on ed ed_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inl z) (.inr w)

lemma rd_dp (w : Sum (StackRegister n m a) (StackRegister n m a)) (z : LocalPublic m (Bits n)) :
    RD (.inr (.inr w)) (.inl z) = ROT (.inr w) (.inl z) := by
  simp only [RDm, EDm]; exact stage_on ed ed_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr w) (.inl z)

lemma rd_dd (w w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    RD (.inr (.inr w)) (.inr (.inr w')) = ROT (.inr w) (.inr w') := by
  simp only [RDm, EDm]; exact stage_on ed ed_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr w) (.inr w')

lemma rd_xH (u : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) (p : Sum (Bits aH) (Bits aH)) :
    RD u (.inr (.inl p)) = if u = .inr (.inl p) then 1 else 0 := by
  simp only [RDm, EDm]
  rw [stage_off_col ed _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) u (.inr (.inl p)) (fun b => by rcases b with b | b <;> simp [ed])]
  split_ifs <;> rfl

lemma rd_Hx (p : Sum (Bits aH) (Bits aH)) (v : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) :
    RD (.inr (.inl p)) v = if (.inr (.inl p) : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) = v
      then 1 else 0 := by
  simp only [RDm, EDm]
  rw [stage_off_row ed _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr (.inl p)) v (fun b => by rcases b with b | b <;> simp [ed])]
  split_ifs <;> rfl

lemma rh_ss (x x' : Bits n) : RH (.inl (.inl x)) (.inl (.inl x')) = HROT (.inl x) (.inl x') := by
  simp only [RHm, EHm]; exact stage_on eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inl x) (.inl x')

lemma rh_sH (x : Bits n) (p : Sum (Bits aH) (Bits aH)) :
    RH (.inl (.inl x)) (.inr (.inl p)) = HROT (.inl x) (.inr p) := by
  simp only [RHm, EHm]; exact stage_on eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inl x) (.inr p)

lemma rh_Hs (p : Sum (Bits aH) (Bits aH)) (x : Bits n) :
    RH (.inr (.inl p)) (.inl (.inl x)) = HROT (.inr p) (.inl x) := by
  simp only [RHm, EHm]; exact stage_on eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr p) (.inl x)

lemma rh_HH (p p' : Sum (Bits aH) (Bits aH)) :
    RH (.inr (.inl p)) (.inr (.inl p')) = HROT (.inr p) (.inr p') := by
  simp only [RHm, EHm]; exact stage_on eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr p) (.inr p')

lemma rh_xJ (u : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) (k : Fin m) (x : Bits n) :
    RH u (.inl (.inr (k, x))) = if u = .inl (.inr (k, x)) then 1 else 0 := by
  simp only [RHm, EHm]
  rw [stage_off_col eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) u (.inl (.inr (k, x))) (fun b => by rcases b with b | b <;> simp [eh])]
  split_ifs <;> rfl

lemma rh_xD (u : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a))
    (w : Sum (StackRegister n m a) (StackRegister n m a)) :
    RH u (.inr (.inr w)) = if u = .inr (.inr w) then 1 else 0 := by
  simp only [RHm, EHm]
  rw [stage_off_col eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) u (.inr (.inr w)) (fun b => by rcases b with b | b <;> simp [eh])]
  split_ifs <;> rfl

lemma rh_Jx (k : Fin m) (x : Bits n) (v : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) :
    RH (.inl (.inr (k, x))) v = if (.inl (.inr (k, x)) : Sum (LocalPublic m (Bits n))
      (CombinedPrivate n m aH a)) = v then 1 else 0 := by
  simp only [RHm, EHm]
  rw [stage_off_row eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inl (.inr (k, x))) v (fun b => by rcases b with b | b <;> simp [eh])]
  split_ifs <;> rfl

lemma rh_Dx (w : Sum (StackRegister n m a) (StackRegister n m a))
    (v : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) :
    RH (.inr (.inr w)) v = if (.inr (.inr w) : Sum (LocalPublic m (Bits n))
      (CombinedPrivate n m aH a)) = v then 1 else 0 := by
  simp only [RHm, EHm]
  rw [stage_off_row eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) (.inr (.inr w)) v (fun b => by rcases b with b | b <;> simp [eh])]
  split_ifs <;> rfl

end ments

end L20

namespace L20

section mentries
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "MM" => combinedRotation (n := n) (aH := aH) a δH δD

lemma M1 (x' x : Bits n) : MM (.inl (.inl x')) (.inl (.inl x)) =
    ((hCos δH * Real.sqrt (1 - δD) : ℝ) : ℂ) * (if x' = x then 1 else 0) := by
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inl (Sum.inl x) : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inl x) from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_pp, rd_xH, rot11, hrot_11, hrot_21]
  simp
  split_ifs <;> push_cast <;> ring

lemma M2 (k : Fin m) (x' x : Bits n) : MM (.inl (.inr (k, x'))) (.inl (.inl x)) = 0 := by
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inl (Sum.inl x) : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inl x) from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_pp, rd_xH, rot21]
  simp

lemma M3HH (p p' : Sum (Bits aH) (Bits aH)) : MM (.inr (.inl p)) (.inr (.inl p')) =
    Complex.I * ((if p = p' then 1 else 0) - combinedP (n := n) (aH := aH) a (.inl p) (.inl p') -
      combinedDiagonal (n := n) (aH := aH) a δH δD (.inl p) (.inl p')) := by
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inr (Sum.inl p') : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inr p') from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_Hx, hrot_22]
  simp [combinedP, combinedDiagonal, Matrix.one_apply]
  split_ifs <;> ring

lemma M3DH (w : Sum (StackRegister n m a) (StackRegister n m a)) (p' : Sum (Bits aH) (Bits aH)) :
    MM (.inr (.inr w)) (.inr (.inl p')) =
    Complex.I * ((if (Sum.inr w : CombinedPrivate n m aH a) = Sum.inl p' then 1 else 0) -
      combinedP (n := n) (aH := aH) a (.inr w) (.inl p') -
      combinedDiagonal (n := n) (aH := aH) a δH δD (.inr w) (.inl p')) := by
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inr (Sum.inl p') : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inr p') from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_dp, rd_xH, rot31, hrot_12]
  simp [combinedP, combinedDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  push_cast
  ring_nf

lemma M3xD (z : CombinedPrivate n m aH a) (w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    MM (.inr z) (.inr (.inr w')) = RDm (n := n) (aH := aH) a δD (.inr z) (.inr (.inr w')) := by
  rw [comb_eq]
  simp only [RHm, EHm]
  exact mul_stage_off eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) _ _ _
    (fun b => by rcases b with b | b <;> simp [eh])

lemma M3HD (p : Sum (Bits aH) (Bits aH)) (w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    MM (.inr (.inl p)) (.inr (.inr w')) =
    Complex.I * ((if (Sum.inl p : CombinedPrivate n m aH a) = Sum.inr w' then 1 else 0) -
      combinedP (n := n) (aH := aH) a (.inl p) (.inr w') -
      combinedDiagonal (n := n) (aH := aH) a δH δD (.inl p) (.inr w')) := by
  rw [M3xD, rd_Hx]
  simp [combinedP, combinedDiagonal]

lemma M3DD (w w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    MM (.inr (.inr w)) (.inr (.inr w')) =
    Complex.I * ((if w = w' then 1 else 0) - combinedP (n := n) (aH := aH) a (.inr w) (.inr w') -
      combinedDiagonal (n := n) (aH := aH) a δH δD (.inr w) (.inr w')) := by
  rw [M3xD, rd_dd, rot33]
  simp [combinedP, combinedDiagonal, Matrix.one_apply]
  split_ifs <;> ring

lemma M3 (z z' : CombinedPrivate n m aH a) : MM (.inr z) (.inr z') =
    Complex.I * ((if z = z' then 1 else 0) - combinedP (n := n) (aH := aH) a z z' -
      combinedDiagonal (n := n) (aH := aH) a δH δD z z') := by
  rcases z with p | w <;> rcases z' with p' | w'
  · rw [M3HH]; simp
  · rw [M3HD]
  · rw [M3DH]
  · rw [M3DD]; simp

end mentries

end L20

namespace L20

section keyent
variable {n m aH r : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

lemma jump_match (h h' : History r m) (t t' : Fin r) (hy0 : h' t' = 0) (F : Fin m → ℂ) :
    (∑ k : Fin m, if h = Function.update h' t' (jlab k) ∧ t'.val < t.val then F k else 0) =
      if addsJump t t' h h' then ∑ k : Fin m, (if k.val + 1 = (h t').val then F k else 0) else 0 := by
  by_cases hj : addsJump t t' h h'
  · rw [if_pos hj]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    obtain ⟨hlt, hne, heq⟩ := hj
    have hiff : h = Function.update h' t' (jlab k) ↔ k.val + 1 = (h t').val := by
      constructor
      · intro hh; rw [hh, Function.update_self]; rfl
      · intro hk
        funext i
        by_cases hi : i = t'
        · subst hi; rw [Function.update_self]; exact Fin.ext (by simp [jlab]; omega)
        · rw [Function.update_of_ne hi]; exact heq i hi
    by_cases hk : k.val + 1 = (h t').val
    · rw [if_pos hk, if_pos ⟨hiff.mpr hk, hlt⟩]
    · rw [if_neg hk, if_neg (fun hc => hk (hiff.mp hc.1))]
  · rw [if_neg hj]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [if_neg]
    rintro ⟨hh, hlt⟩
    apply hj
    refine ⟨hlt, ?_, ?_⟩
    · rw [hh, Function.update_self]; exact jlab_ne_zero k
    · intro i hi; rw [hh, Function.update_of_ne hi]

local notation "MM" => combinedRotation (n := n) (aH := aH) a δH δD

lemma hRa1 (x : Bits n) : MM (.inl (.inl x)) (.inl (.inl x)) =
    ((hCos δH * Real.sqrt (1 - δD) : ℝ) : ℂ) := by
  rw [M1]; simp

lemma hRa2 (x x' : Bits n) (hx : x' ≠ x) : MM (.inl (.inl x')) (.inl (.inl x)) = 0 := by
  rw [M1]; simp [hx]

lemma hRb (k : Fin m) (x x' : Bits n) : MM (.inl (.inr (k, x'))) (.inl (.inl x)) = 0 := M2 a δH δD k x' x

lemma DR_eq (x y : Valid r m (CombinedPrivate n m aH a)) :
    combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD x y =
      if x.val.2.1 = y.val.2.1 then
        (if x.val.1 = y.val.1 then combinedDiagonal (n := n) (aH := aH) a δH δD x.val.2.2 y.val.2.2
        else if y.val.1 < x.val.1 then
          (((hCos δH * Real.sqrt (1 - δD)) ^ (x.val.1.val - y.val.1.val - 1) : ℝ) : ℂ) *
            (Complex.I * ∑ w : Bits n, MM (.inr x.val.2.2) (.inl (.inl w)) *
              MM (.inl (.inl w)) (.inr y.val.2.2))
        else 0)
      else 0 := rfl

lemma DJ_eq (x y : Valid r m (CombinedPrivate n m aH a)) :
    combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD x y =
      if addsJump x.val.1 y.val.1 x.val.2.1 y.val.2.1 then
        (((hCos δH * Real.sqrt (1 - δD)) ^ (x.val.1.val - y.val.1.val - 1) : ℝ) : ℂ) *
          (Complex.I * ∑ w : Bits n, MM (.inr x.val.2.2) (.inl (.inl w)) *
            ∑ k : Fin m, (if k.val + 1 = (x.val.2.1 y.val.1).val then
              MM (.inl (.inr (k, w))) (.inr y.val.2.2) else 0))
      else 0 := rfl

lemma key_entry (x y : Valid r m (CombinedPrivate n m aH a)) :
    privateRotation (r := r) MM x y =
      (Complex.I • (1 - jumpProjection (r := r) (m := m) (combinedP (n := n) (aH := aH) a) -
        combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD -
        combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD)) x y := by
  obtain ⟨⟨t, h, z⟩, hx⟩ := x
  obtain ⟨⟨t', h', z'⟩, hy⟩ := y
  have hy' : ∀ k : Fin r, t' ≤ k → h' k = 0 := hy
  have hy0 : h' t' = 0 := hy' t' le_rfl
  show globalRotation (r := r) MM (.inr (t, h, z)) (.inr (t', h', z')) = _
  rw [G_entry MM _ (hRa1 a δH δD) (hRa2 a δH δD) (hRb a δH δD) t' h' hy' z' t h z]
  rw [jump_match h h' t t' hy0]
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [DR_eq, DJ_eq]
  simp only [jumpProjection]
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  by_cases htt : t = t'
  · subst htt
    by_cases hhh : h = h'
    · subst hhh
      have hnj : ¬ addsJump t t h h := fun hj => absurd hj.1 (lt_irrefl _)
      simp only [true_and, if_true, lt_irrefl, if_false, and_false, hnj, add_zero]
      rw [M3]
      by_cases hz : z = z'
      · subst hz; simp
      · simp [hz]
    · have hnj : ¬ addsJump t t h h' := fun hj => absurd hj.1 (lt_irrefl _)
      simp [hhh, hnj]
  · by_cases hlt : t'.val < t.val
    · have hlt' : t' < t := hlt
      by_cases hhh : h = h'
      · subst hhh
        have hnj : ¬ addsJump t t' h h := fun hj => hj.2.1 hy0
        simp only [htt, false_and, if_false, true_and, hlt, if_true, hnj, and_false]
        simp only [hlt', if_true, zero_sub, sub_zero, add_zero, zero_add]
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [show t.val - t'.val - 1 = t.val - (t'.val + 1) by omega]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      · simp only [htt, false_and, if_false, hhh, and_false, zero_add, zero_sub, sub_zero]
        by_cases hj : addsJump t t' h h'
        · simp only [hj, if_true]
          simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hk : k.val + 1 = (h t').val
          · simp only [hk, if_true]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [show t.val - t'.val - 1 = t.val - (t'.val + 1) by omega]
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
          · simp [hk]
        · simp [hj]
    · have hlt' : ¬ t' < t := hlt
      have hnj : ¬ addsJump t t' h h' := fun hj => hlt hj.1
      simp [htt, hlt, hlt', hnj]

end keyent

end L20

namespace L20

def bd {r m : ℕ} {E : Type} (f : Op E) : Op (Valid r m E) :=
  fun x y => if x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1 then f x.val.2.2 y.val.2.2 else 0

lemma bd_mul {r m : ℕ} {E : Type} [Fintype E] (f g : Op E) :
    bd (r := r) (m := m) f * bd g = bd (f * g) := by
  ext x y
  rw [Matrix.mul_apply]
  by_cases hxy : x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1
  · have hv : ∀ w : E, valid ((x.val.1, x.val.2.1, w) : Private r m E) := fun w k hk => x.2 k hk
    let emb : E → Valid r m E := fun w => ⟨(x.val.1, x.val.2.1, w), hv w⟩
    have hinj : Function.Injective emb := by
      intro w w' h
      have := congrArg (fun z : Valid r m E => z.val.2.2) h
      simpa [emb] using this
    symm
    simp only [bd, Matrix.mul_apply]
    rw [if_pos hxy]
    apply Fintype.sum_of_injective emb hinj
    · intro z hz
      by_cases hz' : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
      · exfalso; apply hz
        refine ⟨z.val.2.2, ?_⟩
        apply Subtype.ext
        simp only [emb]
        obtain ⟨⟨z1, z2, z3⟩, _⟩ := z
        simp only at hz'
        rw [hz'.1, hz'.2]
      · rw [if_neg hz', zero_mul]
    · intro w
      simp only [emb]
      rw [if_pos hxy]; simp
  · simp only [bd, hxy, if_false]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : x.val.1 = z.val.1 ∧ x.val.2.1 = z.val.2.1
    · have h2 : ¬ (z.val.1 = y.val.1 ∧ z.val.2.1 = y.val.2.1) := by
        rintro ⟨a1, a2⟩; exact hxy ⟨h1.1.trans a1, h1.2.trans a2⟩
      simp [h2]
    · simp [h1]

lemma bd_zero {r m : ℕ} {E : Type} : bd (r := r) (m := m) (0 : Op E) = 0 := by
  ext x y; simp [bd]

lemma inj1_eq' {a b : Type} {inst : DecidableEq b} :
    (inj1 : Matrix (Sum a b) b ℂ) = Matrix.fromRows 0 1 := by
  ext (x|x) y <;> simp [inj1, Matrix.one_apply]

lemma V1_lift_V1' {a e : Type} [Fintype a] [Fintype e] {inst : DecidableEq e} (B : Matrix e a ℂ)
    (X : Op e) : (V1 B)ᴴ * oracleLift X * V1 B = 0 := by
  have hV : V1 B = Matrix.fromRows (0 : Matrix e a ℂ) B := by
    show (inj1 : Matrix (Sum e e) e ℂ) * B = _
    rw [inj1_eq', Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hO : oracleLift X = Matrix.fromBlocks 0 Xᴴ X 0 := rfl
  rw [hV, hO, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp

lemma V1P_lift_V1P {a e : Type} [Fintype a] [Fintype e] {inst : DecidableEq e} (B : Matrix e a ℂ)
    (X : Op e) : V1 B * (V1 B)ᴴ * oracleLift X * (V1 B * (V1 B)ᴴ) = 0 := by
  rw [show V1 B * (V1 B)ᴴ * oracleLift X * (V1 B * (V1 B)ᴴ) =
      V1 B * ((V1 B)ᴴ * oracleLift X * V1 B) * (V1 B)ᴴ by simp only [Matrix.mul_assoc],
    V1_lift_V1']
  simp

section struct
variable {n m aH r : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "MM" => combinedRotation (n := n) (aH := aH) a δH δD

lemma valid_out (x : Private r m (CombinedPrivate n m aH a)) (y : Valid r m (CombinedPrivate n m aH a))
    (hx : ¬ valid x) : globalRotation MM (.inr x) (.inr y.val) = 0 := by
  obtain ⟨t, h, z⟩ := x
  obtain ⟨⟨t', h', z'⟩, hy⟩ := y
  have hy' : ∀ k : Fin r, t' ≤ k → h' k = 0 := hy
  show globalRotation (r := r) MM (.inr (t, h, z)) (.inr (t', h', z')) = 0
  rw [G_entry MM _ (hRa1 a δH δD) (hRa2 a δH δD) (hRb a δH δD) t' h' hy' z' t h z]
  have e1 : ¬ (t = t' ∧ h = h') := by
    rintro ⟨rfl, rfl⟩; exact hx hy
  have e2 : ¬ (h = h' ∧ t'.val < t.val) := by
    rintro ⟨rfl, hlt⟩
    exact hx (fun k hk => hy' k (le_of_lt (lt_of_lt_of_le hlt hk)))
  have e3 : ∀ k : Fin m, ¬ (h = Function.update h' t' (jlab k) ∧ t' < t) := by
    rintro k ⟨rfl, hlt⟩
    apply hx
    intro i hi
    have hi' : t ≤ i := hi
    have hne : i ≠ t' := fun hc => by rw [hc] at hi'; exact absurd hi' (not_le.mpr hlt)
    show Function.update h' t' (jlab k) i = 0
    rw [Function.update_of_ne hne]
    exact hy' i (le_of_lt (lt_of_lt_of_le hlt hi'))
  rw [if_neg e1, if_neg e2]
  simp [e3]

lemma oracle_out (O : Op (CombinedPrivate n m aH a)) (x : Private r m (CombinedPrivate n m aH a))
    (y : Valid r m (CombinedPrivate n m aH a)) (hx : ¬ valid x) : globalOracle O x y.val = 0 := by
  unfold globalOracle
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply hx
  intro k hk
  rw [h2]
  exact y.2 k (h1 ▸ hk)

lemma PUP (O : Op (CombinedPrivate n m aH a)) (hO : ∃ X Y, O = Matrix.fromBlocks (oracleLift X) 0 0 (oracleLift Y)) :
    jumpProjection (r := r) (m := m) (combinedP (n := n) (aH := aH) a) *
      restrictedOracle (r := r) (m := m) O *
      jumpProjection (r := r) (m := m) (combinedP (n := n) (aH := aH) a) = 0 := by
  obtain ⟨X, Y, rfl⟩ := hO
  have hP : jumpProjection (r := r) (m := m) (combinedP (n := n) (aH := aH) a) =
      bd (combinedP (n := n) (aH := aH) a) := rfl
  have hU : restrictedOracle (r := r) (m := m) (Matrix.fromBlocks (oracleLift X) 0 0 (oracleLift Y) :
      Op (CombinedPrivate n m aH a)) = bd (Matrix.fromBlocks (oracleLift X) 0 0 (oracleLift Y)) := rfl
  rw [hP, hU, bd_mul, bd_mul]
  convert bd_zero (r := r) (m := m) (E := CombinedPrivate n m aH a)
  simp only [combinedP]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [V1P_lift_V1P]
  simp

end struct

end L20

namespace L20

section NE
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "MM" => combinedRotation (n := n) (aH := aH) a δH δD
local notation "VH" => (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)
local notation "VD" => V0 (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ)
local notation "E1" => V1 (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ)

def Nm : Matrix (CombinedPrivate n m aH a) (Bits n) ℂ := fun z x => MM (.inr z) (.inl (.inl x))
def Em : Matrix (Bits n) (CombinedPrivate n m aH a) ℂ := fun x z => MM (.inl (.inl x)) (.inr z)
def Et : Matrix (Fin m × Bits n) (CombinedPrivate n m aH a) ℂ :=
  fun b z => MM (.inl (.inr b)) (.inr z)

lemma Nm_H (p : Sum (Bits aH) (Bits aH)) (x : Bits n) :
    Nm (n := n) (aH := aH) a δH δD (.inl p) x = (hSin δH : ℂ) * VH p x := by
  show MM (.inr (.inl p)) (.inl (.inl x)) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inl (Sum.inl x) : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inl x) from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_Hx, hrot_21]
  simp

lemma Nm_D (w : Sum (StackRegister n m a) (StackRegister n m a)) (x : Bits n) :
    Nm (n := n) (aH := aH) a δH δD (.inr w) x =
      (hCos δH : ℂ) * (Real.sqrt δD : ℂ) * VD w x := by
  show MM (.inr (.inr w)) (.inl (.inl x)) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inl (Sum.inl x) : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inl x) from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_dp, rd_xH, rot31, hrot_11]
  simp
  ring

lemma Em_H (x : Bits n) (p' : Sum (Bits aH) (Bits aH)) :
    Em (n := n) (aH := aH) a δH δD x (.inl p') =
      (Real.sqrt (1 - δD) : ℂ) * ((-Complex.I * (hSin δH : ℂ)) * star (VH p' x)) := by
  show MM (.inl (.inl x)) (.inr (.inl p')) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inr (Sum.inl p') : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inr p') from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_pp, rd_xH, rot11, hrot_12]
  simp

lemma Em_D (x : Bits n) (w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    Em (n := n) (aH := aH) a δH δD x (.inr w') =
      (-Complex.I * (Real.sqrt δD : ℂ)) * star (VD w' x) := by
  show MM (.inl (.inl x)) (.inr (.inr w')) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [mul_stage_off eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) _ _ _
    (fun b => by rcases b with b | b <;> simp [eh])]
  rw [rd_pd, rot13]

lemma Et_H (b : Fin m × Bits n) (p' : Sum (Bits aH) (Bits aH)) :
    Et (n := n) (aH := aH) a δH δD b (.inl p') = 0 := by
  show MM (.inl (.inr b)) (.inr (.inl p')) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [show (Sum.inr (Sum.inl p') : Sum (LocalPublic m (Bits n)) (CombinedPrivate n m aH a)) =
    eh (.inr p') from rfl]
  rw [mul_stage_col eh eh_inj _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h)]
  rw [Fintype.sum_sum_type]
  simp only [eh, rd_pp, rd_xH, rot21]
  simp

lemma Et_D (b : Fin m × Bits n) (w' : Sum (StackRegister n m a) (StackRegister n m a)) :
    Et (n := n) (aH := aH) a δH δD b (.inr w') = -Complex.I * star (E1 w' b) := by
  show MM (.inl (.inr b)) (.inr (.inr w')) = _
  rw [comb_eq]
  simp only [RHm, EHm]
  rw [mul_stage_off eh _ _ (fun u => Matrix.one_apply_eq u) (fun u v h => Matrix.one_apply_ne h) _ _ _
    (fun b => by rcases b with b | b <;> simp [eh])]
  rw [rd_pd, rot23]

end NE

end L20

namespace L20

lemma inj0_isom {a b : Type} [Fintype a] [Fintype b] {inst : DecidableEq a} :
    (inj0 : Matrix (Sum a b) a ℂ)ᴴ * (inj0 : Matrix (Sum a b) a ℂ) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [inj0, Matrix.one_apply, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

lemma inj1_isom {a b : Type} [Fintype a] [Fintype b] {inst : DecidableEq b} :
    (inj1 : Matrix (Sum a b) b ℂ)ᴴ * (inj1 : Matrix (Sum a b) b ℂ) = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [inj1, Matrix.one_apply, Matrix.conjTranspose_apply, apply_ite (star : ℂ → ℂ)]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) | (exfalso; exact h1 h2.symm)

lemma norm_sq_le_of_gram {ι κ : Type} [Fintype ι] [Fintype κ] {_ : DecidableEq κ}
    (A : Matrix ι κ ℂ) (s : ℝ) (hs : 0 ≤ s) (h : Aᴴ * A = (s : ℂ) • 1) : ‖A‖ ^ 2 ≤ s := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h] at h1
  have h2 : ‖((s : ℂ) • (1 : Matrix κ κ ℂ))‖ ≤ s := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
    have : ‖(1 : Matrix κ κ ℂ)‖ ≤ 1 := by
      have h3 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix κ κ ℂ)
      rw [Matrix.conjTranspose_one, Matrix.one_mul] at h3
      nlinarith [norm_nonneg (1 : Matrix κ κ ℂ)]
    nlinarith
  rw [sq]; linarith

lemma V0_eq {a e : Type} [Fintype e] {ie : DecidableEq e} (B : Matrix e a ℂ) :
    V0 B = (inj0 : Matrix (Sum e e) e ℂ) * B := rfl

lemma V1_eq {a e : Type} [Fintype e] {ie : DecidableEq e} (B : Matrix e a ℂ) :
    V1 B = (inj1 : Matrix (Sum e e) e ℂ) * B := rfl

lemma V0_isom_gen {a e : Type} [Fintype a] [Fintype e] {ia : DecidableEq a} {ie : DecidableEq e} (B : Matrix e a ℂ)
    (hB : Bᴴ * B = 1) : (V0 B)ᴴ * V0 B = 1 := by
  rw [V0_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (inj0 : Matrix (Sum e e) e ℂ)ᴴ,
    inj0_isom, Matrix.one_mul, hB]

lemma V1_isom_gen {a e : Type} [Fintype a] [Fintype e] {ia : DecidableEq a} {ie : DecidableEq e} (B : Matrix e a ℂ)
    (hB : Bᴴ * B = 1) : (V1 B)ᴴ * V1 B = 1 := by
  rw [V1_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (inj1 : Matrix (Sum e e) e ℂ)ᴴ,
    inj1_isom, Matrix.one_mul, hB]

section isoms
variable {n m aH : ℕ} (a : Fin m → ℕ)

lemma VH_isom (hpad : (padding n aH)ᴴ * padding n aH = 1) :
    (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)ᴴ *
      (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) = 1 := by
  unfold hEmbedding
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows, hpad]
  have h2 : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rw [h2, ← two_smul ℂ (1 : Op (Bits n)), smul_smul]
  norm_num

lemma VD_isom : (V0 (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ))ᴴ *
    V0 (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ) = 1 :=
  V0_isom_gen _ inj0_isom

lemma SO_inr (j : Fin m) (w : Bits (a j)) (k : Fin m) (y : Bits n) :
    (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) (.inr ⟨j, w⟩) (k, y) =
      if j = k then padding n (a j) w y else 0 := rfl

lemma SO_inl (x : Bits n) (b : Fin m × Bits n) :
    (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) (.inl x) b = 0 := rfl

lemma SO_isom (hpad : ∀ j, (padding n (a j))ᴴ * padding n (a j) = 1) :
    (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ)ᴴ *
      (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) = 1 := by
  ext ⟨k, y⟩ ⟨k', y'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matrix.conjTranspose_apply, SO_inl, SO_inr, star_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k]
  · simp only [if_true]
    by_cases hk : k = k'
    · subst hk
      have h := congrFun (congrFun (hpad k) y) y'
      rw [Matrix.mul_apply] at h
      simp only [Matrix.conjTranspose_apply] at h
      simp only [if_true]
      rw [h]
      by_cases hy : y = y'
      · subst hy; simp
      · rw [Matrix.one_apply_ne hy, Matrix.one_apply_ne (by simp [hy])]
    · rw [Matrix.one_apply_ne (by simp [hk])]
      simp [hk]
  · intro j _ hj; simp [hj]
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma E1_isom (hpad : ∀ j, (padding n (a j))ᴴ * padding n (a j) = 1) :
    (V1 (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ))ᴴ *
      V1 (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ) = 1 :=
  V1_isom_gen _ (SO_isom a hpad)

end isoms

end L20

namespace L20

section grams
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "VH" => (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)
local notation "VD" => V0 (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ)
local notation "E1" => V1 (stackOutput : Matrix (StackRegister n m a) (Fin m × Bits n) ℂ)

lemma Nm_eq : Nm (n := n) (aH := aH) a δH δD =
    Matrix.fromRows ((hSin δH : ℂ) • VH) (((hCos δH : ℂ) * (Real.sqrt δD : ℂ)) • VD) := by
  ext (p | w) x
  · rw [Nm_H]; simp
  · rw [Nm_D]; simp

lemma Em_eq : Em (n := n) (aH := aH) a δH δD =
    Matrix.fromCols (((Real.sqrt (1 - δD) : ℂ) * (-Complex.I * (hSin δH : ℂ))) • VHᴴ)
      ((-Complex.I * (Real.sqrt δD : ℂ)) • VDᴴ) := by
  ext x (p | w)
  · rw [Em_H]; simp [Matrix.conjTranspose_apply]; ring
  · rw [Em_D]; simp [Matrix.conjTranspose_apply]

lemma Et_eq : Et (n := n) (aH := aH) a δH δD =
    Matrix.fromCols (0 : Matrix (Fin m × Bits n) (Sum (Bits aH) (Bits aH)) ℂ) ((-Complex.I) • E1ᴴ) := by
  ext b (p | w)
  · rw [Et_H]; simp
  · rw [Et_D]; simp [Matrix.conjTranspose_apply]

lemma real_star (r : ℝ) : star (r : ℂ) = r := by rw [Complex.star_def, Complex.conj_ofReal]

lemma Nm_gram (hVH : VHᴴ * VH = 1) (hδD : 0 ≤ δD) :
    (Nm (n := n) (aH := aH) a δH δD)ᴴ * Nm (n := n) (aH := aH) a δH δD =
      (((hSin δH) ^ 2 + (hCos δH) ^ 2 * δD : ℝ) : ℂ) • 1 := by
  rw [Nm_eq, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hVH, VD_isom a, ← add_smul]
  congr 1
  rw [star_mul', real_star, real_star, real_star]
  have : (Real.sqrt δD : ℂ) * (Real.sqrt δD : ℂ) = (δD : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hδD]
  push_cast
  linear_combination ((hCos δH : ℂ) * (hCos δH : ℂ)) * this

lemma Em_gram (hVH : VHᴴ * VH = 1) (hδD : 0 ≤ δD) (hδD1 : δD ≤ 1) :
    (Em (n := n) (aH := aH) a δH δD)ᴴᴴ * (Em (n := n) (aH := aH) a δH δD)ᴴ =
      (((1 - δD) * (hSin δH) ^ 2 + δD : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_conjTranspose, Em_eq, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [hVH, VD_isom a, ← add_smul]
  congr 1
  simp only [star_mul', star_neg, real_star, Complex.star_def, Complex.conj_I]
  have h1 : (Real.sqrt δD : ℂ) * (Real.sqrt δD : ℂ) = (δD : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hδD]
  have h2 : (Real.sqrt (1 - δD) : ℂ) * (Real.sqrt (1 - δD) : ℂ) = ((1 - δD : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  push_cast at h2 ⊢
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((hSin δH : ℂ) ^ 2) * h2 + h1 -
    ((hSin δH : ℂ) ^ 2 * (Real.sqrt (1 - δD) : ℂ) * (Real.sqrt (1 - δD) : ℂ) +
      (Real.sqrt δD : ℂ) * (Real.sqrt δD : ℂ)) * hI

lemma Et_gram (hpad : ∀ j, (padding n (a j))ᴴ * padding n (a j) = 1) :
    (Et (n := n) (aH := aH) a δH δD)ᴴᴴ * (Et (n := n) (aH := aH) a δH δD)ᴴ = ((1 : ℝ) : ℂ) • 1 := by
  rw [Matrix.conjTranspose_conjTranspose, Et_eq, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_add]
  rw [E1_isom a hpad]
  simp [Complex.star_def, Complex.conj_I]

end grams

end L20

namespace L20

def pull' {α β : Type} (f : α → β) : Matrix α β ℂ :=
  fun i j => if f i = j then 1 else 0

lemma pull_gram' {α β : Type} [Fintype α] (f : α → β) :
    (pull' f)ᴴ * pull' f =
      Matrix.diagonal (fun j => ((Finset.univ.filter fun i => f i = j).card : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp [pull', ← Finset.sum_filter, Finset.filter_filter]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : f a = i
    · simp [pull', ha, h]
    · simp [pull', ha]

lemma norm_pull_le' {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (b : ℕ)
    (hb : ∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) :
    ‖pull' f‖ ≤ Real.sqrt b := by
  have h : ‖(pull' f)ᴴ * pull' f‖ ≤ (b : ℝ) := by
    rw [pull_gram', Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ b)).2
    intro j
    simpa using (show ((Finset.univ.filter fun i => f i = j).card : ℝ) ≤ b by exact_mod_cast hb j)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at h
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 h

lemma norm_pull_le_one' {α β : Type} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) : ‖pull' f‖ ≤ 1 := by
  simpa using norm_pull_le' f 1 (fun j => Finset.card_le_one.mpr fun x hx y hy =>
    hf ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))

def fiberDiagonal' {p e : Type} (M : p → Op e) : Op (p × e) :=
  fun x y => if x.1 = y.1 then M x.1 x.2 y.2 else 0

lemma norm_fiberDiagonal_le' {p e : Type} [Fintype p] [Fintype e]
    (M : p → Op e) (b : ℝ) (hb : 0 ≤ b) (hM : ∀ i, ‖M i‖ ≤ b) :
    ‖fiberDiagonal' M‖ ≤ b := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  let v (i : p) : EuclideanSpace ℂ e := WithLp.toLp 2 (fun j => x.ofLp (i,j))
  let y := (Matrix.toEuclideanCLM (n := p × e) (𝕜 := ℂ) (fiberDiagonal' M)) x
  have hy (i : p) (j : e) :
      y.ofLp (i,j) = ((M i) *ᵥ (v i).ofLp) j := by
    simp [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      fiberDiagonal', v]
  have hx : ∑ i, ‖v i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v]
  have hy' : ‖y‖ ^ 2 = ∑ i, ‖(EuclideanSpace.equiv e ℂ).symm ((M i) *ᵥ (v i).ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hy]
    rfl
  change ‖y‖ ≤ b * ‖x‖
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hy', mul_pow, ← hx, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr <|
    ((M i).l2_opNorm_mulVec (v i)).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))

lemma pull_mul' {α β γ : Type} [Fintype β] (f : α → β)
    (A : Matrix β γ ℂ) : pull' f * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, pull']

lemma mul_pull_adj' {α β γ : Type} [Fintype β] (f : γ → β)
    (A : Matrix α β ℂ) : A * (pull' f)ᴴ = A.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply, pull']

lemma norm_submatrix_le' {a b x y : Type} [Fintype a] [Fintype b]
    [Fintype x] [Fintype y] (A : Matrix a b ℂ) {f : x → a} {g : y → b}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have heq : pull' f * A * (pull' g)ᴴ = A.submatrix f g := by
    rw [pull_mul', mul_pull_adj', Matrix.submatrix_submatrix]
    rfl
  rw [← heq]
  calc
    _ ≤ (‖pull' f‖ * ‖A‖) * ‖(pull' g)ᴴ‖ := by
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      have h₁ := norm_pull_le_one' hf
      have h₂ := norm_pull_le_one' hg
      calc
        _ ≤ (1 * ‖A‖) * 1 := by gcongr
        _ = _ := by ring

lemma tb_diag {r m : ℕ} {e : Type} [Fintype e] (j : Fin r) (G : Op e) (D : Op (Valid r m e))
    (hD : ∀ x y, D x y = if x.val.1 = j ∧ y.val.1 = j ∧ x.val.2.1 = y.val.2.1 then
      G x.val.2.2 y.val.2.2 else 0) :
    ‖D‖ ≤ ‖G‖ := by
  let φ : Valid r m e → (Fin r × History r m) × e := fun x => ((x.val.1, x.val.2.1), x.val.2.2)
  have hφ : Function.Injective φ := by
    intro x y hxy
    simp only [φ, Prod.mk.injEq] at hxy
    apply Subtype.ext
    obtain ⟨⟨x1, x2, x3⟩, _⟩ := x
    obtain ⟨⟨y1, y2, y3⟩, _⟩ := y
    simp only at hxy ⊢
    rw [hxy.1.1, hxy.1.2, hxy.2]
  let F := fiberDiagonal' (fun p : Fin r × History r m => if p.1 = j then G else 0)
  have hDF : D = F.submatrix φ φ := by
    ext x y
    rw [hD]
    simp only [Matrix.submatrix_apply, F, fiberDiagonal', φ, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [hDF]
  refine (norm_submatrix_le' F hφ hφ).trans ?_
  refine norm_fiberDiagonal_le' _ _ (norm_nonneg _) (fun p => ?_)
  split_ifs
  · exact le_rfl
  · simp

end L20

namespace L20

lemma tb_off {r m : ℕ} {e : Type} [Fintype e] (i j : Fin r) (hji : j ≤ i) (K : Op e)
    (T : Op (Valid r m e))
    (hT : ∀ x y, T x y = if x.val.1 = i ∧ y.val.1 = j ∧ x.val.2.1 = y.val.2.1 then
      K x.val.2.2 y.val.2.2 else 0) :
    ‖T‖ ≤ ‖K‖ := by
  have hG : ∀ y y', (Tᴴ * T) y y' = if y.val.1 = j ∧ y'.val.1 = j ∧ y.val.2.1 = y'.val.2.1 then
      (Kᴴ * K) y.val.2.2 y'.val.2.2 else 0 := by
    intro y y'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases hc : y.val.1 = j ∧ y'.val.1 = j ∧ y.val.2.1 = y'.val.2.1
    · rw [if_pos hc]
      have hv : ∀ z : e, valid ((i, y.val.2.1, z) : Private r m e) := by
        intro z k hk
        exact y.2 k (by rw [hc.1]; exact le_trans hji hk)
      let emb : e → Valid r m e := fun z => ⟨(i, y.val.2.1, z), hv z⟩
      have hinj : Function.Injective emb := by
        intro z z' h
        have := congrArg (fun w : Valid r m e => w.val.2.2) h
        simpa [emb] using this
      rw [Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective emb hinj
      · intro x hx
        by_cases h1 : x.val.1 = i ∧ x.val.2.1 = y.val.2.1
        · exfalso; apply hx
          refine ⟨x.val.2.2, Subtype.ext ?_⟩
          obtain ⟨⟨x1, x2, x3⟩, _⟩ := x
          simp only [emb] at h1 ⊢
          rw [h1.1, h1.2]
        · rw [hT x y]
          rw [if_neg (fun h => h1 ⟨h.1, h.2.2⟩)]
          simp
      · intro z
        simp only [emb, Matrix.conjTranspose_apply]
        rw [hT, hT, if_pos ⟨rfl, hc.1, rfl⟩, if_pos ⟨rfl, hc.2.1, hc.2.2⟩]
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro x _
      rw [hT x y, hT x y']
      by_cases h1 : x.val.1 = i ∧ y.val.1 = j ∧ x.val.2.1 = y.val.2.1
      · rw [if_pos h1, if_neg]
        · simp
        · rintro ⟨_, h2, h3⟩
          exact hc ⟨h1.2.1, h2, h1.2.2.symm.trans h3⟩
      · rw [if_neg h1]; simp
  have h1 := tb_diag j (Kᴴ * K) (Tᴴ * T) hG
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  nlinarith [norm_nonneg T, norm_nonneg K]

end L20

namespace L20

lemma tb_jump {r m : ℕ} {e : Type} [Fintype e] (i j : Fin r) (hji : j < i) (F : Fin m → Op e)
    (T : Op (Valid r m e))
    (hT : ∀ x y, T x y = if x.val.1 = i ∧ y.val.1 = j ∧ addsJump i j x.val.2.1 y.val.2.1 then
      ∑ k : Fin m, (if k.val + 1 = (x.val.2.1 j).val then F k x.val.2.2 y.val.2.2 else 0) else 0) :
    ‖T‖ ^ 2 ≤ ‖∑ k, (F k)ᴴ * F k‖ := by
  have hG : ∀ y y', (Tᴴ * T) y y' = if y.val.1 = j ∧ y'.val.1 = j ∧ y.val.2.1 = y'.val.2.1 then
      (∑ k, (F k)ᴴ * F k) y.val.2.2 y'.val.2.2 else 0 := by
    intro y y'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    by_cases hc : y.val.1 = j ∧ y'.val.1 = j ∧ y.val.2.1 = y'.val.2.1
    · rw [if_pos hc]
      have hy0 : ∀ k : Fin r, j ≤ k → y.val.2.1 k = 0 := fun k hk => y.2 k (by rw [hc.1]; exact hk)
      have hv : ∀ (k : Fin m) (z : e),
          valid ((i, Function.update y.val.2.1 j (jlab k), z) : Private r m e) := by
        intro k z k' hk'
        have hne : k' ≠ j := fun h => by rw [h] at hk'; exact absurd hk' (not_le.mpr hji)
        show Function.update y.val.2.1 j (jlab k) k' = 0
        rw [Function.update_of_ne hne]
        exact hy0 k' (le_of_lt (lt_of_lt_of_le hji hk'))
      let emb : Fin m × e → Valid r m e := fun p => ⟨(i, Function.update y.val.2.1 j (jlab p.1), p.2),
        hv p.1 p.2⟩
      have hinj : Function.Injective emb := by
        intro p p' h
        have h1 := congrArg (fun w : Valid r m e => w.val.2.1 j) h
        have h2 := congrArg (fun w : Valid r m e => w.val.2.2) h
        simp only [emb, Function.update_self] at h1 h2
        exact Prod.ext (jlab_inj h1) h2
      have hjump : ∀ (k : Fin m) (h : History r m), (∀ k' : Fin r, j ≤ k' → h k' = 0) →
          addsJump i j (Function.update h j (jlab k)) h := by
        intro k h hh
        refine ⟨hji, ?_, ?_⟩
        · rw [Function.update_self]; exact jlab_ne_zero k
        · intro k' hk'; rw [Function.update_of_ne hk']
      have hsel : ∀ (k : Fin m) (G : Fin m → ℂ),
          (∑ k' : Fin m, if k'.val + 1 = ((Function.update y.val.2.1 j (jlab k)) j).val then G k'
            else 0) = G k := by
        intro k G
        rw [Function.update_self]
        rw [Finset.sum_eq_single k]
        · rw [if_pos (show k.val + 1 = (jlab k).val from rfl)]
        · intro k' _ hk'
          rw [if_neg]; intro h; exact hk' (Fin.ext (by simp [jlab] at h; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Fintype.sum_prod_type']
      symm
      apply Fintype.sum_of_injective emb hinj
      · intro x hx
        by_cases h1 : x.val.1 = i ∧ y.val.1 = j ∧ addsJump i j x.val.2.1 y.val.2.1
        · exfalso; apply hx
          obtain ⟨hxi, _, hlt, hne, heq⟩ := h1
          have hpos : 0 < (x.val.2.1 j).val := by
            rcases Nat.eq_zero_or_pos (x.val.2.1 j).val with h0 | h0
            · exact absurd (Fin.ext h0) hne
            · exact h0
          let k0 : Fin m := ⟨(x.val.2.1 j).val - 1, by have := (x.val.2.1 j).isLt; omega⟩
          refine ⟨(k0, x.val.2.2), Subtype.ext ?_⟩
          obtain ⟨⟨x1, x2, x3⟩, _⟩ := x
          simp only [emb] at hxi heq hpos ⊢
          rw [hxi]
          congr 1
          congr 1
          funext k'
          by_cases hk' : k' = j
          · subst hk'; rw [Function.update_self]; exact Fin.ext (by simp [jlab, k0]; omega)
          · rw [Function.update_of_ne hk', heq k' hk']
        · rw [hT x y, if_neg h1]; simp
      · intro p
        simp only [emb]
        rw [hT, hT, if_pos ⟨rfl, hc.1, hjump p.1 _ hy0⟩,
          if_pos ⟨rfl, hc.2.1, by rw [← hc.2.2]; exact hjump p.1 _ hy0⟩]
        simp only [hsel]
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro x _
      rw [hT x y, hT x y']
      by_cases h1 : x.val.1 = i ∧ y.val.1 = j ∧ addsJump i j x.val.2.1 y.val.2.1
      · rw [if_pos h1, if_neg]
        · simp
        · rintro ⟨_, h2, h3⟩
          apply hc
          refine ⟨h1.2.1, h2, ?_⟩
          funext k
          by_cases hk : k = j
          · subst hk
            rw [y.2 k (by rw [h1.2.1]), y'.2 k (by rw [h2])]
          · rw [← h1.2.2.2.2 k hk, h3.2.2 k hk]
      · rw [if_neg h1]; simp
  have h1 := tb_diag j (∑ k, (F k)ᴴ * F k) (Tᴴ * T) hG
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h1
  rw [sq]; exact h1

end L20

namespace L20

section reals
variable {δH δD : ℝ}

lemma hCos_nonneg (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : 0 ≤ hCos δH := by
  unfold hCos; apply div_nonneg <;> linarith

lemma hCos_le (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : hCos δH ≤ 1 - δH / 2 := by
  unfold hCos
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma hCos_ge (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : 1 - δH ≤ hCos δH := by
  unfold hCos
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma one_sub_hCos (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : 1 - hCos δH ≤ δH := by
  have := hCos_ge h0 h1; linarith

lemma hCos_le_one (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : hCos δH ≤ 1 := by
  have := hCos_le h0 h1; linarith

lemma hSin_sq (h0 : 0 ≤ δH) (h1 : δH ≤ 1) : hSin δH ^ 2 ≤ 2 * δH := by
  unfold hSin
  rw [Real.sq_sqrt (by nlinarith [hCos_nonneg h0 h1, hCos_le_one h0 h1])]
  have hc := hCos_nonneg h0 h1
  have hc1 := hCos_le_one h0 h1
  have h2 := one_sub_hCos h0 h1
  nlinarith

lemma hSin_nonneg : 0 ≤ hSin δH := Real.sqrt_nonneg _

lemma sqrt_one_sub_le (h0 : 0 ≤ δD) (h1 : δD ≤ 1) : Real.sqrt (1 - δD) ≤ Real.exp (-δD / 2) := by
  rw [show Real.exp (-δD / 2) = Real.sqrt (Real.exp (-δD / 2) ^ 2) by
    rw [Real.sqrt_sq (Real.exp_pos _).le]]
  apply Real.sqrt_le_sqrt
  rw [← Real.exp_nat_mul]
  have := Real.add_one_le_exp (-δD)
  push_cast
  rw [show (2 : ℝ) * (-δD / 2) = -δD by ring]
  linarith

lemma one_sub_sqrt_le (h0 : 0 ≤ δD) (h1 : δD ≤ 1) : 1 - Real.sqrt (1 - δD) ≤ δD := by
  have : 1 - δD ≤ Real.sqrt (1 - δD) := by
    have h := Real.sqrt_le_sqrt (show (1 - δD) ^ 2 ≤ 1 - δD by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h
  linarith

lemma c_le_exp (h0 : 0 ≤ δH) (h1 : δH ≤ 1) (h2 : 0 ≤ δD) (h3 : δD ≤ 1) :
    hCos δH * Real.sqrt (1 - δD) ≤ Real.exp (-(δH + δD) / 2) := by
  have e1 : hCos δH ≤ Real.exp (-δH / 2) := by
    have := Real.add_one_le_exp (-δH / 2)
    linarith [hCos_le h0 h1]
  have e2 := sqrt_one_sub_le h2 h3
  calc hCos δH * Real.sqrt (1 - δD) ≤ Real.exp (-δH / 2) * Real.exp (-δD / 2) :=
        mul_le_mul e1 e2 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(δH + δD) / 2) := by rw [← Real.exp_add]; ring_nf

lemma c_pow_le (h0 : 0 ≤ δH) (h1 : δH ≤ 1) (h2 : 0 ≤ δD) (h3 : δD ≤ 1) (k : ℕ) :
    (hCos δH * Real.sqrt (1 - δD)) ^ k ≤ Real.exp (-(δH + δD) * (k : ℝ) / 2) := by
  have hc : 0 ≤ hCos δH * Real.sqrt (1 - δD) := mul_nonneg (hCos_nonneg h0 h1) (Real.sqrt_nonneg _)
  calc (hCos δH * Real.sqrt (1 - δD)) ^ k ≤ Real.exp (-(δH + δD) / 2) ^ k :=
        pow_le_pow_left₀ hc (c_le_exp h0 h1 h2 h3) k
    _ = Real.exp (-(δH + δD) * (k : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]; ring_nf

end reals

end L20

namespace L20

lemma corner_norm {a b γ : Type} [Fintype a] [Fintype b] [Fintype γ] (X : Matrix a b ℂ)
    {f : a → γ} {g : b → γ} (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖(pull' f)ᴴ * X * pull' g‖ ≤ ‖X‖ := by
  calc ‖(pull' f)ᴴ * X * pull' g‖ ≤ (‖(pull' f)ᴴ‖ * ‖X‖) * ‖pull' g‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ ≤ (1 * ‖X‖) * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        have h₁ := norm_pull_le_one' hf
        have h₂ := norm_pull_le_one' hg
        gcongr
    _ = ‖X‖ := by ring

lemma fromBlocks_tl {a c : Type} [Fintype a] [Fintype c] (A : Matrix a a ℂ) :
    Matrix.fromBlocks A 0 0 (0 : Matrix c c ℂ) =
      (pull' (Sum.inl : a → Sum a c))ᴴ * A * pull' (Sum.inl : a → Sum a c) := by
  ext (u|u) (v|v) <;> simp [pull', Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma fromBlocks_bl {a c : Type} [Fintype a] [Fintype c] (C : Matrix c a ℂ) :
    Matrix.fromBlocks (0 : Matrix a a ℂ) 0 C (0 : Matrix c c ℂ) =
      (pull' (Sum.inr : c → Sum a c))ᴴ * C * pull' (Sum.inl : a → Sum a c) := by
  ext (u|u) (v|v) <;> simp [pull', Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma fromBlocks_br {a c : Type} [Fintype a] [Fintype c] (D : Matrix c c ℂ) :
    Matrix.fromBlocks (0 : Matrix a a ℂ) 0 0 D =
      (pull' (Sum.inr : c → Sum a c))ᴴ * D * pull' (Sum.inr : c → Sum a c) := by
  ext (u|u) (v|v) <;> simp [pull', Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma norm_le_one_of_isom' {ι κ : Type} [Fintype ι] [Fintype κ] {_ : DecidableEq κ}
    (A : Matrix ι κ ℂ) (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have hh : Aᴴ * A = ((1 : ℝ) : ℂ) • 1 := by rw [h]; simp
  have h2 : ‖A‖ ^ 2 ≤ 1 := norm_sq_le_of_gram A 1 zero_le_one hh
  nlinarith [norm_nonneg A]

section cdn
variable {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "VH" => (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)
local notation "VD" => V0 (stackInput : Matrix (StackRegister n m a) (Bits n) ℂ)

lemma combDiag_norm (hVH : VHᴴ * VH = 1) (h0 : 0 ≤ δH) (h1 : δH ≤ 1) (h2 : 0 ≤ δD) (h3 : δD ≤ 1) :
    ‖combinedDiagonal (n := n) (aH := aH) a δH δD‖ ≤
      (1 - hCos δH) + Real.sqrt δD * hSin δH + (1 - Real.sqrt (1 - δD)) := by
  have hVHn : ‖VH‖ ≤ 1 := norm_le_one_of_isom' _ hVH
  have hVDn : ‖VD‖ ≤ 1 := norm_le_one_of_isom' _ (VD_isom a)
  have hc1 : 0 ≤ 1 - hCos δH := by linarith [hCos_le_one h0 h1]
  have hs1 : 0 ≤ 1 - Real.sqrt (1 - δD) := by
    have : Real.sqrt (1 - δD) ≤ 1 := by
      have := Real.sqrt_le_sqrt (show 1 - δD ≤ 1 by linarith)
      rwa [Real.sqrt_one] at this
    linarith
  have hsplit : combinedDiagonal (n := n) (aH := aH) a δH δD =
      Matrix.fromBlocks ((1 - hCos δH : ℂ) • (VH * VHᴴ)) 0 0 0 +
      Matrix.fromBlocks 0 0 (((Real.sqrt δD * hSin δH : ℝ) : ℂ) • (VD * VHᴴ)) 0 +
      Matrix.fromBlocks 0 0 0 ((1 - Real.sqrt (1 - δD) : ℂ) • (VD * VDᴴ)) := by
    simp only [combinedDiagonal, Matrix.fromBlocks_add]
    simp
  rw [hsplit, fromBlocks_tl, fromBlocks_bl, fromBlocks_br]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · refine (corner_norm _ Sum.inl_injective Sum.inl_injective).trans ?_
    refine (norm_smul_le _ _).trans ?_
    have : ‖(1 - hCos δH : ℂ)‖ = 1 - hCos δH := by
      rw [show (1 - hCos δH : ℂ) = ((1 - hCos δH : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hc1]
    rw [this]
    have hp : ‖VH * VHᴴ‖ ≤ 1 := by
      calc ‖VH * VHᴴ‖ ≤ ‖VH‖ * ‖VHᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = 1 := by ring
    nlinarith
  · refine (corner_norm _ Sum.inr_injective Sum.inl_injective).trans ?_
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hSin_nonneg)]
    have hp : ‖VD * VHᴴ‖ ≤ 1 := by
      calc ‖VD * VHᴴ‖ ≤ ‖VD‖ * ‖VHᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = 1 := by ring
    have := mul_nonneg (Real.sqrt_nonneg δD) (hSin_nonneg (δH := δH))
    nlinarith
  · refine (corner_norm _ Sum.inr_injective Sum.inr_injective).trans ?_
    refine (norm_smul_le _ _).trans ?_
    have : ‖(1 - Real.sqrt (1 - δD) : ℂ)‖ = 1 - Real.sqrt (1 - δD) := by
      rw [show (1 - Real.sqrt (1 - δD) : ℂ) = ((1 - Real.sqrt (1 - δD) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hs1]
    rw [this]
    have hp : ‖VD * VDᴴ‖ ≤ 1 := by
      calc ‖VD * VDᴴ‖ ≤ ‖VD‖ * ‖VDᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by rw [Matrix.l2_opNorm_conjTranspose]; gcongr
        _ = 1 := by ring
    nlinarith

end cdn

end L20

namespace L20

section blocks
variable {n m aH r : ℕ} (a : Fin m → ℕ) (δH δD : ℝ)

local notation "MM" => combinedRotation (n := n) (aH := aH) a δH δD

def Etk (k : Fin m) : Matrix (Bits n) (CombinedPrivate n m aH a) ℂ :=
  fun w z => Et (n := n) (aH := aH) a δH δD (k, w) z

lemma DRdiag_norm (j : Fin r) :
    ‖timeBlock j j (combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD)‖ ≤
      ‖combinedDiagonal (n := n) (aH := aH) a δH δD‖ := by
  refine tb_diag j _ _ (fun x y => ?_)
  simp only [timeBlock]
  rw [DR_eq]
  by_cases h1 : x.val.1 = j <;> by_cases h2 : y.val.1 = j <;>
    by_cases h3 : x.val.2.1 = y.val.2.1 <;> simp [h1, h2, h3]

lemma DRoff_norm (i j : Fin r) (hji : j < i) :
    ‖timeBlock i j (combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD)‖ ≤
      |(hCos δH * Real.sqrt (1 - δD)) ^ (i.val - j.val - 1)| *
        (‖Nm (n := n) (aH := aH) a δH δD‖ * ‖Em (n := n) (aH := aH) a δH δD‖) := by
  have hT := tb_off i j hji.le
    ((((hCos δH * Real.sqrt (1 - δD)) ^ (i.val - j.val - 1) : ℝ) : ℂ) •
      (Complex.I • (Nm (n := n) (aH := aH) a δH δD * Em (n := n) (aH := aH) a δH δD)))
    (timeBlock i j (combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD)) (fun x y => by
      simp only [timeBlock]
      rw [DR_eq]
      by_cases h1 : x.val.1 = i
      · by_cases h2 : y.val.1 = j
        · by_cases h3 : x.val.2.1 = y.val.2.1
          · simp only [h1, h2, h3, true_and, and_self, if_true, if_neg (ne_of_gt hji), if_pos hji]
            simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Nm, Em]
          · simp [h3]
        · simp [h2]
      · simp [h1])
  refine hT.trans ?_
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_I, one_mul]
  exact Matrix.l2_opNorm_mul _ _

lemma DJ_norm (i j : Fin r) (hji : j < i) :
    ‖timeBlock i j (combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD)‖ ^ 2 ≤
      ‖∑ k : Fin m, ((((hCos δH * Real.sqrt (1 - δD)) ^ (i.val - j.val - 1) : ℝ) : ℂ) •
        (Complex.I • (Nm (n := n) (aH := aH) a δH δD * Etk (n := n) (aH := aH) a δH δD k)))ᴴ *
        ((((hCos δH * Real.sqrt (1 - δD)) ^ (i.val - j.val - 1) : ℝ) : ℂ) •
        (Complex.I • (Nm (n := n) (aH := aH) a δH δD * Etk (n := n) (aH := aH) a δH δD k)))‖ := by
  refine tb_jump i j hji _ _ (fun x y => ?_)
  simp only [timeBlock]
  rw [DJ_eq]
  by_cases h1 : x.val.1 = i
  · by_cases h2 : y.val.1 = j
    · simp only [h1, h2, eq_self_iff_true, and_self, if_true, true_and]
      by_cases h3 : addsJump i j x.val.2.1 y.val.2.1
      · rw [if_pos h3, if_pos h3]
        simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Nm, Etk, Et]
        rw [Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
      · rw [if_neg h3, if_neg h3]
    · simp [h2]
  · simp [h1]

lemma Etk_sum : ∑ k : Fin m, (Etk (n := n) (aH := aH) a δH δD k)ᴴ * Etk (n := n) (aH := aH) a δH δD k =
    (Et (n := n) (aH := aH) a δH δD)ᴴ * Et (n := n) (aH := aH) a δH δD := by
  ext z z'
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Etk]

end blocks

end L20

namespace L20

lemma sumF_norm {n m aH : ℕ} (a : Fin m → ℕ) (δH δD : ℝ) (p : ℕ)
    (hVH : (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ)ᴴ *
      (hEmbedding : Matrix (Sum (Bits aH) (Bits aH)) (Bits n) ℂ) = 1) (hδD : 0 ≤ δD)
    (hpad : ∀ j, (padding n (a j))ᴴ * padding n (a j) = 1) :
    ‖∑ k : Fin m, ((((hCos δH * Real.sqrt (1 - δD)) ^ p : ℝ) : ℂ) •
        (Complex.I • (Nm (n := n) (aH := aH) a δH δD * Etk (n := n) (aH := aH) a δH δD k)))ᴴ *
        ((((hCos δH * Real.sqrt (1 - δD)) ^ p : ℝ) : ℂ) •
        (Complex.I • (Nm (n := n) (aH := aH) a δH δD * Etk (n := n) (aH := aH) a δH δD k)))‖ ≤
      ((hCos δH * Real.sqrt (1 - δD)) ^ p) ^ 2 * ((hSin δH) ^ 2 + (hCos δH) ^ 2 * δD) := by
  set cp := (hCos δH * Real.sqrt (1 - δD)) ^ p with hcp
  set s := (hSin δH) ^ 2 + (hCos δH) ^ 2 * δD with hs
  have hs0 : 0 ≤ s := by positivity
  have hF : ∀ k : Fin m, ((cp : ℂ) • (Complex.I • (Nm (n := n) (aH := aH) a δH δD *
      Etk (n := n) (aH := aH) a δH δD k)))ᴴ * ((cp : ℂ) • (Complex.I • (Nm (n := n) (aH := aH) a δH δD *
      Etk (n := n) (aH := aH) a δH δD k))) =
      ((cp ^ 2 * s : ℝ) : ℂ) • ((Etk (n := n) (aH := aH) a δH δD k)ᴴ * Etk (n := n) (aH := aH) a δH δD k) := by
    intro k
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (Etk (n := n) (aH := aH) a δH δD k)ᴴ * (Nm (n := n) (aH := aH) a δH δD)ᴴ *
        (Nm (n := n) (aH := aH) a δH δD * Etk (n := n) (aH := aH) a δH δD k) =
        (Etk (n := n) (aH := aH) a δH δD k)ᴴ * ((Nm (n := n) (aH := aH) a δH δD)ᴴ *
        Nm (n := n) (aH := aH) a δH δD) * Etk (n := n) (aH := aH) a δH δD k by
      simp only [Matrix.mul_assoc]]
    rw [Nm_gram a δH δD hVH hδD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    rw [real_star, Complex.star_def, Complex.conj_I]
    rw [hs]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hF k), ← Finset.smul_sum, Etk_sum]
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hEt : ‖(Et (n := n) (aH := aH) a δH δD)ᴴ * Et (n := n) (aH := aH) a δH δD‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    have h := norm_sq_le_of_gram (Et (n := n) (aH := aH) a δH δD)ᴴ 1 zero_le_one (Et_gram a δH δD hpad)
    rw [Matrix.l2_opNorm_conjTranspose] at h
    nlinarith [norm_nonneg (Et (n := n) (aH := aH) a δH δD)]
  have : 0 ≤ cp ^ 2 * s := by positivity
  nlinarith

end L20

open L20 in
theorem solution : ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (n m aH : ℕ) (a : Fin m → ℕ), 0 < m → n ≤ aH → (∀ j, n ≤ a j) →
      0 < aH → (∀ j, 0 < a j) →
      ∀ (H : Op (Bits n)) (L : Fin m → Op (Bits n))
        (αH : ℝ) (α : Fin m → ℝ) (OH : Op (Bits aH)) (OL : ∀ j, Op (Bits (a j))),
        Hᴴ = H → exactAccess H αH OH (padding n aH) (padding n aH) →
        (∀ j, exactAccess (L j) (α j) (OL j) (padding n (a j)) (padding n (a j))) →
        ∀ (t : ℝ) (r : ℕ), 0 < t → 0 < r → 2 * (t * normalization αH α) ≤ r →
        let δH := αH*t/r
        let δD := dissipativeNormalization α*t/r
        let δL := t * normalization αH α / r
        let M := combinedRotation (n := n) (aH := aH) a δH δD
        let O := combinedOracle (n := n) a α OH OL
        let A := privateRotation (r := r) M
        let U := restrictedOracle (r := r) (m := m) O
        let P := jumpProjection (r := r) (m := m) (combinedP (n := n) (aH := aH) a)
        let DR := combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD
        let DJ := combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD
        (∀ (x : Private r m (CombinedPrivate n m aH a))
            (y : Valid r m (CombinedPrivate n m aH a)),
          ¬ valid x → globalRotation M (.inr x) (.inr y.val) = 0) ∧
        (∀ (x : Private r m (CombinedPrivate n m aH a))
            (y : Valid r m (CombinedPrivate n m aH a)),
          ¬ valid x → globalOracle O x y.val = 0) ∧
        A = Complex.I • (1-P-DR-DJ) ∧
        A*U = (Complex.I • (1-P-DR-DJ))*U ∧ P*U*P = 0 ∧
        (∀ x y : Valid r m (CombinedPrivate n m aH a), x.val.1 = y.val.1 →
          DR x y = if x.val.2.1 = y.val.2.1 then
            combinedDiagonal a δH δD x.val.2.2 y.val.2.2 else 0) ∧
        (∀ j : Fin r, timeBlock j j DJ = 0 ∧ spectral (timeBlock j j DR) ≤ C0*δL) ∧
        (∀ i j : Fin r, i < j → timeBlock i j DR = 0 ∧ timeBlock i j DJ = 0) ∧
        (∀ i j : Fin r, j < i →
          spectral (timeBlock i j DR) ≤
            C0 * δL * Real.exp (-δL*((i.val-j.val-1 : ℕ) : ℝ)/2) ∧
          spectral (timeBlock i j DJ) ≤
            C0 * Real.sqrt δL * Real.exp (-δL*((i.val-j.val-1 : ℕ) : ℝ)/2)) ∧
        (∀ x y : Valid r m (CombinedPrivate n m aH a),
          DR x y ≠ 0 → y.val.1 ≤ x.val.1 ∧ x.val.2.1 = y.val.2.1) ∧
        (∀ x y : Valid r m (CombinedPrivate n m aH a),
          DJ x y ≠ 0 → addsJump x.val.1 y.val.1 x.val.2.1 y.val.2.1) := by
  refine ⟨4, by norm_num, ?_⟩
  intro n m aH a hm hnaH hna haH ha H L αH α OH OL hH hAH hAL t r ht hr hrt
  intro δH δD δL M O A U P DR DJ
  obtain ⟨hαH, _, _, hpadH, _⟩ := hAH
  have hpad : ∀ j, (padding n (a j))ᴴ * padding n (a j) = 1 := fun j => (hAL j).2.2.2.1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hD0 : 0 ≤ dissipativeNormalization α := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hδH0 : 0 ≤ δH := by
    show 0 ≤ αH * t / r; positivity
  have hδD0 : 0 ≤ δD := by
    show 0 ≤ dissipativeNormalization α * t / r; positivity
  have hδL : δL = δH + δD := by
    show t * normalization αH α / r = αH * t / r + dissipativeNormalization α * t / r
    unfold normalization; ring
  have hδL1 : 2 * δL ≤ 1 := by
    show 2 * (t * normalization αH α / r) ≤ 1
    rw [mul_div_assoc', div_le_one hr0]; exact hrt
  have hδH1 : δH ≤ 1 := by linarith
  have hδD1 : δD ≤ 1 := by linarith
  have hVH := VH_isom (n := n) (aH := aH) hpadH
  have h3 : A = Complex.I • (1 - P - DR - DJ) := by
    ext x y; exact key_entry a δH δD x y
  refine ⟨fun x y hx => valid_out a δH δD x y hx, fun x y hx => oracle_out a O x y hx, h3,
    by rw [h3], PUP a O ⟨OH, stackOracle a α OL, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    show combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD x y = _
    rw [DR_eq]
    by_cases h : x.val.2.1 = y.val.2.1 <;> simp [h, hxy]
  · intro j
    constructor
    · ext x y
      simp only [timeBlock, Matrix.zero_apply]
      split_ifs with h
      · show combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD x y = 0
        rw [DJ_eq, if_neg (fun hj => by rw [h.1, h.2] at hj; exact lt_irrefl _ hj.1)]
      · rfl
    · show ‖timeBlock j j (combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD)‖ ≤ 4 * δL
      refine (DRdiag_norm a δH δD j).trans ((combDiag_norm a δH δD hVH hδH0 hδH1 hδD0 hδD1).trans ?_)
      have e1 := one_sub_hCos hδH0 hδH1
      have e2 := one_sub_sqrt_le hδD0 hδD1
      have e3 : Real.sqrt δD * hSin δH ≤ δD + δH := by
        have hs := hSin_sq hδH0 hδH1
        have hsq : (Real.sqrt δD * hSin δH) ^ 2 ≤ (δD + δH) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hδD0]; nlinarith
        exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hSin_nonneg)
          (by linarith) (by norm_num)).mp hsq
      rw [hδL]; linarith
  · intro i j hij
    constructor
    · ext x y
      simp only [timeBlock, Matrix.zero_apply]
      split_ifs with h
      · show combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD x y = 0
        rw [DR_eq, h.1, h.2, if_neg (ne_of_lt hij), if_neg (not_lt.mpr hij.le)]
        split_ifs <;> rfl
      · rfl
    · ext x y
      simp only [timeBlock, Matrix.zero_apply]
      split_ifs with h
      · show combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD x y = 0
        rw [DJ_eq, if_neg (fun hj => by rw [h.1, h.2] at hj; exact absurd hj.1 (not_lt.mpr hij.le))]
      · rfl
  · intro i j hji
    set p := i.val - j.val - 1 with hp
    have hcp := c_pow_le hδH0 hδH1 hδD0 hδD1 p
    rw [← hδL] at hcp
    have hc0 : 0 ≤ (hCos δH * Real.sqrt (1 - δD)) ^ p :=
      pow_nonneg (mul_nonneg (hCos_nonneg hδH0 hδH1) (Real.sqrt_nonneg _)) p
    have hs : (hSin δH) ^ 2 + (hCos δH) ^ 2 * δD ≤ 2 * δL := by
      have := hSin_sq hδH0 hδH1
      have hc1 := hCos_le_one hδH0 hδH1
      have hc0' := hCos_nonneg hδH0 hδH1
      have hc2 : hCos δH ^ 2 ≤ 1 := by nlinarith
      have : (hCos δH) ^ 2 * δD ≤ δD := by nlinarith [mul_le_mul_of_nonneg_right hc2 hδD0]
      rw [hδL]; linarith
    constructor
    · show ‖timeBlock i j (combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD)‖ ≤ 4 * δL * Real.exp (-δL * (p : ℝ) / 2)
      refine (DRoff_norm a δH δD i j hji).trans ?_
      rw [abs_of_nonneg hc0]
      have hN := norm_sq_le_of_gram (Nm (n := n) (aH := aH) a δH δD) _ (by positivity)
        (Nm_gram a δH δD hVH hδD0)
      have hE := norm_sq_le_of_gram (Em (n := n) (aH := aH) a δH δD)ᴴ _ (by
        have := hSin_nonneg (δH := δH); nlinarith) (Em_gram a δH δD hVH hδD0 hδD1)
      rw [Matrix.l2_opNorm_conjTranspose] at hE
      have hE' : (1 - δD) * hSin δH ^ 2 + δD ≤ 2 * δL := by
        have := hSin_sq hδH0 hδH1
        have : (1 - δD) * hSin δH ^ 2 ≤ hSin δH ^ 2 := by nlinarith [sq_nonneg (hSin δH)]
        rw [hδL]; linarith
      have hNE : ‖Nm (n := n) (aH := aH) a δH δD‖ * ‖Em (n := n) (aH := aH) a δH δD‖ ≤ 2 * δL := by
        nlinarith [sq_nonneg (‖Nm (n := n) (aH := aH) a δH δD‖ - ‖Em (n := n) (aH := aH) a δH δD‖)]
      have hex := Real.exp_pos (-δL * (p : ℝ) / 2)
      have hL0 : 0 ≤ δL := by rw [hδL]; linarith
      nlinarith [norm_nonneg (Nm (n := n) (aH := aH) a δH δD), norm_nonneg (Em (n := n) (aH := aH) a δH δD)]
    · show ‖timeBlock i j (combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD)‖ ≤
        4 * Real.sqrt δL * Real.exp (-δL * (p : ℝ) / 2)
      have h1 := (DJ_norm a δH δD i j hji).trans (sumF_norm a δH δD p hVH hδD0 hpad)
      have hL0 : 0 ≤ δL := by rw [hδL]; linarith
      have hex := Real.exp_pos (-δL * (p : ℝ) / 2)
      have hsq : ‖timeBlock i j (combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD)‖ ^ 2 ≤
          (4 * Real.sqrt δL * Real.exp (-δL * (p : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL0]
        have : ((hCos δH * Real.sqrt (1 - δD)) ^ p) ^ 2 ≤ Real.exp (-δL * (p : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ hc0 hcp 2
        nlinarith [sq_nonneg (Real.exp (-δL * (p : ℝ) / 2))]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq
  · intro x y h
    change combinedDeltaR (n := n) (aH := aH) (r := r) a δH δD x y ≠ 0 at h
    rw [DR_eq] at h
    split_ifs at h with h1 h2 h3
    · exact ⟨le_of_eq h2.symm, h1⟩
    · exact ⟨le_of_lt h3, h1⟩
    · exact absurd rfl h
    · exact absurd rfl h
  · intro x y h
    change combinedDeltaJ (n := n) (aH := aH) (r := r) a δH δD x y ≠ 0 at h
    rw [DJ_eq] at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
