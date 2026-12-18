-- Prove2me | solution 1 for SubmodGAPRandOrder.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:47:41.681185+00:00
-- url     : https://prove2.me/submissions/6e4e3bd8-aefb-48cd-be1f-ab7e5f9b7868

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open SubmodGAPRandOrder Finset
private abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
private lemma swap_reveal {n : ℕ} (π : PermN n) (k a : Fin n) (L : ℕ)
    (hk : k.val < L) (ha : a.val < L) :
    revealed (π * Equiv.swap k a) L = revealed π L := by
  classical
  have pres (i : Fin n) : (Equiv.swap k a i).val < L ↔ i.val < L := by
    by_cases e : i = k
    · subst i; simp [hk,ha]
    by_cases e' : i = a
    · subst i; simp [hk,ha]
    simp [Equiv.swap_apply_of_ne_of_ne e e']
  ext x
  simp only [revealed,mem_image,mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(pres i).mpr hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Equiv.swap k a i,(pres i).mpr hi,by simp⟩

private lemma prefix_bound {n : ℕ} (k : Fin n) (g : PermN n → ℝ) (w : Finset (Fin n) → Fin n → ℝ)
    (B : ℝ) (hg : ∀ π, 0 ≤ g π)
    (hinv : ∀ π a, a ≤ k → g (π * Equiv.swap k a) = g π)
    (hbound : ∀ Q, ∑ i ∈ Q, w Q i ≤ B) :
    (∑ π, g π * w (revealed π (k.val+1)) (π k)) ≤
      (B / (k.val+1)) * ∑ π, g π := by
  classical
  let T := Iic k
  let Q (π : PermN n) := revealed π (k.val+1)
  have hQ (π : PermN n) : Q π = T.image π := by
    unfold Q revealed T
    apply congrArg (Finset.image π)
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_Iic,Nat.lt_succ_iff]
    rfl
  have hsym (a : Fin n) (ha : a ∈ T) :
      (∑ π, g π * w (Q π) (π k)) = ∑ π, g π * w (Q π) (π a) := by
    let E := Equiv.mulRight (Equiv.swap k a)
    have hh := Equiv.sum_comp E (fun π : PermN n => g π * w (Q π) (π k))
    rw [←hh]
    apply sum_congr rfl
    intro π _
    change g (π * Equiv.swap k a) * w (revealed (π * Equiv.swap k a) _) ((π * Equiv.swap k a) k) = _
    have ha' : a ≤ k := mem_Iic.mp ha
    rw [hinv _ _ ha',swap_reveal π k a _ (by omega) (by exact Nat.lt_succ_of_le ha')]
    simp [Q]
  have hh : (∑ a ∈ T, ∑ π, g π * w (Q π) (π k)) ≤ ∑ π, g π * B := by
    calc
      _ = ∑ a ∈ T, ∑ π, g π * w (Q π) (π a) := sum_congr rfl fun a ha => hsym a ha
      _ = ∑ π, g π * ∑ i ∈ Q π, w (Q π) i := by
        rw [sum_comm]
        apply sum_congr rfl
        intro π _
        rw [mul_sum, hQ, sum_image π.injective.injOn]
      _ ≤ _ := sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hbound _) (hg π)
  have hcard : T.card = k.val+1 := Fin.card_Iic k
  simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_add,Nat.cast_one,←sum_mul] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa [mul_comm,Q] using hh

private lemma sum_mass {D : Type} [Fintype D] (P : PMF D) : ∑ d, (P d).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [←ENNReal.toReal_sum (fun d _ => P.apply_ne_top d),h,ENNReal.toReal_one]

private lemma draw_prod {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (f : Fin n → Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * ∏ i, f i (o i)) =
      ∏ i, ∑ d, (P i d).toReal * f i d := by
  simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (d : Option D) => (P i d).toReal * f i d)).symm

private lemma draw_one {n : ℕ} {D : Type} [Fintype D] (P : Fin n → PMF (Option D))
    (k : Fin n) (f : Option D → ℝ) :
    (∑ o, (drawDist P o).toReal * f (o k)) = ∑ d, (P k d).toReal * f d := by
  have h := draw_prod P (fun i d => if i = k then f d else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  have eq (i : Fin n) : (∑ d, (P i d).toReal * (if i=k then f d else 1)) =
      if i=k then ∑ d, (P i d).toReal*f d else 1 := by
    split <;> simp_all [sum_mass]
  simp only [eq,Fintype.prod_ite_eq']

private lemma run_mass {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (π : Equiv.Perm (Fin n)) (b : Bool) (o : Fin n → Option D) :
    runDist P (π,b,o) = PMF.uniformOfFintype _ π * (PMF.uniformOfFintype Bool b * drawDist (P π) o) := by
  classical
  simp [runDist, PMF.pure_apply, Prod.ext_iff, mul_ite]
  rw [Finset.sum_eq_single π]
  · cases b <;> simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp


private lemma average {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (f : Equiv.Perm (Fin n) → (Fin n → Option D) → ℝ) :
    SubmodGAPRandOrder.expect (runDist P) (fun r => f r.1 r.2.2) =
      ((Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹) * ∑ π, ∑ o, (drawDist (P π) o).toReal * f π o := by
  classical
  simp only [SubmodGAPRandOrder.expect,Fintype.sum_prod_type,Fintype.sum_bool,run_mass,
    PMF.uniformOfFintype_apply,Fintype.card_bool,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro o _
  ring

private lemma prob_avg {n : ℕ} {D : Type} [Fintype D] (P : PermN n → Fin n → PMF (Option D))
    (A : PermN n → (Fin n → Option D) → Prop) [∀ π o, Decidable (A π o)] :
    prob (runDist P) (fun r => A r.1 r.2.2) =
      ((Fintype.card (PermN n):ℝ)⁻¹) * ∑ π, ∑ o, (drawDist (P π) o).toReal * (if A π o then 1 else 0) := by
  classical
  rw [←average]
  simp [prob,SubmodGAPRandOrder.expect,mul_ite]
  apply sum_congr rfl
  intro i _
  by_cases hi : A i.1 i.2.2 <;> simp [hi]

private noncomputable def law {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (Q : Finset (Fin n)) (i : Fin n) :=
  (sub G Q).bind (fun x => selectOpt (fun j => x (i,j)))

private lemma col_bound {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p) (β : ℝ)
    (hs : IsMatchApproxSubroutine sub β) (Q : Finset (Fin n)) (v : Fin p) :
    ∑ i ∈ Q, (law G sub Q i (some v)).toReal ≤ 1 := by
  classical
  have he : ∑ i ∈ Q, law G sub Q i (some v) ≤ 1 := by
    simp only [law,PMF.bind_apply,←Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [←(sub G Q).tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ∈ (sub G Q).support
    · have hf := (hs.2 G Q).1 x hx
      have hid (i : Fin n) : selectOpt (fun d => x (i,d)) (some v) = ENNReal.ofReal (x (i,v)) := by
        simp [selectOpt,show (∀ d,0 ≤ x (i,d)) ∧ ∑ d, x (i,d) ≤ 1 from ⟨fun d => hf.1 _,hf.2.2.1 i⟩]
      simp_rw [hid]
      rw [←mul_sum]
      apply mul_le_of_le_one_right' 
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hf.1 _),←ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact (sum_le_univ_sum_of_nonneg (fun i => hf.1 (i,v))).trans (hf.2.2.2 v)
    · have hz : sub G Q x = 0 := by simpa [PMF.mem_support_iff] using hx
      simp [hz]
  simpa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top _ _)] using ENNReal.toReal_mono ENNReal.one_ne_top he

private noncomputable def miss {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (v : Fin p) (π : PermN n) (k : ℕ) : ℝ :=
  if h : k < n then 1 - (law G sub (revealed π (k+1)) (π ⟨k,h⟩) (some v)).toReal else 1

private lemma miss_nn {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (v : Fin p) (π : PermN n) (k : ℕ) : 0 ≤ miss G sub v π k := by
  unfold miss
  split
  · apply sub_nonneg.mpr
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (law G sub (revealed π (k+1)) (π ⟨k,by assumption⟩)) (some v))
  · norm_num

private lemma surv {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p) (β : ℝ)
    (hs : IsMatchApproxSubroutine sub β) (v : Fin p) (L : ℕ) (hL : L ≤ n)
    (g : PermN n → ℝ) (hg : ∀ π, 0 ≤ g π)
    (hinv : ∀ π (k a : Fin n), k.val < L → a ≤ k → g (π * Equiv.swap k a) = g π)
    (t : ℕ) (ht : t ≤ L) :
    (∏ k ∈ Ico t L, (1 - 1/((k:ℝ)+1))) * (∑ π, g π) ≤
      ∑ π, g π * ∏ k ∈ Ico t L, miss G sub v π k := by
  classical
  induction ht using Nat.decreasingInduction with
  | self => simp
  | of_succ t ht ih =>
    let k : Fin n := ⟨t,by omega⟩
    let later (π : PermN n) := ∏ u ∈ Ico (t+1) L, miss G sub v π u
    let W (π : PermN n) := g π * later π
    have hW π : 0 ≤ W π := mul_nonneg (hg _) (prod_nonneg (fun _ _ => miss_nn ..))
    have hsym π (a : Fin n) (ha : a ≤ k) : W (π * Equiv.swap k a) = W π := by
      unfold W later
      rw [hinv _ _ _ ht ha]
      congr 1
      apply prod_congr rfl
      intro u hu
      have hu' := mem_Ico.mp hu
      have hh : u < n := by omega
      have hk' : k.val < u := by dsimp [k];omega
      have ha' : a.val < u := lt_of_le_of_lt ha hk'
      simp [miss,hh,swap_reveal π k a (u+1) (by omega) (by omega), Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (show (⟨u,hh⟩ : Fin n) ≠ k by intro e; have := congrArg Fin.val e; simp_all)
          (show (⟨u,hh⟩ : Fin n) ≠ a by intro e; have := congrArg Fin.val e; simp_all)]
    have hb := prefix_bound k W (fun Q i => (law G sub Q i (some v)).toReal) 1 hW hsym (col_bound G sub β hs · v)
    have hfactor : 0 ≤ (1 - 1/((t:ℝ)+1)) := by
      rw [sub_nonneg,div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hi := mul_le_mul_of_nonneg_left ih hfactor
    rw [←mul_assoc] at hi
    rw [prod_eq_prod_Ico_succ_bot ht]
    apply hi.trans
    change (1 - 1 / ((t:ℝ)+1)) * (∑ π, W π) ≤ _
    simp_rw [prod_eq_prod_Ico_succ_bot ht (miss G sub v _)]
    have rhs : (∑ π, g π * (miss G sub v π t * later π)) =
        (∑ π, W π) - ∑ π, W π * (law G sub (revealed π (t+1)) (π k) (some v)).toReal := by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro π _
      simp only [miss, dif_pos (lt_of_lt_of_le ht hL),W,k]
      ring
    rw [rhs]
    change (∑ π, W π * (law G sub (revealed π (t+1)) (π k) (some v)).toReal) ≤
      1 / ((t:ℝ)+1) * ∑ π, W π at hb
    linarith

private lemma free_of_miss {n p : ℕ} (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p))
    (v : Fin p) (s : ℕ) (h : ∀ k : Fin n, t ≤ k.val → k.val < s → o k ≠ some v) :
    ∀ e ∈ alg3State t π o s, e.2 ≠ v := by
  induction s with
  | zero => simp [alg3State]
  | succ s ih =>
    have old := ih (fun k hk hk' => h k hk (by omega))
    rw [alg3State]
    split
    next hs =>
      unfold alg3Step
      split
      next j hj =>
        have hv : j ≠ v := by
          intro eq; subst j
          unfold tentAgent at hj
          split at hj
          next ht => exact h ⟨s,hs⟩ ht (Nat.lt_succ_self _) hj
          next => contradiction
        split
        · simpa [hv] using And.intro hv old
        · exact old
      next => exact old
    next => exact old

private lemma avoid_mass {D : Type} [Fintype D] [DecidableEq D] (P : PMF D) (v : D) :
    (∑ d, (P d).toReal * (if d = v then 0 else 1)) = 1 - (P v).toReal := by
  have h := sum_mass P
  rw [←sum_erase_add _ _ (mem_univ v)] at h
  rw [←sum_erase_add _ _ (mem_univ v)]
  simp only [if_true,mul_zero,add_zero]
  rw [←h,add_sub_cancel_right]
  apply sum_congr rfl
  intro i hi
  simp [(mem_erase.mp hi).1,sum_mass]

private lemma prefix_draws {n p : ℕ} (G : MatchingInstance n p) (sub : MatchSubroutine n p)
    (t L : ℕ) (hL : L ≤ n) (v : Fin p) (π : PermN n) :
    (∑ o, (drawDist (matchDraw G sub t π) o).toReal *
      (if ∀ k : Fin n, t ≤ k.val → k.val < L → o k ≠ some v then 1 else 0)) =
      ∏ k ∈ Ico t L, miss G sub v π k := by
  classical
  let P := matchDraw G sub t π
  let F (k : Fin n) (d : Option (Fin p)) : ℝ :=
    if t ≤ k.val ∧ k.val < L ∧ d = some v then 0 else 1
  have ind (o : Fin n → Option (Fin p)) :
      (if ∀ k : Fin n, t ≤ k.val → k.val < L → o k ≠ some v then (1:ℝ) else 0) = ∏ k, F k (o k) := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro k _
      simp [F, not_and.mpr (fun ht => not_and.mpr (fun hL => h k ht hL))]
    next h =>
      push Not at h
      obtain ⟨k,hk,hl,he⟩ := h
      exact (prod_eq_zero (mem_univ k) (by simp [F,hk,hl,he])).symm
  simp_rw [ind,draw_prod]
  have factor (k : Fin n) :
      (∑ d, ((P k) d).toReal * F k d) =
      if k.val ∈ Ico t L then miss G sub v π k.val else 1 := by
    by_cases hk : k.val ∈ Ico t L
    · obtain ⟨ht,hl⟩ := mem_Ico.mp hk
      simp only [F,ht,hl,true_and,if_pos hk,avoid_mass]
      simp [P,matchDraw,ht,miss,k.isLt,law]
    · have h := mt mem_Ico.mpr hk
      have hF d : F k d = 1 := if_neg (fun hc => h ⟨hc.1,hc.2.1⟩)
      simp only [hF,mul_one,sum_mass,if_neg hk]
  change (∏ k, ∑ d, ((P k) d).toReal * F k d) = _
  simp_rw [factor,←prod_filter]
  let R := univ.filter (fun k : Fin n => k.val ∈ Ico t L)
  have him : R.image Fin.val = Ico t L := by
    ext u
    simp only [R,mem_image,mem_filter,mem_univ,true_and,mem_Ico]
    constructor
    · rintro ⟨k,h,rfl⟩;exact h
    · rintro ⟨ht,hl⟩;exact ⟨⟨u,by omega⟩,⟨ht,hl⟩,rfl⟩
  change (∏ k ∈ R, miss G sub v π k.val) = _
  rw [←him,prod_image Fin.val_injective.injOn]

theorem solution {n p : ℕ} (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hmsub : IsMatchApproxSubroutine msub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = ℓ - 1) (v : Fin p) :
    (∏ k ∈ Finset.Ico (t + 1) ℓ, (1 - (1 : ℝ) / k)) *
        prob (matchRunDist G msub t) (fun r => revealed r.1 (ℓ - 1) = Q) ≤
      prob (matchRunDist G msub t)
        (fun r => (∀ e ∈ alg3State t r.1 r.2.2 (ℓ - 1), e.2 ≠ v) ∧
          revealed r.1 (ℓ - 1) = Q) := by
  classical
  let L := ℓ-1
  have hL : L ≤ n := by dsimp [L]; omega
  have ht : t ≤ L := by dsimp [L]; omega
  let g (π : PermN n) : ℝ := if revealed π L = Q then 1 else 0
  have bound := surv G msub β hmsub v L hL g (fun π => by dsimp [g]; split <;> norm_num)
    (fun π k a hk ha => by simp only [g,swap_reveal π k a L hk (lt_of_le_of_lt ha hk)]) t ht
  let P := matchDraw G msub t
  let p (π : PermN n) (o : Fin n → Option (Fin p)) := (drawDist (P π) o).toReal
  have joint (π : PermN n) : g π * (∏ k ∈ Ico t L, miss G msub v π k) ≤
      ∑ o, p π o * (if (∀ e ∈ alg3State t π o L, e.2 ≠ v) ∧ revealed π L = Q then 1 else 0) := by
    rw [←prefix_draws G msub t L hL v π]
    by_cases h : revealed π L = Q
    · simp only [g,if_pos h,one_mul,h,and_true]
      apply sum_le_sum
      intro o _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      split
      next ho => rw [if_pos (free_of_miss _ _ _ _ _ ho)]
      next => split <;> norm_num
    · simp [g,h]
  have hp : (∏ k ∈ Ico (t+1) ℓ, (1-(1:ℝ)/k)) = ∏ k ∈ Ico t L, (1-1/((k:ℝ)+1)) := by
    have h := prod_Ico_add' (fun k : ℕ => 1-(1:ℝ)/k) t L 1
    simpa [L,show ℓ-1+1 = ℓ by omega] using h.symm
  unfold matchRunDist
  rw [prob_avg (A := fun π _ => revealed π L = Q),
      prob_avg (A := fun π o => (∀ e ∈ alg3State t π o L, e.2 ≠ v) ∧ revealed π L = Q)]
  simp_rw [←sum_mul,sum_mass,one_mul]
  rw [hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound.trans (sum_le_sum fun π _ => joint π)) (by positivity)
