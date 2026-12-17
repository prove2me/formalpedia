-- Prove2me | solution 1 for SubmodGAPRandOrder.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:10.154176+00:00
-- url     : https://prove2.me/submissions/02e9b031-5a9b-429b-9a86-ba4d6454a8b3

import Definitions.hex_62.hex_a8.Def_SubmodGAPRandOrder_Algorithms
import Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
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

private noncomputable def law {n m : ℕ} (I : Instance n m) (sub : Subroutine n m)
    (Q : Finset (Fin n)) (i : Fin n) :=
  (sub I Q).bind (fun x => selectOpt (fun j => x (i,j)))

private lemma cost_bound {n m : ℕ} (I : Instance n m) (sub : Subroutine n m) (β : ℝ)
    (hs : IsApproxSubroutine sub β) (Q : Finset (Fin n)) (j : Fin m) :
    ∑ i ∈ Q, I.c i j * (law I sub Q i (some j)).toReal ≤ I.B j := by
  classical
  let μ := sub I Q
  have he : ∑ i ∈ Q, ENNReal.ofReal (I.c i j) * law I sub Q i (some j) ≤ ENNReal.ofReal (I.B j) := by
    unfold law
    simp only [PMF.bind_apply,←ENNReal.tsum_mul_left,←mul_assoc]
    rw [←Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    calc
      _ ≤ ∑' x, μ x * ENNReal.ofReal (I.B j) := by
        apply ENNReal.tsum_le_tsum
        intro x
        by_cases hx : x ∈ μ.support
        · have hf := (hs.2 I Q).1 x hx
          have hid (i : Fin n) : selectOpt (fun d => x (i,d)) (some j) = ENNReal.ofReal (x (i,j)) := by
            simp [selectOpt,show (∀ d,0 ≤ x (i,d)) ∧ ∑ d, x (i,d) ≤ 1 from ⟨fun d => hf.1 _,hf.2.2.2 i⟩]
          simp only [hid,mul_right_comm, mul_comm (ENNReal.ofReal _) (sub I Q x),mul_assoc]
          change ∑ i ∈ Q, μ x * _ ≤ _
          rw [←mul_sum]
          apply mul_le_mul_right (a := μ x)
          simp_rw [mul_comm (ENNReal.ofReal (x (_, j))) (ENNReal.ofReal (I.c _ j))]
          simp_rw [←ENNReal.ofReal_mul (I.c_nonneg _ _)]
          rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (I.c_nonneg _ _) (hf.1 _))]
          apply ENNReal.ofReal_le_ofReal
          exact (sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (I.c_nonneg i j) (hf.1 _))).trans (hf.2.2.1 j)
        · have hz : sub I Q x = 0 := by simpa [PMF.mem_support_iff,μ] using hx
          simp [μ,hz]
      _ = _ := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  simpa [ENNReal.toReal_sum,ENNReal.toReal_mul,ENNReal.toReal_ofReal (I.B_pos _).le,
    ENNReal.toReal_ofReal (I.c_nonneg _ _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)] using h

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

theorem solution {n m : ℕ} (I : Instance n m) (sub : Subroutine n m) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsub : IsApproxSubroutine sub β) (t ℓ : ℕ)
    (hℓ : t + 1 ≤ ℓ ∧ ℓ ≤ n) (Q : Finset (Fin n)) (hQ : Q.card = ℓ - 1) (j : Fin m) :
    prob (gapRunDist I sub t)
        (fun r => I.B j < tentLoad I t r.1 r.2.2 j (ℓ - 1) ∧ revealed r.1 (ℓ - 1) = Q) ≤
      (∑ k ∈ Finset.Ico (t + 1) ℓ, (1 : ℝ) / k) *
        prob (gapRunDist I sub t) (fun r => revealed r.1 (ℓ - 1) = Q) := by
  classical
  let L := ℓ-1
  let P := gapDraw I sub t
  let g (π : PermN n) : ℝ := if revealed π L = Q then 1 else 0
  let R : Finset (Fin n) := univ.filter (fun k => k.val < L)
  let w (Q' : Finset (Fin n)) (i : Fin n) := I.c i j * (law I sub Q' i (some j)).toReal
  have hg (π) : 0 ≤ g π := by dsimp [g]; split <;> norm_num
  let cost (π : PermN n) (k : Fin n) (d : Option (Fin m)) : ℝ :=
    if t ≤ k.val ∧ d = some j then I.c (π k) j else 0
  have load (π : PermN n) (o : Fin n → Option (Fin m)) :
      tentLoad I t π o j L = ∑ k ∈ R, cost π k (o k) := by
    apply sum_congr rfl
    intro k _
    by_cases h : t ≤ k.val <;> simp [tentAgent,cost,h]
  have hnload π o : 0 ≤ tentLoad I t π o j L := by
    rw [load]
    apply sum_nonneg
    intro k _
    dsimp [cost]; split
    · apply I.c_nonneg
    · rfl
  let p (π : PermN n) (o : Fin n → Option (Fin m)) := (drawDist (P π) o).toReal
  have single (k : Fin n) (hk : k ∈ R) :
      (∑ π, g π * ∑ o, p π o * cost π k (o k)) ≤
      (if t ≤ k.val then (1:ℝ)/(k.val+1) else 0) * (∑ π, g π) * I.B j := by
    simp_rw [p,draw_one]
    by_cases ht : t ≤ k.val
    · simp only [cost,ht,true_and,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
      simp only [P,gapDraw,ht,if_true]
      have h := prefix_bound k g w (I.B j) hg (fun π a ha => by
        have hk' : k.val < L := (mem_filter.mp hk).2
        simp only [g,swap_reveal π k a L hk' (lt_of_le_of_lt ha hk')]) (cost_bound I sub β hsub · j)
      simp only [w,law,mul_comm (I.c _ _)] at h
      convert h using 1 <;> ring
    · simp [cost,ht]
  let H := ∑ k ∈ Ico (t+1) ℓ, (1:ℝ)/k
  have coeff : (∑ k ∈ R, if t ≤ k.val then (1:ℝ)/(k.val+1) else 0) = H := by
    rw [←sum_filter]
    let f (k : Fin n) := k.val+1
    have him : (R.filter (fun k => t ≤ k.val)).image f = Ico (t+1) ℓ := by
      ext u
      simp only [R,mem_image,mem_filter,mem_univ,true_and,mem_Ico]
      constructor
      · rintro ⟨k,⟨h1,h2⟩,rfl⟩
        dsimp [L,f] at *; omega
      · rintro ⟨h1,h2⟩
        exact ⟨⟨u-1,by omega⟩,⟨by change u-1 < ℓ-1;omega,by change t ≤ u-1;omega⟩,by dsimp [f];omega⟩
    unfold H
    rw [←him, sum_image (by intro a ha b hb e;apply Fin.ext;exact Nat.add_right_cancel e)]
    simp [f]
  have total : (∑ π, ∑ o, p π o * (g π * tentLoad I t π o j L)) ≤
      H * (∑ π, g π) * I.B j := by
    simp_rw [load,mul_sum]
    rw [show (∑ π, ∑ o, ∑ k ∈ R, p π o * (g π * cost π k (o k))) =
        ∑ k ∈ R, ∑ π, g π * ∑ o, p π o * cost π k (o k) by
          simp_rw [mul_sum, mul_left_comm (g _)]
          conv_lhs => enter [2,π]; rw [sum_comm]
          rw [sum_comm]]
    have h := sum_le_sum single
    simp only [←sum_mul,coeff] at h
    simpa only [←mul_sum] using h
  let ind (π : PermN n) (o : Fin n → Option (Fin m)) : ℝ :=
    if I.B j < tentLoad I t π o j L ∧ revealed π L = Q then 1 else 0
  have point π o : ind π o * I.B j ≤ g π * tentLoad I t π o j L := by
    by_cases h : revealed π L = Q
    · simp only [ind,g,h,and_true,if_true,one_mul]
      split <;> simp_all [hnload,le_of_lt]
    · simp [ind,g,h]
  have mark : (∑ π, ∑ o, p π o * ind π o) ≤ H * ∑ π, g π := by
    apply le_of_mul_le_mul_right _ (I.B_pos j)
    apply le_trans _ total
    simp only [sum_mul,mul_assoc]
    exact sum_le_sum fun π _ => sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (point π o) ENNReal.toReal_nonneg
  unfold gapRunDist
  rw [prob_avg (A := fun π o => I.B j < tentLoad I t π o j L ∧ revealed π L = Q),
      prob_avg (A := fun π _ => revealed π L = Q)]
  change _ * (∑ π, ∑ o, p π o * ind π o) ≤ H * (_ * ∑ π, ∑ o, p π o * g π)
  simp_rw [←sum_mul, p, sum_mass, one_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left mark (by positivity)
