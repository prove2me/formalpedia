-- Prove2me | solution 1 for SubmodGAPRandOrder.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:30.229977+00:00
-- url     : https://prove2.me/submissions/76c360a3-1896-482e-b530-6b2b5cebb777

import Theorems.hex_e8.hex_c6.Thm_SubmodGAPRandOrder_lemma_3_4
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

private abbrev leftPart {n : ℕ} (L : ℕ) := {i : Fin n // i.val < L}
private abbrev rightPart {n : ℕ} (L : ℕ) := {i : Fin n // ¬ i.val < L}
private noncomputable def suffixE {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (g : (Fin n → Option D) → ℝ) :=
  ∑ b : rightPart (n:=n) L → Option D, (∏ i, (P i.val (b i)).toReal) *
      g (fun i => if h : i.val < L then none else b ⟨i,h⟩)

private lemma split_draw {n : ℕ} {D : Type} [Fintype D] (L : ℕ) (P : Fin n → PMF (Option D))
    (f g : (Fin n → Option D) → ℝ)
    (hf : ∀ o o', (∀ i : Fin n, i.val < L → o i = o' i) → f o = f o')
    (hg : ∀ o o', (∀ i : Fin n, L ≤ i.val → o i = o' i) → g o = g o') :
    (∑ o, (drawDist P o).toReal * (f o * g o)) =
      (∑ o, (drawDist P o).toReal * f o) * suffixE L P g := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i.val < L) (fun _ => Option D)
  let A := leftPart (n:=n) L → Option D
  let B := rightPart (n:=n) L → Option D
  let wa (a : A) := ∏ i, (P i.val (a i)).toReal
  let wb (b : B) := ∏ i, (P i.val (b i)).toReal
  let X (a : A) := f (fun i => if h : i.val < L then a ⟨i,h⟩ else none)
  let Y (b : B) := g (fun i => if h : i.val < L then none else b ⟨i,h⟩)
  have wf (a : A) (b : B) : (drawDist P (e.symm (a,b))).toReal = wa a * wb b := by
    simp only [drawDist,PMF.ofFintype_apply,ENNReal.toReal_prod]
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n => i.val < L)]
    congr 1 <;> apply prod_congr rfl <;> intro i _ <;> simp [e,wa,wb,Equiv.piEquivPiSubtypeProd_symm_apply,i.property]
  have xf (a : A) (b : B) : f (e.symm (a,b)) = X a := by
    apply hf;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,hi]
  have yg (a : A) (b : B) : g (e.symm (a,b)) = Y b := by
    apply hg;intro i hi;simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,not_lt.mpr hi]
  have mass (i) : ∑ d, (P i d).toReal = 1 := by
    have h := (P i).tsum_coe
    rw [tsum_fintype] at h
    rw [←ENNReal.toReal_sum (fun d _ => (P i).apply_ne_top d),h,ENNReal.toReal_one]
  have total : ∑ b, wb b = 1 := by
    dsimp [wb]
    rw [←Fintype.prod_sum (fun (i : rightPart (n:=n) L) (d : Option D) => (P i.val d).toReal)]; simp only [mass,prod_const_one]
  change _ = _ * ∑ b, wb b * Y b
  rw [←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * (f o*g o)),
      ←Equiv.sum_comp e.symm (fun o => (drawDist P o).toReal * f o)]
  simp only [Fintype.sum_prod_type,wf,xf,yg]
  have aux (a : A) : ∑ b, wa a * wb b * X a = wa a * X a := by
    simp_rw [mul_right_comm (wa a) _ (X a),←mul_sum,total,mul_one]
  change (∑ a : A, ∑ b : B, wa a * wb b * (X a * Y b)) = (∑ a : A, ∑ b : B, wa a * wb b * X a) * _
  simp_rw [aux]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring


private lemma weighted_load {n m : ℕ} (I : Instance n m) (sub : Subroutine n m)
    (β : ℝ) (hsub : IsApproxSubroutine sub β) (t ℓ : ℕ)
    (hℓ : t+1 ≤ ℓ ∧ ℓ ≤ n) (j : Fin m) (g : PermN n → ℝ)
    (hg : ∀ π, 0 ≤ g π) (hinv : ∀ π (k a : Fin n), k.val < ℓ-1 → a ≤ k → g (π * Equiv.swap k a) = g π) :
    (1-∑ u ∈ Ico (t+1) ℓ, (1:ℝ)/u) * (∑ π, g π) ≤
        ∑ π, g π * ∑ o, (drawDist (gapDraw I sub t π) o).toReal *
          (if tentLoad I t π o j (ℓ-1) ≤ I.B j then 1 else 0) := by
  classical
  let L := ℓ-1
  let P := gapDraw I sub t
  let R : Finset (Fin n) := univ.filter (fun k => k.val < L)
  let w (Q' : Finset (Fin n)) (i : Fin n) := I.c i j * (law I sub Q' i (some j)).toReal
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
        exact hinv π k a hk' ha) (cost_bound I sub β hsub · j)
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

  let bad π o : ℝ := if I.B j < tentLoad I t π o j L then 1 else 0
  have point π o : (g π * bad π o) * I.B j ≤ g π * tentLoad I t π o j L := by
    rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ (hg _)
    dsimp [bad];split
    next hi => simpa using hi.le
    next => simpa using hnload π o
  have mark : (∑ π, ∑ o, p π o * (g π * bad π o)) ≤ H * ∑ π, g π := by
    apply le_of_mul_le_mul_right _ (I.B_pos j)
    apply le_trans _ total
    simp only [sum_mul,mul_assoc]
    exact sum_le_sum fun π _ => sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using point π o) ENNReal.toReal_nonneg
  let good π o : ℝ := if tentLoad I t π o j L ≤ I.B j then 1 else 0
  have comp π : g π * ∑ o, p π o * good π o = g π - ∑ o, p π o * (g π * bad π o) := by
    have hb o : good π o = 1 - bad π o := by
      by_cases h : tentLoad I t π o j L ≤ I.B j <;> simp [good,bad,h,not_lt.mpr,lt_of_not_ge]
    simp_rw [hb,mul_sub,mul_one,sum_sub_distrib,p,sum_mass,mul_sub,mul_one,mul_sum]
    congr 1;apply sum_congr rfl;intro o _;ring
  change (1-H) * _ ≤ ∑ π, g π * ∑ o, p π o * good π o
  simp_rw [comp,sum_sub_distrib]
  linarith

private def safeLoad {n m : ℕ} (I : Instance n m) (t L : ℕ) (π : PermN n)
    (o : Fin n → Option (Fin m)) (v : Fin m) := tentLoad I t π o v L ≤ I.B v
private lemma weighted_ok {n p : ℕ} (G : Instance n p) (sub : Subroutine n p)
    (β : ℝ) (hs : IsApproxSubroutine sub β) (t L : ℕ) (ht : t ≤ L) (hL : L < n)
    (v : Fin p) (F : PermN n → (Fin n → Option (Fin p)) → ℝ)
    (hF : ∀ π o, 0 ≤ F π o)
    (ho : ∀ π o o', (∀ i : Fin n, L ≤ i.val → o i = o' i) → F π o = F π o')
    (hp : ∀ π (k a : Fin n), k.val < L → a ≤ k → ∀ o, F (π * Equiv.swap k a) o = F π o) :
    (1 - ∑ i ∈ Ico (t+1) (L+1), (1:ℝ)/i) *
      SubmodGAPRandOrder.expect (gapRunDist G sub t) (fun r => F r.1 r.2.2) ≤
      SubmodGAPRandOrder.expect (gapRunDist G sub t) (fun r =>
        if @decide (safeLoad G t L r.1 r.2.2 v) (Classical.propDecidable _) then F r.1 r.2.2 else 0) := by
  classical
  let P := gapDraw G sub t
  let W π := suffixE L (P π) (F π)
  have hW π : 0 ≤ W π := sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (hF ..)
  have inv π (k a : Fin n) (hk : k.val < L) (ha : a ≤ k) : W (π * Equiv.swap k a) = W π := by
    unfold W suffixE
    apply sum_congr rfl
    intro b _
    rw [hp _ _ _ hk ha]
    congr 1
    apply prod_congr rfl
    intro i _
    have hi := i.property
    have ha' : a.val ≤ k.val := ha
    simp only [P,gapDraw,swap_reveal π k a (i.val.val+1) (by omega) (by omega),Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (show i.val ≠ k by intro e;rw [e] at hi;omega)
        (show i.val ≠ a by intro e;rw [e] at hi;omega)]
  let hit π (o : Fin n → Option (Fin p)) : ℝ := if safeLoad G t L π o v then 1 else 0
  have B := weighted_load G sub β hs t (L+1) ⟨by omega,by omega⟩ v W hW (by simpa using inv)
  have hhit π o o' (h : ∀ i : Fin n, i.val < L → o i = o' i) : hit π o = hit π o' := by
    have e : tentLoad G t π o v L = tentLoad G t π o' v L := by
      apply sum_congr rfl
      intro i hi
      by_cases he : tentAgent t o i = some v
      · have he' : tentAgent t o' i = some v := by simpa [tentAgent,h i (mem_filter.mp hi).2] using he
        simp [he,he']
      · have he' : tentAgent t o' i ≠ some v := by simpa [tentAgent,h i (mem_filter.mp hi).2] using he
        simp [he,he']
    by_cases b : safeLoad G t L π o' v
    · have c : safeLoad G t L π o v := e.trans_le b
      simp [hit,b,c]
    · have c : ¬safeLoad G t L π o v := fun h => b (e.symm.trans_le h)
      simp [hit,b,c]
  have one π : (∑ o, (drawDist (P π) o).toReal * F π o) = W π := by
    simpa only [mul_one,one_mul,sum_mass] using split_draw L (P π) (fun _ => 1) (F π) (by simp) (ho π)
  have two π : (∑ o, (drawDist (P π) o).toReal * (if @decide (safeLoad G t L π o v) (Classical.propDecidable _) then F π o else 0)) =
      W π * ∑ o, (drawDist (P π) o).toReal * hit π o := by
    have h := split_draw L (P π) (hit π) (F π) (hhit π) (ho π)
    rw [mul_comm (W π)]
    convert h using 1
    apply sum_congr rfl
    intro o _
    by_cases hn : safeLoad G t L π o v <;> simp [hn,hit]
  unfold gapRunDist
  rw [average P F,average P (fun π o => if @decide (safeLoad G t L π o v) (Classical.propDecidable _) then F π o else 0)]
  change _ * (_ * ∑ π, ∑ o, (drawDist (P π) o).toReal * F π o) ≤ _ * _
  simp_rw [one,two]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply B.trans_eq
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro π _
  congr 1

private noncomputable def safe {n p : ℕ} (G : Instance n p) (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p))
    (k : Fin n) : Finset (Fin n × Fin p) := by
  classical
  exact match tentAgent t o k with
  | none => ∅
  | some v => if safeLoad G t k.val π o v then {(π k,v)} else ∅

private lemma safe_tent {n p : ℕ} (G : Instance n p) (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p)) (k : Fin n) :
    safe G t π o k ⊆ tentSet t π o k := by
  classical
  unfold safe tentSet
  cases tentAgent t o k <;> simp
  exact Classical.em _ |>.symm


private lemma state_load {n p : ℕ} (G : Instance n p) (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p))
    (s : ℕ) (hs : s ≤ n) (v : Fin p) : G.load (alg1State G t π o s) v ≤ tentLoad G t π o v s := by
  classical
  induction s with
  | zero => simp [alg1State,Instance.load,tentLoad]
  | succ s ih =>
    have hs' : s < n := by omega
    let k : Fin n := ⟨s,hs'⟩
    let S := alg1State G t π o s
    have hload := ih hs'.le
    have step : tentLoad G t π o v (s+1) = (if tentAgent t o k = some v then G.c (π k) v else 0) + tentLoad G t π o v s := by
      unfold tentLoad
      rw [show univ.filter (fun i : Fin n => i.val < s+1) =
          insert k (univ.filter (fun i : Fin n => i.val < s)) by
            ext i;simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,k];omega,
          sum_insert (by simp [k])]
    rw [step,alg1State,dif_pos hs']
    unfold alg1Step
    cases h : tentAgent t o k with
    | none => simpa [k] using hload
    | some j =>
      have ins : G.load (insert (π k,j) S) v ≤ (if j=v then G.c (π k) v else 0) + G.load S v := by
        by_cases hj : j=v
        · subst j
          by_cases he : (π k,v) ∈ S
          · simpa [insert_eq_of_mem he] using G.c_nonneg (π k) v
          · simp [Instance.load,filter_insert,he]
        · simp [Instance.load,filter_insert,hj]
      change G.load (if G.load S j ≤ G.B j then insert (π k,j) S else S) v ≤ _
      simp only [Option.some.injEq]
      split
      · exact ins.trans (add_le_add_right hload _)
      · have hc : 0 ≤ (if j=v then G.c (π k) v else 0) := by split <;> first | apply G.c_nonneg | rfl
        linarith

private lemma safe_final {n p : ℕ} (G : Instance n p) (t : ℕ) (π : PermN n) (o : Fin n → Option (Fin p)) (k : Fin n) :
    safe G t π o k ⊆ alg1State G t π o n := by
  classical
  have extend s : alg1State G t π o s ⊆ alg1State G t π o (s+1) := by
    rw [alg1State]
    split
    · unfold alg1Step
      split
      · split <;> simp
      · rfl
    · rfl
  apply Subset.trans _ (monotone_nat_of_le_succ extend (Nat.succ_le_of_lt k.isLt))
  rw [alg1State,dif_pos k.isLt]
  unfold safe alg1Step
  cases h : tentAgent t o k with
  | none => simp
  | some v =>
    by_cases hm : safeLoad G t k.val π o v
    · have he := (state_load G t π o k.val k.isLt.le v).trans hm
      simp only [if_pos hm,if_pos he];simp
    · simp [hm]

private lemma marg_anti {E : Type} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : ForestRoundingNSW.Rounding.IsNMS f) (U S T : Finset E) (hst : S ⊆ T) :
    setMarginal f U T ≤ setMarginal f U S := by
  have h := hf.2.2 (U ∪ S) T
  rw [union_assoc,union_eq_right.mpr hst] at h
  have hm := hf.2.1 S ((U ∪ S) ∩ T) (fun e he => mem_inter.mpr ⟨mem_union_right _ he,hst he⟩)
  unfold setMarginal
  linarith

private def tailSet {n : ℕ} {E : Type} [DecidableEq E] (A : Fin n → Finset E) (s : ℕ) :=
  (univ.filter (fun k : Fin n => s ≤ k.val)).biUnion A

private lemma tail_step {n : ℕ} {E : Type} [DecidableEq E] (A : Fin n → Finset E)
    (s : ℕ) (hs : s < n) : tailSet A s = A ⟨s,hs⟩ ∪ tailSet A (s+1) := by
  unfold tailSet
  rw [show univ.filter (fun k : Fin n => s ≤ k.val) =
       insert ⟨s,hs⟩ (univ.filter (fun k : Fin n => s+1 ≤ k.val)) by
        ext k
        simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
        change s ≤ k.val ↔ k.val = s ∨ s+1 ≤ k.val
        omega, biUnion_insert]

private lemma gain_sum {n p : ℕ} (G : Instance n p) (t : ℕ) (π : PermN n)
    (o : Fin n → Option (Fin p)) :
    (∑ k : Fin n, setMarginal G.f (safe G t π o k) (yAfter t π o (k.val+1))) ≤
       G.f (alg1State G t π o n) := by
  classical
  let A := safe G t π o
  let V s := G.f (tailSet A s)
  have h (k : Fin n) : setMarginal G.f (A k) (yAfter t π o (k.val+1)) ≤ V k.val - V (k.val+1) := by
    have hs : tailSet A (k.val+1) ⊆ yAfter t π o (k.val+1) := by
      apply biUnion_subset.mpr
      intro i hi e he
      exact mem_biUnion.mpr ⟨i,hi,safe_tent G _ _ _ _ he⟩
    have hm := marg_anti G.f_nms (A k) _ _ hs
    simpa only [V,tail_step A k.val k.isLt,setMarginal] using hm
  have sumh := sum_le_sum (fun k (_ : k ∈ univ) => h k)
  apply sumh.trans
  rw [Fin.sum_univ_eq_sum_range (fun i => V i - V (i+1))]
  rw [sum_range_sub']
  have he : tailSet A n = ∅ := by
    simp [tailSet,show (univ.filter (fun k : Fin n => n ≤ k.val)) = ∅ from
      filter_eq_empty_iff.mpr (fun k _ => not_le.mpr k.isLt)]
  rw [show V n = 0 by change G.f (tailSet A n) = 0;rw [he];exact G.f_nms.1, sub_zero]
  apply G.f_nms.2.1
  exact biUnion_subset.mpr fun i _ => safe_final G t π o i
private lemma after_congr {n p : ℕ} (t s : ℕ) (π π' : PermN n) (o o' : Fin n → Option (Fin p))
    (hp : ∀ i : Fin n, s ≤ i.val → π i = π' i)
    (ho : ∀ i : Fin n, s ≤ i.val → o i = o' i) : yAfter t π o s = yAfter t π' o' s := by
  apply biUnion_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [tentSet,tentAgent,ho i h,hp i h]

private noncomputable def gain {n p : ℕ} (G : Instance n p) (t : ℕ) (k : Fin n)
    (v : Fin p) (π : PermN n) (o : Fin n → Option (Fin p)) :=
  if o k = some v then setMarginal G.f {(π k,v)} (yAfter t π o (k.val+1)) else 0

private lemma step_bound {n p : ℕ} (G : Instance n p) (sub : Subroutine n p)
    (β : ℝ) (hs : IsApproxSubroutine sub β) (t : ℕ) (k : Fin n) (ht : t ≤ k.val) :
    (1-∑ i ∈ Ico (t+1) (k.val+1), (1:ℝ)/i) *
      SubmodGAPRandOrder.expect (gapRunDist G sub t) (fun r =>
        setMarginal G.f (tentSet t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))) ≤
      SubmodGAPRandOrder.expect (gapRunDist G sub t) (fun r =>
        setMarginal G.f (safe G t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))) := by
  classical
  let P := gapRunDist G sub t
  let w := 1-∑ i ∈ Ico (t+1) (k.val+1), (1:ℝ)/i
  let F := gain G t k
  let Y (π : PermN n) (o : Fin n → Option (Fin p)) := yAfter t π o (k.val+1)
  let Z (v : Fin p) (π : PermN n) (o : Fin n → Option (Fin p)) :=
    if safeLoad G t k.val π o v then F v π o else 0
  have B (v) : w * SubmodGAPRandOrder.expect P (fun r => F v r.1 r.2.2) ≤
      SubmodGAPRandOrder.expect P (fun r => Z v r.1 r.2.2) := by
    apply le_trans (weighted_ok G sub β hs t k.val ht k.isLt v (F v) ?_ ?_ ?_)
    · apply le_of_eq
      unfold SubmodGAPRandOrder.expect
      apply sum_congr rfl
      intro r _
      by_cases h : safeLoad G t k.val r.1 r.2.2 v <;> simp [Z,h,P]
    · intro π o
      unfold F gain
      split
      · exact sub_nonneg.mpr (G.f_nms.2.1 _ _ subset_union_right)
      · rfl
    · intro π o o' h
      simp only [F,gain,h k le_rfl,after_congr t (k.val+1) π π o o' (fun _ _ => rfl) (fun i hi => h i (by omega))]
    · intro π a b ha hb o
      have hb' : b.val ≤ a.val := hb
      have fixed (i : Fin n) (hi : k.val ≤ i.val) : (π * Equiv.swap a b) i = π i := by
        rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne] <;> (intro e; subst i;omega)
      simp only [F,gain,fixed k le_rfl,after_congr t (k.val+1) _ π o o (fun i hi => fixed i (by omega)) (fun _ _ => rfl)]
  have fone (π : PermN n) (o : Fin n → Option (Fin p)) :
      ∑ v, F v π o = setMarginal G.f (tentSet t π o k) (Y π o) := by
    cases h : o k with
    | none => simp [F,gain,tentSet,tentAgent,ht,h,setMarginal,Y]
    | some v => simp [F,gain,tentSet,tentAgent,ht,h,Y]
  have zone (π : PermN n) (o : Fin n → Option (Fin p)) :
      ∑ v, Z v π o = setMarginal G.f (safe G t π o k) (Y π o) := by
    cases h : o k with
    | none => simp [Z,F,gain,safe,tentAgent,ht,h,setMarginal,Y]
    | some v =>
      rw [sum_eq_single v]
      · by_cases hh : safeLoad G t k.val π o v <;> simp [Z,F,gain,safe,tentAgent,ht,h,hh,setMarginal,Y]
      · intro u _ hu
        simp [Z,F,gain,h,Ne.symm hu]
      · simp
  have inter (f : Fin p → PermN n → (Fin n → Option (Fin p)) → ℝ) :
      (∑ v, SubmodGAPRandOrder.expect P (fun r => f v r.1 r.2.2)) =
      SubmodGAPRandOrder.expect P (fun r => ∑ v, f v r.1 r.2.2) := by
    unfold SubmodGAPRandOrder.expect
    simp_rw [mul_sum]
    rw [sum_comm]
  have b := sum_le_sum (fun v (_ : v ∈ univ) => B v)
  simp only [←mul_sum, inter,fone,zone] at b
  exact b

private lemma realized_value {n p : ℕ} (G : Instance n p)
    (msub : Subroutine n p) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hsub : IsApproxSubroutine msub β) (t : ℕ) (ht : n ≤ 2*t) :
    (∑ ℓ ∈ Finset.Icc (t+1) n, (1-∑ i ∈ Ico (t+1) ℓ, (1:ℝ)/i) *
      expect (gapRunDist G msub t) (fun r =>
        setMarginal G.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ))) ≤
      expect (gapRunDist G msub t) (fun r => G.f (alg1Out G t r)) := by
  classical
  let P := gapRunDist G msub t
  let R := univ.filter (fun k : Fin n => t ≤ k.val)
  let T (k : Fin n) (r : Run n (Fin p)) := setMarginal G.f (tentSet t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))
  let A (k : Fin n) (r : Run n (Fin p)) := setMarginal G.f (safe G t r.1 r.2.2 k) (yAfter t r.1 r.2.2 (k.val+1))
  have h (k : Fin n) (hk : k ∈ R) : (1-∑ i ∈ Ico (t+1) (k.val+1), (1:ℝ)/i) * SubmodGAPRandOrder.expect P (T k) ≤
      SubmodGAPRandOrder.expect P (A k) := by
    have htk := (mem_filter.mp hk).2
    exact step_bound _ _ _ hsub _ _ htk
  have him : R.image (fun k : Fin n => k.val+1) = Icc (t+1) n := by
    ext u
    simp only [mem_image,R,mem_filter,mem_univ,true_and,mem_Icc]
    constructor
    · rintro ⟨k,h,rfl⟩;have := k.isLt;omega
    · rintro ⟨ht,hn⟩
      exact ⟨⟨u-1,by omega⟩,by change t ≤ u-1;omega,by simp;omega⟩
  rw [←him, sum_image (by intro a ha b hb e;apply Fin.ext;exact Nat.add_right_cancel e)]
  have hat (k : Fin n) (r : Run n (Fin p)) : yAt t r.1 r.2.2 (k.val+1) = tentSet t r.1 r.2.2 k := by
    simp [yAt,Nat.succ_le_of_lt k.isLt]
  simp only [Nat.cast_add_one,add_sub_cancel_right,hat]
  apply (sum_le_sum h).trans
  unfold SubmodGAPRandOrder.expect
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply le_trans _ (gain_sum G t r.1 r.2.2)
  exact sum_le_univ_sum_of_nonneg fun k =>
    sub_nonneg.mpr (G.f_nms.2.1 _ _ subset_union_right)



private lemma ysum {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ) (hf : f ∅ = 0)
    (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin p)) (s : ℕ) (hs : s ≤ n) :
    f (yAfter t π o s) = ∑ l ∈ Icc (s+1) n, setMarginal f (yAt t π o l) (yAfter t π o l) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    have he : univ.filter (fun k : Fin n => n ≤ k.val) = ∅ :=
      filter_eq_empty_iff.mpr fun k _ => not_le.mpr k.isLt
    simp [yAfter,he,hf]
  | of_succ s hs ih =>
    have hA : yAfter t π o s = yAt t π o (s+1) ∪ yAfter t π o (s+1) := by
      simp only [yAt,dif_pos (show 1 ≤ s+1 ∧ s+1 ≤ n by omega),Nat.add_sub_cancel,yAfter]
      rw [show univ.filter (fun k : Fin n => s ≤ k.val) =
          insert ⟨s,hs⟩ (univ.filter (fun k : Fin n => s+1 ≤ k.val)) by
            ext k
            simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
            omega,biUnion_insert]
    rw [←Ico_add_one_right_eq_Icc, sum_eq_sum_Ico_succ_bot (by omega),
      Ico_add_one_right_eq_Icc,←ih,setMarginal,hA]
    ring

private lemma eysum {n p : ℕ} (f : Finset (Fin n × Fin p) → ℝ) (hf : f ∅ = 0)
    (t : ℕ) (P : PMF (Run n (Fin p))) (s : ℕ) (hs : s ≤ n) :
    SubmodGAPRandOrder.expect P (fun r => f (yAfter t r.1 r.2.2 s)) =
      ∑ l ∈ Icc (s+1) n, SubmodGAPRandOrder.expect P
        (fun r => setMarginal f (yAt t r.1 r.2.2 l) (yAfter t r.1 r.2.2 l)) := by
  unfold SubmodGAPRandOrder.expect
  simp_rw [ysum f hf t _ _ s hs,mul_sum]
  rw [sum_comm]



private lemma weight_rec (n t : ℕ) (ht : n ≤ 2*t) (x : ℕ → ℝ) (C : ℝ)
    (h : ∀ l ∈ Icc (t+1) n, C ≤ x l + 1/l * ∑ j ∈ Icc (l+1) n, x j) :
    C * ∑ l ∈ Icc (t+1) n, (2*(t:ℝ)/((l:ℝ)-1) - 1) ≤
      ∑ l ∈ Icc (t+1) n, (1-∑ i ∈ Ico (t+1) l, (1:ℝ)/i)*x l := by
  classical
  let T := Icc (t+1) n
  let w (l : ℕ) : ℝ := 1 - ∑ i ∈ Ico (t+1) l, (1:ℝ)/i
  let d (l : ℕ) := 2*(t:ℝ)/((l:ℝ)-1) - 1
  have pos (l : ℕ) (hl : l ∈ T) : 0 < (t:ℝ) := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hl
    exact_mod_cast (by omega : 0 < t)
  have dn (l : ℕ) (hl : l ∈ T) : 0 ≤ d l := by
    have hp := pos l hl
    obtain ⟨ha,hb⟩ := mem_Icc.mp hl
    have h1 : (t:ℝ)+1 ≤ l := by exact_mod_cast ha
    have h2 : (l:ℝ) ≤ 2*t := by exact_mod_cast hb.trans ht
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (by linarith)]
    linarith
  have prefixSum (l : ℕ) (hl : t+1 ≤ l) (hp : 0 < (t:ℝ)) :
      (∑ i ∈ Ico (t+1) l, d i / i) = w l - d l := by
    induction l,hl using Nat.le_induction with
    | base => simp [w,d];field_simp [hp.ne'];ring
    | succ l hl ih =>
      have hpos : 0 < (l:ℝ)-1 := by
        have : (t:ℝ)+1 ≤ l := by exact_mod_cast hl
        linarith
      have hpos' : 0 < (l:ℝ) := by linarith
      rw [sum_Ico_succ_top hl,ih]
      have hw : w (l+1) = w l - 1/l := by unfold w;rw [sum_Ico_succ_top hl];ring
      rw [hw]
      simp only [d,Nat.cast_add_one,add_sub_cancel_right]
      field_simp [hpos.ne',hpos'.ne']
      ring
  have predSum (l : ℕ) (hl : l ∈ T) :
      (∑ i ∈ T, if i<l then d i / i else 0) = w l - d l := by
    rw [←sum_filter,show T.filter (fun i => i<l) = Ico (t+1) l by
          ext i
          simp only [T,mem_filter,mem_Icc,mem_Ico] at *
          omega]
    exact prefixSum _ (mem_Icc.mp hl).1 (pos l hl)
  have double : (∑ i ∈ T, d i * (1/i * ∑ j ∈ Icc (i+1) n, x j)) =
      ∑ j ∈ T, (w j - d j) * x j := by
    have row i (hi : i ∈ T) : d i * (1/i * ∑ j ∈ Icc (i+1) n, x j) =
        ∑ j ∈ T, (if i<j then d i / i else 0) * x j := by
      simp only [ite_mul,zero_mul,←sum_filter,←mul_sum]
      rw [show T.filter (fun j => i<j) = Icc (i+1) n by
          ext j;simp only [T,mem_filter,mem_Icc] at *;omega]
      ring
    rw [sum_congr rfl row,sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [←sum_mul,predSum _ hj]
  change C * ∑ i ∈ T, d i ≤ _
  have H := sum_le_sum (fun i (hi : i ∈ T) => mul_le_mul_of_nonneg_left (h i hi) (dn i hi))
  simp only [mul_add,sum_add_distrib,←sum_mul] at H
  rw [double,←sum_add_distrib] at H
  rw [mul_comm]
  apply H.trans_eq
  apply sum_congr rfl
  intro i _
  change d i * x i + (w i - d i) * x i = w i * x i
  ring

open Filter Topology


private noncomputable def w (k : ℕ) : ℝ := 1 / ((k : ℝ) - 1)
private noncomputable def S (t n : ℕ) : ℝ := ∑ k ∈ Icc (t+1) n, w k
private lemma S_eq {t n : ℕ} (ht : 1 ≤ t) (h : t ≤ n) :
    S t n = (harmonic (n-1) : ℝ) - harmonic (t-1) := by
  induction n, h using Nat.le_induction with
  | base => simp [S]
  | succ n hn ih =>
    have hs : S t (n+1) = S t n + w (n+1) := sum_Icc_succ_top (by omega) _
    rw [hs, ih]
    simp only [Nat.add_sub_cancel, w, Nat.cast_add_one, add_sub_cancel_right]
    conv_rhs => lhs; rw [show n = (n-1)+1 by omega, harmonic_succ]
    push_cast
    have hc : ((n-1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc]
    ring


private noncomputable def coeff (n : ℕ) :=
  1/(n:ℝ) * ∑ l ∈ Icc (gapThreshold n+1) n, (2*(gapThreshold n:ℝ)/((l:ℝ)-1)-1)

private lemma gap_limit :
    Tendsto coeff atTop (𝓝 (2 / Real.sqrt (Real.exp 1) - 1)) ∧
      ∀ᶠ n : ℕ in atTop, n ≤ 2*gapThreshold n := by
  let a := Real.exp (-(1/2:ℝ))
  let t (n : ℕ) := ⌊a * n⌋₊
  have thresh (n : ℕ) : gapThreshold n = t n := by
    simp only [gapThreshold,t,a,Real.exp_neg,←Real.exp_half,div_eq_mul_inv,mul_comm]
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have ht : ∀ n, t n ≤ n := fun n => Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg n))
  have htop : Tendsto t atTop atTop := tendsto_nat_floor_mul_atTop a ha
  have hratio : Tendsto (fun n : ℕ => (t n : ℝ)/n) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => (harmonic (n-1) : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have hs : Tendsto (fun n : ℕ => n-1) atTop atTop := tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b+1,fun _ _ => by omega⟩)
    apply (Real.tendsto_harmonic_sub_log_add_one.comp hs).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.cast_sub hn]
  have hS : Tendsto (fun n => S (t n) n) atTop (𝓝 (1/2:ℝ)) := by
    have hl := (hh.sub (hh.comp htop)).sub (hratio.log ha.ne')
    simp only [sub_self, zero_sub, a, Real.log_exp] at hl
    convert hl.congr' _ using 1
    · norm_num
    filter_upwards [htop.eventually_ge_atTop 1,eventually_ge_atTop 1] with n htn hn
    have h1 : (t n : ℝ) ≠ 0 := by exact_mod_cast (by omega : t n ≠ 0)
    have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Function.comp_apply, S_eq htn (ht n), Real.log_div h1 h2]
    ring

  have heq : 2/Real.sqrt (Real.exp 1) - 1 = 2*a*(1/2) - (1-a) := by
    simp only [a,Real.exp_neg,←Real.exp_half,div_eq_mul_inv]
    ring
  constructor
  · rw [heq]
    have hm := ((hratio.const_mul 2).mul hS).sub ((tendsto_const_nhds (x := (1:ℝ))).sub hratio)
    apply hm.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have card : ((Icc (t n+1) n).card:ℝ) = (n:ℝ) - t n := by
      simp only [Nat.card_Icc]
      rw [show n+1-(t n+1) = n-t n by omega,Nat.cast_sub (ht n)]
    simp only [coeff,thresh,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card,S,w]
    simp_rw [show ∀ i : ℕ, 2*(t n:ℝ)/((i:ℝ)-1) = 2*(t n:ℝ)*(1/((i:ℝ)-1)) from fun i => by ring,←mul_sum]
    field_simp [hn']
  · have hhalf : 1/2 < a := by
      have hh : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hh' := Real.exp_lt_exp.mpr hh
      rw [Real.exp_log (by norm_num)] at hh'
      change 1/2 < Real.exp (-(1/2:ℝ))
      rw [Real.exp_neg,inv_eq_one_div,div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]
      linarith
    filter_upwards [hratio.eventually (lt_mem_nhds hhalf),eventually_ge_atTop 1] with n hr hn
    rw [thresh]
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
    rw [lt_div_iff₀ hn'] at hr
    exact_mod_cast (show (n:ℝ) ≤ 2*(t n:ℝ) by linarith)

theorem solution :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m) (β : ℝ), 0 ≤ β → β ≤ 1 →
        IsApproxSubroutine sub β →
        β * (2 / Real.sqrt (Real.exp 1) - 1 - ε n) * I.opt ≤
          SubmodGAPRandOrder.expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (alg1Out I (gapThreshold n) r)) := by
  classical
  let c := 2 / Real.sqrt (Real.exp 1) - 1
  let ε (n : ℕ) := if n ≤ 2*gapThreshold n then c - coeff n else c
  have he : Tendsto ε atTop (𝓝 0) := by
    apply (show Tendsto (fun n => c - coeff n) atTop (𝓝 0) by
      simpa [c] using (tendsto_const_nhds (x:=c)).sub gap_limit.1).congr'
    filter_upwards [gap_limit.2] with n hn using (if_pos hn).symm
  refine ⟨ε,he,?_⟩
  intro n m I sub β h0 h1 hs
  let t := gapThreshold n
  let P := gapRunDist I sub t
  let X l := SubmodGAPRandOrder.expect P (fun r => setMarginal I.f (yAt t r.1 r.2.2 l) (yAfter t r.1 r.2.2 l))
  change β*(c-ε n)*I.opt ≤ SubmodGAPRandOrder.expect P (fun r => I.f (alg1Out I t r))
  by_cases ht : n ≤ 2*t
  · have hh l (hl : l ∈ Icc (t+1) n) : β/n * I.opt ≤ X l + 1/l * ∑ j ∈ Icc (l+1) n, X j := by
      have h := SubmodGAPRandOrder.lemma_3_4 I sub β h0 h1 hs t l (mem_Icc.mp hl)
      rw [eysum I.f I.f_nms.1 t P l (mem_Icc.mp hl).2] at h
      change β/n*I.opt - 1/l * (∑ j ∈ Icc (l+1) n, X j) ≤ X l at h
      linarith
    apply le_trans _ ((weight_rec n t ht X (β/n*I.opt) hh).trans (realized_value I sub β h0 h1 hs t ht))
    simp only [ε,if_pos (show n ≤ 2*gapThreshold n from ht),sub_sub_cancel,coeff]
    change β*(1/(n:ℝ)*_) * I.opt ≤ β/(n:ℝ)*I.opt*_
    apply le_of_eq
    ring
  · simp only [ε,if_neg (show ¬ n ≤ 2*gapThreshold n from ht),sub_self,mul_zero,zero_mul]
    apply sum_nonneg
    intro r _
    exact mul_nonneg ENNReal.toReal_nonneg (I.f_nms.1 ▸ I.f_nms.2.1 _ _ (empty_subset _))
