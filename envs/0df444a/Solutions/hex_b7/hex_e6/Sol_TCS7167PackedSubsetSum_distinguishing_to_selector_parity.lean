-- Prove2me | solution 1 for TCS7167PackedSubsetSum.distinguishing_to_selector_parity
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:15:33.933783+00:00
-- url     : https://prove2.me/submissions/41c5c664-68bd-4321-a581-f6b4446930cc

import Definitions.hex_4f.hex_d0.Def_TCS7167_ParityProbe

namespace TCS7167ParityProbe
open Atlas500.B TCS7167PackedSubsetSum
variable {n m : ℕ}

private theorem const_avg {X : Type} [Fintype X] [Nonempty X] (c : ℝ) :
    avg (fun _ : X => c) = c := by simp [avg,nsmul_eq_mul,Fintype.card_ne_zero]

private theorem avg_op {X : Type} [Fintype X] [Nonempty X] (c : ℝ) (f g : X → ℝ) :
    avg (fun x => c+f x-g x) = c+avg f-avg g := by
  simp [avg,Finset.sum_add_distrib,Finset.sum_sub_distrib,add_div,sub_div,nsmul_eq_mul,Fintype.card_ne_zero]

private theorem equiv_avg {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by rw [avg,e.sum_comp,Fintype.card_congr e]; rfl

private theorem bool_avg (f : Bool → ℝ) : avg f = (f true+f false)/2 := by simp [avg]

private theorem prod_avg {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,← Finset.sum_mul]
  ring

private theorem swap_avg {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]; rw [Finset.sum_comm]; ring

private noncomputable def smooth (d : ℕ) (h : Modulus m) (f : Modulus m → ℝ) (t : Modulus m) :=
  avg fun c : Cube d => f (t+noise d h c)

private theorem recurse (d : ℕ) (h : Modulus m) (f : Modulus m → ℝ) (t : Modulus m) :
    smooth (d+1) h f t = (smooth d (h+h) f (t+h) + smooth d (h+h) f t)/2 := by
  unfold smooth
  rw [← equiv_avg (Fin.consEquiv (fun _ : Fin (d+1) => Bool)), prod_avg, bool_avg]
  simp [Fin.consEquiv,noise,add_assoc]

private theorem periodic (d : ℕ) (h : Modulus m) (f : Modulus m → ℝ)
    (hz : (2:Modulus m)^d * h = 0) (t : Modulus m) :
    smooth d h f (t+h) = smooth d h f t := by
  induction d generalizing h t with
  | zero => have hh : h = 0 := by simpa using hz
            simp [hh]
  | succ d ih =>
    have hz' : (2:Modulus m)^d * (h+h) = 0 := by rw [← hz,pow_succ]; ring
    rw [recurse,recurse,add_assoc,ih _ hz' t,add_comm (smooth ..)]

private theorem many_periods (g : Modulus m → ℝ) (h : Modulus m)
    (hper : ∀ t, g (t+h) = g t) (t : Modulus m) (c : ℕ) :
    g (t + (c : Modulus m)*h) = g t := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hper,ih]

private theorem mass_preserved (d : ℕ) (h : Modulus m) (f : Modulus m → ℝ) :
    avg (smooth d h f) = avg f := by
  unfold smooth
  rw [swap_avg]
  have hs (c : Cube d) : avg (fun t => f (t+noise d h c)) = avg f :=
    equiv_avg (Equiv.addRight _) f
  simp_rw [hs]; exact const_avg _

private theorem modulus_zero : (2 : Modulus m)^m = 0 := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)

private theorem full_smooth (f : Modulus m → ℝ) (t : Modulus m) : smooth m 1 f t = avg f := by
  have per (v : Modulus m) := periodic m 1 f (by simp [modulus_zero]) v
  have all (u : Modulus m) : smooth m 1 f u = smooth m 1 f 0 := by
    simpa using many_periods _ 1 per 0 u.val
  rw [all,← mass_preserved m 1 f]
  exact (const_avg (X := Modulus m) (smooth m 1 f 0)).symm.trans
    (congrArg avg (funext all).symm)

private theorem shift_value (a : Rows n m) (r x : Cube n) (h : Modulus m) :
    value (shift a r h) x = value a x + (overlap x r : Modulus m)*h := by
  simp only [value,overlap,Nat.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  cases hx : x i <;> cases hr : r i <;> simp [shift,hr]

private noncomputable def layer (D : Rows n m → Modulus m → Bool) (x : Cube n) (j : ℕ)
    (a : Rows n m) := smooth (m-j) (2^j) (fun t => indicator (D a t = true)) (value a x)

private theorem above (j : Fin m) (f : Modulus m → ℝ) (t : Modulus m) :
    smooth (m-(j.val+1)) (2^j.val+2^j.val) f (t+(2^j.val+2^j.val)) =
      smooth (m-(j.val+1)) (2^j.val+2^j.val) f t := by
  apply periodic
  have he : (2:Modulus m)^j.val+2^j.val = 2^(j.val+1) := by rw [pow_succ]; ring
  rw [he,← pow_add,Nat.sub_add_cancel (by omega : j.val+1 ≤ m),modulus_zero]

private theorem below (j : Fin m) (f : Modulus m → ℝ) (t : Modulus m) :
    smooth (m-j) (2^j.val) f (t+2^j.val) = smooth (m-j) (2^j.val) f t := by
  apply periodic
  rw [← pow_add,Nat.sub_add_cancel j.isLt.le,modulus_zero]


private theorem coin_score {X : Type} [Fintype X] [Nonempty X] (D : X → Bool) (b y : Bool) :
    avg (fun c => indicator ((if D c then b else !b) = y)) =
      if b = y then avg (fun c => indicator (D c = true)) else 1 - avg (fun c => indicator (D c = true)) := by
  by_cases h : b = y
  · rw [if_pos h]
    apply congrArg avg; funext c; cases b <;> cases y <;> cases D c <;> simp_all [indicator]
  · rw [if_neg h]
    have he : (fun c => indicator ((if D c then b else !b) = y)) =
        (fun c => 1+(0:ℝ)-indicator (D c = true)) := by
      funext c; cases b <;> cases y <;> cases D c <;> simp_all [indicator]
    rw [he,avg_op,const_avg,add_zero]

private theorem one_bit (D : Rows n m → Modulus m → Bool) (x r : Cube n) (j : Fin m) (a : Rows n m) :
    avg (fun b => avg (fun c => indicator (predict D a (value a x) r j b c = label x r))) =
      1/2 + layer D x (j.val+1) (shift a r (2^j.val)) - layer D x j.val (shift a r (2^j.val)) := by
  let h : Modulus m := 2^j.val
  let t := value a x
  let a' := shift a r h
  let f := fun u => indicator (D a' u = true)
  let d := m-(j.val+1)
  let g := smooth d (h+h) f
  let C := overlap x r
  have hs : value a' x = t + (C:Modulus m)*h := shift_value a r x h
  have hd : m-j.val = d+1 := by dsimp [d]; omega
  have hp : (2:Modulus m)^(j.val+1) = h+h := by dsimp [h]; rw [pow_succ]; ring
  have hlow : layer D x j.val a' = (g (t+h) + g t)/2 := by
    change smooth (m-j.val) h f (value a' x) = _
    rw [hs,many_periods _ h (below j f) t C,hd,recurse]
  have hnat : C = (if label x r then 1 else 0) + 2 * (C/2) := by
    change C = (if decide (C % 2 = 1) then 1 else 0) + 2 * (C/2)
    by_cases he : C % 2 = 1 <;> simp [he] <;> omega
  have hu : (C:Modulus m)*h =
      (if label x r then h else 0) + ((C/2:ℕ):Modulus m)*(h+h) := by
    have he := congrArg (fun z : ℕ => (z:Modulus m)*h) hnat
    cases hl : label x r <;> simpa [hl,Nat.cast_add,Nat.cast_mul,add_mul,mul_add,
      mul_assoc,two_mul] using he
  have hhi : layer D x (j.val+1) a' = g (t+(if label x r then h else 0)) := by
    change smooth d _ f (value a' x) = _
    rw [hp,hs,hu,← add_assoc]
    exact many_periods g (h+h) (above j f) _ _
  change _ = 1/2 + layer D x (j.val+1) a' - layer D x j.val a'
  rw [hhi,hlow,bool_avg]
  simp only [predict,coin_score]
  change ((if true = label x r then g (t+(if true then h else 0)) else 1-g (t+(if true then h else 0))) +
     (if false = label x r then g (t+(if false then h else 0)) else 1-g (t+(if false then h else 0)))) / 2 =
     1/2 + g (t+(if label x r then h else 0)) - (g (t+h)+g t)/2
  cases label x r <;> simp <;> ring

private theorem avg_shift (r : Cube n) (h : Modulus m) (f : Rows n m → ℝ) :
    avg (fun a => f (shift a r h)) = avg f :=
  equiv_avg (Equiv.addRight (fun i => if r i then h else 0)) f

/-- For every fixed plant and every fixed mask, a single black-box test gives
a parity predictor. Averaging its choice of bit layer telescopes the exact
signed distinguishing advantage with loss m. -/
theorem parity_identity (hm : 0 < m) (D : Rows n m → Modulus m → Bool) (x r : Cube n) :
    success D x r = 1/2 +
      ((avg fun a => indicator (D a (value a x) = true)) -
       (avg fun a => avg fun t => indicator (D a t = true))) / m := by
  let H := fun j => avg (layer D x j)
  have step (j : Fin m) :
      (avg fun a => avg fun b => avg fun c => indicator (predict D a (value a x) r j b c = label x r)) =
      1/2 + H (j.val+1) - H j.val := by
    simp_rw [one_bit]
    rw [avg_op, avg_shift, avg_shift]
  unfold success; simp_rw [step]
  have h0 : H 0 = avg (fun a => avg (fun t => indicator (D a t = true))) := by
    apply congrArg avg; funext a
    simp only [layer,Nat.sub_zero,pow_zero]; apply full_smooth
  have hm' : H m = avg (fun a => indicator (D a (value a x) = true)) := by
    apply congrArg avg; funext a
    have base (h : Modulus m) (f : Modulus m → ℝ) (t : Modulus m) : smooth 0 h f t = f t := by
      simp only [smooth,noise,add_zero]; exact const_avg _
    rw [layer,Nat.sub_self,base]
  have sumdiff : (∑ j : Fin m, (H (j.val+1)-H j.val)) = H m-H 0 :=
    (Fin.sum_univ_eq_sum_range (fun z => H (z+1)-H z) m).trans (Finset.sum_range_sub H m)
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfun (j : Fin m) : 1/2+H (j.val+1)-H j.val = (1/2)+(H (j.val+1)-H j.val) := by ring
  simp_rw [hfun]
  change (∑ j : Fin m, (1/2+(H (j.val+1)-H j.val))) / (Fintype.card (Fin m) : ℝ) = _
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sumdiff,
    add_div,mul_div_cancel_left₀ _ hp,hm',h0]


private theorem avg_prefix {k m : ℕ} (hk : k ≤ m) (f : Cube k → ℝ) :
    avg (fun c : Cube m => f (fun i => c (i.castLE hk))) = avg f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← equiv_avg (Fin.appendEquiv (α := Bool) k d),prod_avg]
  have e (u : Cube k) (v : Cube d) : (fun i : Fin k => Fin.append u v (i.castLE hk)) = u :=
    funext fun i => Fin.append_left u v i
  change avg (fun u : Cube k => avg (fun v : Cube d => f (fun i => Fin.append u v (i.castLE hk)))) = _
  simp_rw [e,const_avg]

private theorem extend_sum {m T : ℕ} (hm : m ≤ T) (f : Fin m → ℝ) (c : ℝ) :
    (∑ i : Fin T, if hi : i.val < m then f ⟨i.val,hi⟩ else c) =
      (∑ i, f i) + ((T-m:ℕ):ℝ)*c := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.sum_univ_add]
  simp [Fin.castAdd,Fin.natAdd]

/-- The same reduction using a fixed-length random tape: ell index bits,
one guessed bit and m noise bits. Unused index codes contribute zero bias. -/
theorem fixed_identity (hm : 0 < m) (ell : ℕ) (hl : m ≤ 2^ell)
    (D : Rows n m → Modulus m → Bool) (x r : Cube n) :
    fixedSuccess ell D x r = 1/2 +
      ((avg fun a => indicator (D a (value a x) = true)) -
       (avg fun a => avg fun t => indicator (D a t = true))) / (2:ℝ)^ell := by
  let F := fun j : Fin m => avg (fun a : Rows n m => avg fun b : Bool => avg fun c =>
    indicator (predict D a (value a x) r j b c = label x r))
  have localScore (j : Fin (2^ell)) :
      (avg fun a : Rows n m => avg fun b : Bool => avg fun c : Cube m =>
        indicator (fixedPredict D a (value a x) r j b c = label x r)) =
      if hj : j.val < m then F ⟨j.val,hj⟩ else (1/2:ℝ) := by
    by_cases hj : j.val < m
    · simp only [fixedPredict,hj,dif_pos,F]
      apply congrArg avg; funext a; apply congrArg avg; funext b
      apply avg_prefix (f := fun c => indicator (predict D a (value a x) r ⟨j.val,hj⟩ b c = label x r))
    · simp only [fixedPredict,dif_neg hj,const_avg]
      rw [bool_avg]; cases label x r <;> norm_num [indicator]
  let P := avg fun a => indicator (D a (value a x) = true)
  let U := avg fun a => avg fun t => indicator (D a t = true)
  have he : (∑ j, F j) / (m:ℝ) = 1/2+(P-U)/m := by
    have hp : avg F = 1/2+(P-U)/m := parity_identity hm D x r
    change (∑ j, F j) / (Fintype.card (Fin m):ℝ) = _ at hp
    simpa only [Fintype.card_fin] using hp
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum : ∑ j, F j = (m:ℝ)/2 + (P-U) := by field_simp at he; linarith
  unfold fixedSuccess; simp_rw [localScore]
  change (∑ j : Fin (2^ell), if hj : j.val < m then F ⟨j.val,hj⟩ else (1/2:ℝ)) /
      (Fintype.card (Fin (2^ell)):ℝ) = 1/2 + (P-U)/(2:ℝ)^ell
  rw [extend_sum hl,hsum,Fintype.card_fin,Nat.cast_sub hl,Nat.cast_pow,Nat.cast_ofNat]
  field_simp; ring

end TCS7167ParityProbe

open Atlas500.B TCS7167PackedSubsetSum TCS7167ParityProbe

theorem solution :
  ∀ (n m : ℕ), 0 < m → ∀ (D : Rows n m → Modulus m → Bool) (x mask : Cube n),
  let gap := (avg fun a => indicator (D a (value a x) = true)) -
    (avg fun a => avg fun t => indicator (D a t = true))
  success D x mask = 1/2 + gap/m ∧
    ∀ ell : ℕ, m ≤ 2^ell → fixedSuccess ell D x mask = 1/2 + gap/(2:ℝ)^ell := by
  intro n m hm D x mask
  exact ⟨parity_identity hm D x mask,fun ell hl => fixed_identity hm ell hl D x mask⟩
