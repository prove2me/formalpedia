-- Prove2me | solution 1 for P10BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:13:00.210469+00:00
-- url     : https://prove2.me/submissions/5570b49b-9f39-464e-a778-e2213359884b

import Definitions.hex_2c.hex_ce.Def_P10BResult
set_option Elab.async false
set_option maxHeartbeats 500000
namespace ProductBDD
open Finset
variable {n m s : ℕ} {D : Dag n s} {f : Bool → ℚ} {u w : W n}
private theorem total_all (w : W n) : total w univ = ∑ x, mass w x := Fintype.prod_sum w
private theorem sameTotal {S : Finset (Fin n)} (a : ∀ i ∈ S, w i = u i) : total w S = total u S := by
  apply prod_congr rfl;intro i hi;rw [a i hi]
private theorem same (D : Dag n s) (f : Bool → ℚ) {w u : W n} : ∀ t j,
    (∀ i ∈ D.live j, w i = u i) → table D f w t j = table D f u t j := by
  intro t;induction t with
  | zero => intros;rfl
  | succ t ih =>
    intro j h;have ok := D.ok j
    rw [table,table];cases p : D.op j with
    | out => rfl
    | test i l r =>
      rw [p] at ok
      obtain ⟨_,_,hi,hl,hr⟩ := ok
      have e : ∀ v ∈ (D.live j).erase i, w v = u v := fun v hv => h v (mem_erase.mp hv).2
      have z (S : Finset (Fin n)) : total w ((D.live j).erase i \ S) = total u ((D.live j).erase i \ S) :=
        sameTotal (fun v hv => e v (mem_sdiff.mp hv).1)
      simp only [h i hi,z,ih l (fun v hv => e v (hl hv)),ih r (fun v hv => e v (hr hv))]

private def pin (w : W n) (i : Fin n) (b : Bool) : W n :=
  Function.update w i (fun c => if c=b then w i b else 0)
private theorem pin_mass (w : W n) (i : Fin n) (b : Bool) (x : X n) :
    mass (pin w i b) x = if x i=b then mass w x else 0 := by
  by_cases e : x i=b
  · rw [if_pos e];apply prod_congr rfl;intro j _;by_cases h : j=i
    · subst j;simp [pin,e]
    · simp [pin,h]
  · rw [if_neg e];apply prod_eq_zero (mem_univ i);simp [pin,e]
private theorem edge {i : Fin n} {j : Fin s} {S : Finset (Fin n)} (b : Bool) (t : ℕ)
    (hi : i ∈ S) (hc : D.live j ⊆ S.erase i) :
    table D f (pin w i b) t j * total (pin w i b) (univ \ D.live j) =
    w i b * total w (S.erase i \ D.live j) * table D f w t j * total w (univ \ S) := by
  have nn (v) (hv : v ≠ i) : pin w i b v = w v := Function.update_of_ne hv _ _
  rw [same D f (u:=w) t j (fun v hv => nn v (mem_erase.mp (hc hv)).1)]
  have ni : i ∉ D.live j := fun h => notMem_erase i S (hc h)
  have hit : i ∈ univ \ D.live j := mem_sdiff.mpr ⟨mem_univ _,ni⟩
  have e : (univ \ D.live j).erase i = (S.erase i \ D.live j) ∪ (univ \ S) := by
    ext v;simp;by_cases z : v ∈ S
    · simp [z]
    · have n : v ∉ D.live j := fun hv => z (mem_erase.mp (hc hv)).2
      have ne : v ≠ i := by rintro rfl;exact z hi
      simp [z,n,ne]
  have dis : Disjoint (S.erase i \ D.live j) (univ \ S) := by
    apply disjoint_left.mpr;intro v hv h
    exact (mem_sdiff.mp h).2 (mem_erase.mp (mem_sdiff.mp hv).1).2
  have z : (∑ c, pin w i b i c) = w i b := by simp [pin]
  unfold total
  rw [←mul_prod_erase _ _ hit,z]
  have o := sameTotal (w:=pin w i b) (u:=w) (S:=(univ \ D.live j).erase i)
     (fun v hv => nn v (mem_erase.mp hv).1)
  unfold total at o;rw [o,e,prod_union dis];ring

private theorem dp (D : Dag n s) (f : Bool → ℚ) : ∀ (t) (j : Fin s), j.val < t → ∀ w,
    table D f w t j * total w (univ \ D.live j) = ∑ x, mass w x * f (readAt D x t j) := by
  intro t;induction t with
  | zero => intro j hj;omega
  | succ t ih =>
    intro j hj w;have ok := D.ok j
    rw [table];cases p : D.op j with
    | out b =>
      rw [p] at ok;change D.live j = ∅ at ok
      simp only [readAt,p,ok,sdiff_empty,total_all,← sum_mul];ring
    | test i l r =>
      rw [p] at ok;obtain ⟨al,ar,hi,hl,hr⟩ := ok
      rw [add_mul,←edge (D:=D) (j:=l) false t hi hl,←edge (D:=D) (j:=r) true t hi hr,
        ih l (by omega),ih r (by omega),←sum_add_distrib]
      apply sum_congr rfl;intro x _
      rw [pin_mass,pin_mass,readAt,p];cases e : x i <;> simp [e]
private theorem moment_eq (D : Dag n s) (f : Bool → ℚ) (w : W n) :
    moment D f w = ∑ x, mass w x * f (eval D x) := dp D f _ _ D.root.isLt w
private theorem join_mass (u w : W n) (x : X n) : mass (joinW u w) x = mass u x * mass w x :=
  prod_mul_distrib
private theorem errors (D : Dag n s) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) (u : W n) :
    energy D f a C u = ∑ x, mass u x * (certificate a C x - f (eval D x))^2 := by
  have quad (i) : (∑ j, a i * a j * total (joinW u (joinW (C i) (C j))) univ) =
      ∑ x, mass u x * (a i * mass (C i) x) * certificate a C x := by
    simp_rw [total_all,mul_sum,join_mass];rw [sum_comm]
    apply sum_congr rfl;intro x _;unfold certificate;rw [mul_sum]
    apply sum_congr rfl;intros;ring
  have q : (∑ i, ∑ j, a i * a j * total (joinW u (joinW (C i) (C j))) univ) =
      ∑ x, mass u x * certificate a C x ^ 2 := by
    simp_rw [quad];rw [sum_comm];apply sum_congr rfl;intro x _
    rw [←sum_mul,←mul_sum];unfold certificate;ring
  have cross : (∑ i, a i * moment D f (joinW u (C i))) = ∑ x, mass u x * certificate a C x * f (eval D x) := by
    simp_rw [moment_eq,mul_sum,join_mass];rw [sum_comm];apply sum_congr rfl;intro x _
    unfold certificate;rw [mul_sum,sum_mul];apply sum_congr rfl;intros;ring
  unfold energy;rw [q,cross,moment_eq,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intros;ring

private def Prefix (t : ℕ) (x y : X n) := ∀ i : Fin n, i.val<t → y i=x i
private theorem test (D : Dag n s) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) (t) (x : X n) :
    energy D f a C (mask t x) ≠ 0 ↔ ∃ y, Prefix t x y ∧ certificate a C y ≠ f (eval D y) := by
  rw [errors]
  have z (y : X n) : mass (mask t x) y = if ∀ i : Fin n, i.val<t → y i=x i then 1 else 0 := by
    by_cases h : ∀ i : Fin n, i.val<t → y i=x i
    · rw [if_pos h];apply prod_eq_one;intro i _;exact if_neg (fun no => no.2 (h _ no.1))
    · rw [if_neg h];push Not at h;obtain ⟨i,hi,e⟩ := h
      exact prod_eq_zero (mem_univ i) (if_pos ⟨hi,e⟩)
  rw [Ne,sum_eq_zero_iff_of_nonneg (by intro y _;rw [z];split <;> positivity)]
  simp only [mem_univ,true_implies,z,ite_mul,one_mul,zero_mul,ite_eq_right_iff,sq_eq_zero_iff,sub_eq_zero]
  unfold Prefix;push Not;rfl
private theorem witness (E : W n → ℚ) (P : X n → Prop)
    (spec : ∀ t x, E (mask t x) ≠ 0 ↔ ∃ y, Prefix t x y ∧ P y)
    (start : ∃ y, P y) : P (walk E n) := by
  have each : ∀ t, t≤n → ∃ y, Prefix t (walk E t) y ∧ P y := by
    intro t;induction t with
    | zero => obtain ⟨y,hy⟩ := start;exact fun _ => ⟨y,fun i h => (Nat.not_lt_zero _ h).elim,hy⟩
    | succ t ih =>
      intro ht;have b : t<n := ht
      let i : Fin n := ⟨t,b⟩
      rw [walk,dif_pos b]
      by_cases e : E (mask (t+1) (Function.update (walk E t) i false))=0
      · obtain ⟨y,h,hy⟩ := ih (by omega)
        have agree : Prefix (t+1) (Function.update (walk E t) i (y i)) y := by
          intro j hj;by_cases eq : j=i
          · simp [eq]
          · rw [Function.update_of_ne eq]
            exact h _ (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun he => eq (Fin.ext he)))
        have yi : y i=true := by
          by_contra! ne
          have eq : y i=false := Bool.eq_false_iff.mpr ne
          rw [eq] at agree;exact (spec _ _).mpr ⟨y,agree,hy⟩ e
        rw [yi] at agree
        exact ⟨y,by simpa only [i,decide_eq_true e] using agree,hy⟩
      · change ∃ y, Prefix (t+1) (Function.update (walk E t) i
          (decide (E (mask (t+1) (Function.update (walk E t) i false)) = 0))) y ∧ P y
        rw [decide_eq_false e];exact (spec _ _).mp e
  obtain ⟨y,h,hy⟩ := each n le_rfl
  have eq : y=walk E n := funext fun i => h i i.isLt;exact eq ▸ hy
private theorem correct (D : Dag n s) (f : Bool → ℚ) (a : Fin m → ℚ) (C : Fin m → W n) :
    Check D f a C := by
  have h := test D f a C 0 (fun _ => false)
  have z : mask (n:=n) 0 (fun _ => false) = fun _ _ => 1 := by funext i b;simp [mask]
  rw [z] at h;simp only [Prefix,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and] at h
  refine ⟨?_,fun ne => witness _ _ (test D f a C) (h.mp ne)⟩
  simpa using not_congr h
private theorem transfer {r} (D : Dag n s) (G : Dag n r) (f : Bool → ℚ) (inj : Function.Injective f)
    (a : Fin m → ℚ) (C : Fin m → W n) (model : ∀ x, certificate a C x = f (eval D x)) : Compare D G f a C := by
  obtain ⟨z,ex⟩ := correct G f a C
  simp only [model,inj.eq_iff] at z ex
  exact ⟨z,fun h e => ex h (congrArg f e)⟩


private theorem ortho (S T : Finset (Fin n)) :
    (∑ x, mass (character S) x * mass (character T) x) = if S=T then (2:ℚ)^n else 0 := by
  simp_rw [←join_mass,←total_all];unfold total
  by_cases e : S=T
  · subst T;rw [if_pos rfl]
    have two (i : Fin n) : (∑ b, joinW (character S) (character S) i b) = 2 := by
      by_cases h : i∈S <;> norm_num [Fintype.sum_bool,joinW,character,sign,h]
    simp only [two,prod_const,card_univ,Fintype.card_fin]
  · rw [if_neg e]
    obtain ⟨i,hi⟩ : ∃ i, ¬(i∈S ↔ i∈T) := by by_contra! h;exact e (Finset.ext h)
    apply prod_eq_zero (mem_univ i)
    by_cases h : i∈S <;> by_cases k : i∈T <;> simp [h,k] at hi
    all_goals norm_num [Fintype.sum_bool,joinW,character,sign,h,k]

private theorem recover (D : Dag n s) (S : Fin m → Finset (Fin n)) (hs : Function.Injective S)
    (v : Fin m → ℚ) (h : ∀ x, certificate v (character ∘ S) x = sign (eval D x)) : v = extract D S := by
  funext i;unfold extract;rw [moment_eq]
  apply (eq_div_iff (by positivity : (2:ℚ)^n ≠ 0)).mpr
  simp_rw [←h,certificate,Function.comp_apply,mul_sum];rw [sum_comm]
  have aux (j) : (∑ x, mass (character (S i)) x * (v j * mass (character (S j)) x)) =
      v j * (if i=j then 2^n else 0) := by
    simp_rw [mul_left_comm (mass (character (S i)) _) (v j),←mul_sum,ortho,hs.eq_iff]
  simp_rw [aux];simp
private theorem oneSided : OneSided := by
  intro n s D m S inj C a
  have sound := correct D sign a C
  have uniq : ∀ v, (∀ x, certificate v C x = sign (eval D x)) → v = a := recover D S inj
  have model : (∃ v, ∀ x, certificate v C x = sign (eval D x)) →
      ∀ x, certificate a C x = sign (eval D x) := by
    rintro ⟨v,h⟩;rw [←uniq v h];exact h
  have mono : Function.Injective sign := by intro x y;cases x <;> cases y <;> norm_num [sign]
  exact ⟨⟨fun z => ⟨a,sound.1.mp z⟩,fun e => sound.1.mpr (model e)⟩,
         fun e => ⟨uniq,fun _ G => transfer D G sign mono a _ (model e)⟩⟩
end ProductBDD

theorem solution : ProductBDD.OneSided := by
  exact ProductBDD.oneSided
