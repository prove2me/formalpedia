-- Prove2me | solution 1 for P06NAEBidirectionalDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T05:26:19.329986+00:00
-- url     : https://prove2.me/submissions/b335e988-1766-4ab0-8bd6-20e52fe53bf7

import Definitions.hex_de.hex_be.Def_P06NAETransfer

namespace TripleNAE
variable {A B R V : Type} {n d s K : Nat} [CommRing R]

theorem ev_sub (f : A → Exp B) (v : B → R) (p : Exp A) :
    ev v (subst f p) = ev (fun i => ev v (f i)) p := by
  induction p <;> simp_all [ev,subst]

theorem deg_sub (f : A → Exp B) (hf : ∀ i, deg (f i) ≤ K) (p : Exp A) :
    deg (subst f p) ≤ K*deg p := by
  induction p with
  | one => simp [deg,subst]
  | atom i => simpa [deg,subst] using hf i
  | add u v hu hv =>
    simp only [subst,deg]
    exact max_le (hu.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (hv.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  | mul u v hu hv => simp only [subst,deg,Nat.mul_add]; exact Nat.add_le_add hu hv

theorem degree_sub (f : A → Exp B) (hf : ∀ i, deg (f i) ≤ K) (p : Exp A) (hp : Degree p d) :
    Degree (subst f p) (K*d) := by
  obtain ⟨q,hq,he⟩ := hp
  refine ⟨subst f q,(deg_sub f hf q).trans (Nat.mul_le_mul_left _ hq),?_⟩
  intro S _ h₂ u
  rw [ev_sub,ev_sub,he S h₂]

theorem inventory (f : A → Exp B) (bank : List (Exp B)) (hf : ∀ i, ∀ t ∈ gates (f i), t ∈ bank)
    (p : Exp A) (q : Exp B) (hq : q ∈ gates (subst f p)) :
    q ∈ bank ∨ ∃ w ∈ gates p, subst f w = q := by
  induction p with
  | one => simp [subst,gates] at hq
  | atom i => exact .inl (hf i q hq)
  | add l r il ir | mul l r il ir =>
    simp only [subst,gates,List.mem_cons,List.mem_append] at hq
    rcases hq with rfl|h|h
    · right; exact ⟨_,List.mem_cons_self, rfl⟩
    · rcases il h with h|⟨w,hw,he⟩
      · exact .inl h
      · exact .inr ⟨w,by simp [gates,hw],he⟩
    · rcases ir h with h|⟨w,hw,he⟩
      · exact .inl h
      · exact .inr ⟨w,by simp [gates,hw],he⟩

theorem size_sub (f : A → Exp B) (bank : List (Exp B)) (hf : ∀ i, ∀ t ∈ gates (f i), t ∈ bank)
    (hb : bank.length ≤ K) (p : Exp A) (hp : Size p s) : Size (subst f p) (s+K) := by
  obtain ⟨L,hL,he⟩ := hp
  refine ⟨L.map (subst f) ++ bank,by simp; omega,?_⟩
  intro q hq
  rcases inventory f bank hf p q hq with h|⟨w,hw,he'⟩
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,he _ hw,he'⟩)

theorem bank_length (l : List (Fin n)) (f : Fin n → List (Exp B)) (h : ∀ i, (f i).length = K) :
    (l.flatMap f).length = K*l.length := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem fsize (E : Triples V n) (p : Exp (Old V n)) (hp : Size p s) :
    Size (subst (forward E) p) (s+6*n) := by
  let f := fun j : Fin n => gates (forward E (.right j))
  apply size_sub (forward E) ((List.finRange n).flatMap f) _ _ p hp
  · intro i t ht
    cases i with
    | x i | bool i => simp [forward,gates] at ht
    | left j =>
      refine List.mem_flatMap.mpr ⟨j,by simp,?_⟩
      change t ∈ _ :: ([] ++ gates (leftRep E j))
      exact List.mem_cons_of_mem _ ht
    | right j => exact List.mem_flatMap.mpr ⟨j,by simp,ht⟩
  · rw [bank_length _ f (K:=6) (by intro j; rfl),List.length_finRange]

theorem bsize (p : Exp (New V n)) (hp : Size p s) : Size (subst backward p) (s+n) := by
  let f := fun j : Fin n => gates (backward (V:=V) (.pair j))
  apply size_sub backward ((List.finRange n).flatMap f) _ _ p hp
  · intro i t ht
    cases i with
    | x i | bool i => simp [backward,gates] at ht
    | pair j => exact List.mem_flatMap.mpr ⟨j,by simp,ht⟩
  · rw [bank_length _ f (K:=1) (by intro j; rfl),List.length_finRange,Nat.one_mul]

theorem bridge (h₂ : (2:R) = 0) (x y z : R) :
    x * (x*y*z + (1+x)*(1+y)*(1+z)) + (1+y+z)*(x*x+x) = x*y*z := by
  calc
    _ = x*y*z + 2 * (x*x*y*z+(1+y+z)*(x*x+x)) := by ring
    _ = _ := by rw [h₂,zero_mul,add_zero]

theorem forward_strong (h₂ : (2:R) = 0) (E : Triples V n) (v : V → R) :
    (fun i => ev (new E v) (forward E i)) = old E v := by
  have h (j : Fin n) : ev (new E v) (leftRep E j) = old E v (.left j) :=
    bridge h₂ (v (E j).1) (v (E j).2.1) (v (E j).2.2)
  funext i
  cases i with
  | x _ | bool _ => rfl
  | left j => exact h j
  | right j =>
    change old E v (.left j) + old E v (.right j) + ev (new E v) (leftRep E j) = _
    rw [h,add_comm _ (old E v (.right j)),add_assoc,← two_mul,h₂,zero_mul,add_zero]

theorem transfer (E : Triples V n) (p : Exp (Old V n)) (h : Original E p d s) :
    Reduced E (subst (forward E) p) (2*d) (s+6*n) := by
  refine ⟨degree_sub _ (by intro i; cases i <;> exact Nat.le_of_ble_eq_true rfl) p h.1, fsize E p h.2.1,?_⟩
  intro S _ h₂ v
  have hz : (fun i => ev (newZero v) (forward E i)) = oldZero v := by
    funext i; cases i <;> simp [forward,leftRep,ev,newZero,oldZero]
  rw [ev_sub,ev_sub,hz,forward_strong h₂]
  exact h.2.2 S h₂ v

theorem reverse (E : Triples V n) (p : Exp (New V n)) (h : Reduced E p d s) :
    Original E (subst backward p) d (s+n) := by
  have hd := degree_sub backward (K:=1) (by intro i; cases i <;> exact Nat.le_refl 1) p h.1
  rw [Nat.one_mul] at hd
  refine ⟨hd,bsize p h.2.1,?_⟩
  intro S _ h₂ v
  have hz : (fun i => ev (oldZero v) (backward (n:=n) i)) = newZero v := by
    funext i; cases i <;> simp [backward,ev,oldZero,newZero]
  have ht : (fun i => ev (old E v) (backward i)) = new E v := by funext i; cases i <;> rfl
  rw [ev_sub,ev_sub,hz,ht]
  exact h.2.2 S h₂ v

end TripleNAE

theorem solution : ∀ (V : Type) (n : Nat) (E : TripleNAE.Triples V n) (d s : Nat),
    (∀ p, TripleNAE.Original E p d s → TripleNAE.Reduced E (TripleNAE.subst (TripleNAE.forward E) p) (2*d) (s+6*n)) ∧
    (∀ p, TripleNAE.Reduced E p d s → TripleNAE.Original E (TripleNAE.subst TripleNAE.backward p) d (s+n)) := by
  intro V n E d s
  exact ⟨TripleNAE.transfer E,TripleNAE.reverse E⟩
