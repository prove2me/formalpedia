-- Prove2me | solution 1 for P11BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:17:26.053506+00:00
-- url     : https://prove2.me/submissions/53349c15-b597-40f0-85ef-9d27e60b9e93

import Definitions.hex_5c.hex_3a.Def_P11BResult
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

namespace Channels
open Polynomial Finset
noncomputable section
/-- Exact product rule for one pair of residue channels, including the carry. -/
private theorem productRule (q r s : ℕ) (A B : F₂[X]) :
    channelTerm q r A * channelTerm q s B =
      channelTerm q ((r + s) % q) (X ^ ((r + s) / q) * A * B) := by
  let t := (r + s) % q
  let h := (r + s) / q
  have hdecomp : r + s = t + q * h := by
    have hm := Nat.mod_add_div (r + s) q
    dsimp [t, h]
    omega
  have hmon : (X ^ r : F₂[X]) * X ^ s = X ^ t * (X ^ q) ^ h := by
    calc
      X ^ r * X ^ s = X ^ (r + s) := by rw [← pow_add]
      _ = X ^ (t + q * h) := by rw [hdecomp]
      _ = X ^ t * X ^ (q * h) := by rw [← pow_add]
      _ = X ^ t * (X ^ q) ^ h := by rw [pow_mul]
  have h₁ := map_mul (Polynomial.compRingHom (X ^ q)) (X ^ h) (A * B)
  have h₂ := map_mul (Polynomial.compRingHom (X ^ q)) A B
  have hcomp : (X ^ h * A * B).comp (X ^ q) =
      (X ^ q) ^ h * (A.comp (X ^ q)) * (B.comp (X ^ q)) := by
    calc
      (X ^ h * A * B).comp (X ^ q) =
          ((X ^ h) * (A * B)).comp (X ^ q) := by congr 1; ring
      _ = (X ^ h).comp (X ^ q) * (A * B).comp (X ^ q) := by
            simpa only [Polynomial.coe_compRingHom_apply] using h₁
      _ = (X ^ q) ^ h * A.comp (X ^ q) * B.comp (X ^ q) := by
            rw [Polynomial.X_pow_comp]
            have h₂' : (A * B).comp (X ^ q) =
                A.comp (X ^ q) * B.comp (X ^ q) := by
              simpa only [Polynomial.coe_compRingHom_apply] using h₂
            rw [h₂']
            ring
  change (X ^ r * A.comp (X ^ q)) * (X ^ s * B.comp (X ^ q)) =
    X ^ t * (X ^ h * A * B).comp (X ^ q)
  rw [hcomp]
  calc
    (X ^ r * A.comp (X ^ q)) * (X ^ s * B.comp (X ^ q)) =
        (X ^ r * X ^ s) * (A.comp (X ^ q) * B.comp (X ^ q)) := by ring
    _ = (X ^ t * (X ^ q) ^ h) *
          (A.comp (X ^ q) * B.comp (X ^ q)) := by rw [hmon]
    _ = X ^ t * ((X ^ q) ^ h * A.comp (X ^ q) * B.comp (X ^ q)) := by ring

/-- For residues below q, multiplication creates at most one carry. -/
private theorem carry (q r s : ℕ) (hq : 2 ≤ q)
    (hr : r < q) (hs : s < q) : (r + s) / q ≤ 1 := by
  have hsum : r + s < 2 * q := by omega
  have hdiv : (r + s) / q < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 hsum
  omega

variable {q k n : ℕ} {A : Set P}
private theorem available (p : Pool A n) : X ∈ A ∧ ∀ c, C c ∈ A := by
  induction p with
  | base => exact ⟨Or.inl rfl,fun c => Or.inr ⟨c,rfl⟩⟩
  | add _ _ _ ih | mul _ _ _ ih => exact ⟨Set.mem_insert_of_mem _ ih.1,fun c => Set.mem_insert_of_mem _ (ih.2 c)⟩
private theorem zero (p : Pool A n) : (0:P) ∈ A := by simpa using (available p).2 0
private theorem termAdd (r) (f g : P) :
    channelTerm q r (f+g) = channelTerm q r f + channelTerm q r g := by
  simp [channelTerm,Polynomial.add_comp,mul_add]
private theorem termZero (r) : channelTerm q r 0 = 0 := by simp [channelTerm]
private theorem lift {B : Set P} {f S} (s : A ⊆ B) (h : Represents q k A f S) : Represents q k B f S := by
  obtain ⟨l,r,v,hv,z,e⟩ := h;exact ⟨l,r,v,fun i => s (hv i),z,e⟩

private theorem batch {I : Type} (U : Finset I) (dest : I → ℕ) (val : I → P) (g : ℕ)
    (bit : ∀ i ∈ U, dest i < q) (hk : (U.image dest).card ≤ k)
    (start : Pool A n) (get : ∀ i ∈ U, ∀ {B m}, A ⊆ B → Pool B m →
      ∃ B' m', Pool B' m' ∧ B ⊆ B' ∧ val i ∈ B' ∧ m' ≤ m+g) :
    ∃ T h, Pool T h ∧ A ⊆ T ∧ h ≤ n+U.card*(g+1) ∧
      Represents q k T (∑ i ∈ U, channelTerm q (dest i) (val i)) (U.image dest) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨A,n,start,Set.Subset.rfl,by simp,hk,by simp,fun _ => 0,fun _ => zero start,by simp,by simp⟩
  | @insert i U ni ih =>
    have sub : U ⊆ insert i U := subset_insert ..
    obtain ⟨B,m,p,s,l,_,_,v,hv,z,e⟩ := ih (fun j hj => bit j (sub hj))
      ((card_le_card (image_subset_image sub)).trans hk) (fun j hj => get j (sub hj))
    obtain ⟨T,h,a,t,y,b⟩ := get i (mem_insert_self ..) s p
    let r := dest i
    let R := insert (val i + v r) T
    let w := Function.update v r (val i + v r)
    have step : Pool R (h+1) := Pool.add a y (t (hv r))
    have sr : B ⊆ R := t.trans (Set.subset_insert ..)
    refine ⟨R,h+1,step,s.trans sr,?_,hk,?_,w,?_,?_,?_⟩
    · rw [card_insert_of_notMem ni,add_mul,one_mul];omega
    · intro j hj;obtain ⟨x,hx,rfl⟩ := mem_image.mp hj;exact bit x hx
    · intro j;by_cases eq : j=r
      · subst j;rw [show w r=val i+v r by simp [w]];exact Set.mem_insert _ _
      · rw [show w j=v j by simp [w,eq]];exact sr (hv j)
    · intro j hj;rw [image_insert,mem_insert,not_or] at hj
      simpa [w,show j ≠ r from hj.1] using z j hj.2
    · let J := (insert i U).image dest
      have expand (j) : channelTerm q j (w j) = (if j=r then channelTerm q r (val i) else 0) + channelTerm q j (v j) := by
        by_cases eq : j=r
        · subst j;simp [w,termAdd]
        · simp [w,eq]
      have u : (∑ j ∈ J, channelTerm q j (v j)) = ∑ j ∈ U.image dest, channelTerm q j (v j) := by
        symm;apply sum_subset (image_subset_image sub)
        intro j _ h;rw [z j h,termZero]
      have rj : r ∈ J := mem_image_of_mem _ (mem_insert_self ..)
      change (∑ j ∈ J, channelTerm q j (w j)) = _
      simp_rw [expand];rw [sum_add_distrib,u,e,sum_ite_eq',if_pos rj,sum_insert ni]

private theorem cellAdd (p : Pool A n) (S : Finset ℕ) (hk : S.card≤k)
    (bit : ∀ i ∈ S, i < q) (v w : ℕ → P) (hv : ∀ i, v i ∈ A) (hw : ∀ i, w i ∈ A) :
    ∃ T h, Pool T h ∧ A ⊆ T ∧ h ≤ n+S.card*2 ∧
      Represents q k T (∑ i ∈ S, channelTerm q i (v i+w i)) S := by
  simpa using (batch S id (fun i => v i + w i) 1 bit (by simpa) p
    (fun i _ _ m s b => ⟨_,m+1,Pool.add b (s (hv i)) (s (hw i)),Set.subset_insert ..,Set.mem_insert ..,le_rfl⟩))

private theorem combine {f g S T} (p : Pool A n) (hq : 2≤q)
    (hf : Represents q k A f S) (hg : Represents q k A g T) (hk : (join q S T).card≤k) :
    ∃ B m, Pool B m ∧ A ⊆ B ∧ m ≤ n+3*k^2 ∧ Represents q k B (f*g) (join q S T) := by
  obtain ⟨sf,rf,v,hv,_,rfl⟩ := hf;obtain ⟨sg,rg,w,hw,_,rfl⟩ := hg
  let d := fun z : ℕ × ℕ => (z.1+z.2)%q
  let c := fun z : ℕ × ℕ => (z.1+z.2)/q
  let val := fun z : ℕ × ℕ => X^(c z)*v z.1*w z.2
  have small (z) (hz : z ∈ S ×ˢ T) : c z ≤ 1 := carry q _ _ hq (rf _ (mem_product.mp hz).1) (rg _ (mem_product.mp hz).2)
  obtain ⟨B,m,b,s,l,a⟩ := batch (q:=q) (k:=k) (S ×ˢ T) d val 2
    (fun _ _ => Nat.mod_lt _ (by omega)) hk p (by
      intro z hz D t sub pool
      have pow : X^(c z) ∈ D := by
        rcases Nat.eq_zero_or_pos (c z) with r|r
        · rw [r,pow_zero];simpa using (available pool).2 1
        · rw [show c z=1 by have := small z hz;omega,pow_one];exact (available pool).1
      have p1 := Pool.mul pool pow (sub (hv z.1))
      exact ⟨_,_,Pool.mul p1 (Set.mem_insert ..) (Set.mem_insert_of_mem _ (sub (hw z.2))),
        (Set.subset_insert ..).trans (Set.subset_insert ..), Set.mem_insert ..,le_rfl⟩)
  refine ⟨_,_,b,s,?_,?_⟩
  · rw [card_product] at l;nlinarith [Nat.mul_le_mul sf sg]
  · have eq : (∑ z ∈ S ×ˢ T, channelTerm q (d z) (val z)) =
        (∑ i ∈ S, channelTerm q i (v i))*(∑ j ∈ T, channelTerm q j (w j)) := by
      rw [sum_product,sum_mul];simp_rw [mul_sum,productRule];rfl
    rw [←eq];exact a

private theorem sumGate {f g S T} (p : Pool A n) (hk : 1 ≤ k)
    (hf : Represents q k A f S) (hg : Represents q k A g T) (cap : (S ∪ T).card≤k) :
    ∃ B m, Pool B m ∧ A ⊆ B ∧ m ≤ n+3*k^2 ∧ Represents q k B (f+g) (S ∪ T) := by
  obtain ⟨_,rf,v,hv,zf,rfl⟩ := hf;obtain ⟨_,rg,w,hw,zg,rfl⟩ := hg
  have bit : ∀ i ∈ S ∪ T, i<q := fun i hi => (mem_union.mp hi).elim (rf i) (rg i)
  obtain ⟨B,m,b,s,l,a⟩ := cellAdd p _ cap bit v w hv hw
  have left : (∑ i ∈ S, channelTerm q i (v i)) = ∑ i ∈ S∪T, channelTerm q i (v i) :=
    sum_subset subset_union_left (fun i _ hi => by rw [zf _ hi,termZero])
  have right : (∑ i ∈ T, channelTerm q i (w i)) = ∑ i ∈ S∪T, channelTerm q i (w i) :=
    sum_subset subset_union_right (fun i _ hi => by rw [zg _ hi,termZero])
  refine ⟨B,m,b,s,by nlinarith,?_⟩
  rw [left,right,←sum_add_distrib];simp_rw [←termAdd];exact a

private theorem input {r : ℕ} {v : P} (p : Pool A n) (hk : 1≤k) (hr : r<q) (hv : v ∈ A) :
    Represents q k A (channelTerm q r v) {r} := by
  refine ⟨by simpa using hk,by simpa using hr,fun i => if i=r then v else 0,?_,?_,by simp⟩
  · intro i
    by_cases e : i = r
    · simpa [e] using hv
    · simpa [e] using zero p
  · intro i hi
    exact if_neg (by simpa using hi)

private def Built (q k : ℕ) (G : Set Gate) (s : ℕ) :=
    ∃ A m, Pool A m ∧ m ≤ s*(3*k^2) ∧ ∀ p S, (p,S) ∈ G → Represents q k A p S
private theorem more {G : Set Gate} {s : ℕ} {f S} (p : Pool A n) (bound : n ≤ s*(3*k^2))
    (prev : ∀ g T, (g,T) ∈ G → Represents q k A g T)
    (h : ∃ B m, Pool B m ∧ A ⊆ B ∧ m ≤ n+3*k^2 ∧ Represents q k B f S) :
    Built q k (insert (f,S) G) (s+1) := by
  obtain ⟨B,m,b,sub,l,e⟩ := h
  refine ⟨B,m,b,by rw [add_mul,one_mul];omega,?_⟩
  intro g T ht
  rcases Set.mem_insert_iff.mp ht with eq|old
  · cases eq;exact e
  · exact lift sub (prev g T old)

private theorem compile : Compression := by
  intro q k hq hk G n source
  change Built q k G n
  induction source with
  | nil => exact ⟨_,0,Pool.base,Nat.zero_le _,fun _ _ h => h.elim⟩
  | var _ ih =>
    obtain ⟨A,t,p,l,prev⟩ := ih
    apply more p l prev
    refine ⟨A,t,p,Set.Subset.rfl,Nat.le_add_right ..,?_⟩
    have one : (1:P) ∈ A := by simpa using (available p).2 1
    simpa [channelTerm] using input p hk (show 1<q by omega) one
  | lit c _ ih =>
    obtain ⟨A,t,p,l,prev⟩ := ih
    apply more p l prev
    exact ⟨A,t,p,Set.Subset.rfl,Nat.le_add_right ..,by
      simpa [channelTerm] using input p hk (show 0<q by omega) ((available p).2 c)⟩
  | add _ i j cap ih =>
    obtain ⟨A,t,p,l,prev⟩ := ih
    exact more p l prev (sumGate p hk (prev _ _ i) (prev _ _ j) cap)
  | mul _ i j cap ih =>
    obtain ⟨A,t,p,l,prev⟩ := ih
    exact more p l prev (combine p hq (prev _ _ i) (prev _ _ j) cap)
end
end Channels

theorem solution : Channels.Compression := by
  exact Channels.compile
