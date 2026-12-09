-- Prove2me | solution 1 for DynApproxIdx.Main.two_sided_terminal_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:36:05.143424+00:00
-- url     : https://prove2.me/submissions/17265694-c7cb-493f-967a-37bec47e1d7f

import Definitions.hex_1d.hex_ad.Def_DynApproxIdx_Main_TwoSidedTerminals
open DynApproxIdx.Main DynApproxIdx.Main.TerminalPairs
open scoped BigOperators

private theorem axis_spec (xs : List ℕ) (Q : List Window) :
    (axisHits xs Q).Nonempty ↔ ∃ x∈xs, ∃ A∈Q, covers A x := by
  constructor
  · intro ⟨⟨i,j⟩,h⟩
    exact ⟨xs[i],List.getElem_mem ..,Q[j],List.getElem_mem ..,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨x,hx,A,ha,h⟩
    obtain ⟨i,hi,xi⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j,hj,aj⟩ := List.mem_iff_getElem.mp ha
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change covers Q[j] xs[i]; rwa [aj,xi]⟩⟩

private theorem point_mem (ids : List ℕ) (left right : ℕ → List ℕ) (x y id : ℕ) :
    (x,y,id)∈points ids left right ↔ id∈ids ∧ x∈left id ∧ y∈right id := by
  constructor
  · intro h
    obtain ⟨id',hid',hp⟩ := List.mem_flatMap.mp h
    obtain ⟨x',hx',hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y',hy',eq⟩ := List.mem_map.mp hp
    cases eq
    exact ⟨hid',hx',hy'⟩
  · rintro ⟨i,hx,hy⟩
    exact List.mem_flatMap.mpr ⟨id,i,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩⟩

private theorem rect_spec (ids : List ℕ) (live : Set ℕ) (left right : ℕ → List ℕ) (L R : List Window) (id : ℕ) :
    id∈answers (points ids left right) live L R ↔
      id∈ids ∧ id∈live ∧ (axisHits (left id) L).Nonempty ∧ (axisHits (right id) R).Nonempty := by
  constructor
  · rintro ⟨A,hA,B,hB,i,⟨⟨p,hp,livep⟩,q,hq,x0,x1,y0,y1⟩,z,hz,id'⟩
    have eq1 : p=q := Option.some.inj (hp.symm.trans hq)
    have eq2 : q=z := Option.some.inj (hq.symm.trans hz)
    subst p;subst z
    rcases q with ⟨x,y,idq⟩
    subst id
    obtain ⟨hi,hx,hy⟩ := (point_mem ..).mp (List.mem_of_getElem? hq)
    exact ⟨hi,livep,(axis_spec ..).mpr ⟨x,hx,A,hA,x0,x1⟩,(axis_spec ..).mpr ⟨y,hy,B,hB,y0,y1⟩⟩
  · rintro ⟨hi,liveid,a,b⟩
    obtain ⟨x,hx,A,hA,x0,x1⟩ := (axis_spec ..).mp a
    obtain ⟨y,hy,B,hB,y0,y1⟩ := (axis_spec ..).mp b
    obtain ⟨i,h⟩ := List.getElem?_of_mem ((point_mem ids left right x y id).mpr ⟨hi,hx,hy⟩)
    exact ⟨A,hA,B,hB,i,⟨⟨_,h,liveid⟩,_,h,x0,x1,y0,y1⟩,_,h,rfl⟩

private theorem exact_count (xs ys : List ℕ) (L R : List Window) :
    (rowHits xs ys L R).card=(axisHits xs L).card*(axisHits ys R).card := by
  rw [←Finset.card_product]
  congr 1
  ext i
  simp [rowHits,axisHits]

private theorem budget_split (a b : Option ℕ) (k : ℕ) :
    joint a b k ↔ ∃ i ≤ k, affordable a i ∧ affordable b (k-i) := by
  constructor
  · rintro ⟨u,v,hu,hv,le⟩
    exact ⟨u,by omega,⟨u,hu,le_rfl⟩,v,hv,by omega⟩
  · rintro ⟨i,hi,⟨u,hu,lu⟩,v,hv,lv⟩
    exact ⟨u,v,hu,hv,by omega⟩

private theorem work_convolution (k : ℕ) (b : ℝ) :
    ∑ i ∈ Finset.range (k+1), axisWork i b * axisWork (k-i) b = axisWork k (2*b) := by
  have term (i : ℕ) (hi : i≤k) :
      axisWork i b * axisWork (k-i) b = (k.choose i : ℝ)*b^k/(k.factorial : ℝ) := by
    have fac : (k.choose i : ℝ)*(i.factorial : ℝ)*((k-i).factorial : ℝ)=(k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have exp : b^i*b^(k-i)=b^k := by rw [←pow_add,show i+(k-i)=k by omega]
    unfold axisWork
    field_simp
    calc
      _ = (b^i*b^(k-i))*(k.factorial:ℝ) := by ring
      _ = _ := by rw [exp,←fac];ring
  calc
    _ = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*b^k/(k.factorial : ℝ) :=
      Finset.sum_congr rfl (fun i hi => term i (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ))*b^k/(k.factorial : ℝ) := by rw [←Finset.sum_div,←Finset.sum_mul]
    _ = axisWork k (2*b) := by
      have choose : ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)=(2:ℝ)^k := by exact_mod_cast Nat.sum_range_choose k
      rw [choose,axisWork,mul_pow]

open DynApproxIdx.Main DynApproxIdx.Main.TerminalPairs

private theorem index_mem (pts : List Point) (id i : ℕ) :
    i∈copyIndices pts id ↔ ∃ p, pts[i]?=some p ∧ p.2.2=id := by
  simp only [copyIndices,List.mem_filter,List.mem_range]
  cases h : pts[i]? with
  | none => simp
  | some p =>
    have hi : i < pts.length := (List.getElem?_eq_some_iff.mp h).1
    simp [hi]

private theorem delete_seq (js : List ℕ) (S : Set ℕ) (hj : js.Nodup) (hs : ∀ i∈js, i∈S) :
    RRValidFrom S (js.map RROp.del) ∧
    (js.map RROp.del).foldl (fun (T : Set ℕ) o => o.apply T) S = {i | i∈S ∧ i∉js} := by
  induction js generalizing S with
  | nil => simp [RRValidFrom]
  | cons j js ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hj
    have hh := hs j (.head _)
    have next (i : ℕ) (hi : i∈js) : i∈S \ {j} :=
      ⟨hs i (.tail _ hi),fun eq => hn (by rwa [←(Set.mem_singleton_iff.mp eq)])⟩
    obtain ⟨valid,eq⟩ := ih (S \ {j}) ht next
    refine ⟨⟨hh,valid⟩,?_⟩
    change (js.map RROp.del).foldl (fun (T : Set ℕ) o => o.apply T) (S \ {j}) = _
    rw [eq]
    ext i
    simp only [Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_singleton_iff,List.mem_cons,not_or]
    tauto

private theorem delete_copies (pts : List Point) (live : Set ℕ) (id : ℕ) (hl : id∈live) :
    RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
    ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) o => o.apply T) (active pts live)
      = active pts (live \ {id}) := by
  have nodup : (copyIndices pts id).Nodup := List.Nodup.filter _ List.nodup_range
  have present (i : ℕ) (h : i∈copyIndices pts id) : i∈active pts live := by
    obtain ⟨p,hp,e⟩ := (index_mem ..).mp h
    exact ⟨p,hp,e.symm ▸ hl⟩
  obtain ⟨v,e⟩ := delete_seq _ _ nodup present
  refine ⟨v,e.trans ?_⟩
  ext i
  constructor
  · rintro ⟨⟨p,hp,livep⟩,rest⟩
    exact ⟨p,hp,livep,fun eq => rest ((index_mem ..).mpr ⟨p,hp,eq⟩)⟩
  · rintro ⟨p,hp,l,r⟩
    refine ⟨⟨p,hp,l⟩,?_⟩
    intro hi
    obtain ⟨q,hq,e⟩ := (index_mem ..).mp hi
    cases Option.some.inj (hp.symm.trans hq)
    exact r e

open DynApproxIdx.Main DynApproxIdx.Main.TerminalPairs
open scoped BigOperators

theorem solution (ids : List ℕ) (live : Set ℕ) (k : ℕ)
    (left right : ℕ → ℕ → List ℕ) (L R : ℕ → List Window)
    (a b : ℕ → Option ℕ)
    (lspec : ∀ i≤k, ∀ id∈ids, (axisHits (left i id) (L i)).Nonempty ↔ affordable (a id) i)
    (rspec : ∀ i≤k, ∀ id∈ids, (axisHits (right i id) (R i)).Nonempty ↔ affordable (b id) i) :
    (∀ id, (∃ i≤k, id∈answers (points ids (left i) (right (k-i))) live (L i) (R (k-i))) ↔
      id∈ids ∧ id∈live ∧ joint (a id) (b id) k) ∧
    (∀ pts id, id∈live → RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) o => o.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id (c : ℕ),
      (∀ i≤k, (axisHits (left i id) (L i)).card ≤ c^i) →
      (∀ i≤k, (axisHits (right i id) (R i)).card ≤ c^i) →
      ∑ i ∈ Finset.range (k+1), (rowHits (left i id) (right (k-i) id) (L i) (R (k-i))).card
        ≤ (k+1)*c^k) ∧
    (∀ (f g : ℕ → ℕ) (u v z : ℝ), 0≤u → 0≤z →
      (∀ i≤k, (f i : ℝ) ≤ u*axisWork i z) → (∀ i≤k, (g i : ℝ) ≤ v*axisWork i z) →
      (↑(∑ i ∈ Finset.range (k+1), f i * g (k-i)) : ℝ) ≤ u*v*axisWork k (2*z)) := by
  refine ⟨?_,fun pts id h => delete_copies pts live id h,?_,?_⟩
  · intro id
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨hiid,hl,ha,hb⟩ := (rect_spec ..).mp h
      exact ⟨hiid,hl,(budget_split ..).mpr ⟨i,hi,(lspec i hi id hiid).mp ha,
        (rspec (k-i) (Nat.sub_le ..) id hiid).mp hb⟩⟩
    · rintro ⟨hiid,hl,hab⟩
      obtain ⟨i,hi,ha,hb⟩ := (budget_split ..).mp hab
      exact ⟨i,hi,(rect_spec ..).mpr ⟨hiid,hl,(lspec i hi id hiid).mpr ha,
        (rspec (k-i) (Nat.sub_le ..) id hiid).mpr hb⟩⟩
  · intro id c hl hr
    calc
      _ ≤ ∑ _i ∈ Finset.range (k+1), c^k := by
        apply Finset.sum_le_sum
        intro i hi
        have h : i≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [exact_count,←show c^i*c^(k-i)=c^k by rw [←pow_add,show i+(k-i)=k by omega]]
        exact Nat.mul_le_mul (hl i h) (hr _ (Nat.sub_le ..))
      _ = _ := by simp
  · intro f g u v z hu hz hf hg
    push_cast
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), u*v*(axisWork i z * axisWork (k-i) z) := by
        apply Finset.sum_le_sum
        intro i hi
        have pos : 0 ≤ u*axisWork i z := by unfold axisWork; positivity
        have h := mul_le_mul (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hg (k-i) (Nat.sub_le k i))
          (Nat.cast_nonneg _) pos
        convert h using 1 <;> ring
      _ = _ := by rw [←Finset.mul_sum,work_convolution]
