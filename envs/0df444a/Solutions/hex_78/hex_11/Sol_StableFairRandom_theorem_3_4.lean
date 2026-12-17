-- Prove2me | solution 1 for StableFairRandom.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:29.563533+00:00
-- url     : https://prove2.me/submissions/3930cd95-f7ef-40c6-bfd7-9c9830c6cdc8

import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
open StableFairRandom
namespace StableScheduleProof
variable {K A : Type*} [CompleteLinearOrder A]
private structure Rule (C : (K → A) → K → A) : Prop where
  feasible : ∀ x, C x ≤ x
  cons : ∀ {x y}, C x ≤ y → y ≤ x → C y = C x
  pers : ∀ {x y}, y ≤ x → C x ⊓ y ≤ C y

private def Sat (C : (K → A) → K → A) (x : K → A) (i : K) := ∀ y, x ≤ y → C y i ≤ x i
private def Stable (C D : (K → A) → K → A) (x : K → A) :=
  C x = x ∧ D x = x ∧ ∀ i, Sat C x i ∨ Sat D x i
private def Offers (C D : (K → A) → K → A) (x a b : K → A) :=
  a ⊔ b = ⊤ ∧ a ⊓ b = x ∧ C a = x ∧ D b = x

private theorem Rule.station {C : (K → A) → K → A} (c : Rule C) (u v : K → A) :
    C (C u ⊔ v) = C (u ⊔ v) := by
  apply c.cons _ (sup_le_sup_right (c.feasible u) v)
  intro i
  have h := c.pers (show u ≤ u ⊔ v from le_sup_left) i
  have h' := c.feasible (u ⊔ v) i
  change min (C (u ⊔ v) i) (u i) ≤ C u i at h
  change C (u ⊔ v) i ≤ max (u i) (v i) at h'
  change C (u ⊔ v) i ≤ max (C u i) (v i)
  grind [le_total (u i) (v i)]
private theorem Rule.union_eq {C : (K → A) → K → A} (c : Rule C) (u v : K → A) :
    C (u ⊔ v) = C (C u ⊔ C v) := by
  rw [← c.station, sup_comm (C u), ← c.station v, sup_comm]
private theorem Rule.fixed {C : (K → A) → K → A} (c : Rule C) (a) : C (C a) = C a :=
  c.cons le_rfl (c.feasible a)

private theorem Rule.sat_full {C : (K → A) → K → A} (c : Rule C) {a x : K → A}
    (hx : C a = x) (i : K) (ha : a i = ⊤) : Sat C x i := by
  intro y hxy
  have h := c.pers (show a ≤ a ⊔ y from le_sup_left) i
  have he : C (a ⊔ y) = C y := by rw [← c.station,hx,sup_eq_right.mpr hxy]
  rw [he,hx] at h
  change min (C y i) (a i) ≤ x i at h
  simpa [ha] using h

private theorem Offers.stable {C D : (K → A) → K → A} (c : Rule C) (d : Rule D)
    {x a b} (h : Offers C D x a b) : Stable C D x := by
  refine ⟨h.2.2.1 ▸ c.fixed a,h.2.2.2 ▸ d.fixed b,fun i => ?_⟩
  have hi : max (a i) (b i) = ⊤ := congrFun h.1 i
  rcases max_choice (a i) (b i) with he | he
  · exact Or.inl (c.sat_full h.2.2.1 i (he.symm.trans hi))
  · exact Or.inr (d.sat_full h.2.2.2 i (he.symm.trans hi))

private theorem Rule.expand [Fintype K] [DecidableEq K] {C : (K → A) → K → A} (c : Rule C)
    {x : K → A} (hx : C x = x) (s : Finset K) (hs : ∀ i ∈ s, Sat C x i) :
    C (fun i => if i ∈ s then ⊤ else x i) = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert i s hi ih =>
    let u (j : K) := if j = i then ⊤ else x j
    have hxu : x ≤ u := fun j => by dsimp [u]; split <;> simp
    have hu : C u = x := by
      have hle : C u ≤ x := by
        intro j
        by_cases h : j = i
        · subst j; exact hs i (by simp) u hxu
        · simpa [u,h] using c.feasible u j
      exact (c.cons hle hxu).symm.trans hx
    let v (j : K) := if j ∈ s then ⊤ else x j
    have hv : C v = x := ih (fun j hj => hs j (by simp [hj]))
    have he : (fun j => if j ∈ insert i s then ⊤ else x j) = u ⊔ v := by
      ext j
      by_cases h : j = i <;> by_cases h' : j ∈ s <;> simp [u,v,h,h',hi]
    rw [he,c.union_eq,hu,hv,sup_idem,hx]

private theorem Stable.offers [Fintype K] {C D : (K → A) → K → A} (c : Rule C) (d : Rule D)
    {x : K → A} (h : Stable C D x) : ∃ a b, Offers C D x a b := by
  classical
  let s := Finset.univ.filter (Sat C x)
  let t := Finset.univ \ s
  refine ⟨(fun i => if i ∈ s then ⊤ else x i), (fun i => if i ∈ t then ⊤ else x i), ?_, ?_,
    c.expand h.1 s (fun i hi => (Finset.mem_filter.mp hi).2),
    d.expand h.2.1 t (fun i hi => (h.2.2 i).resolve_left (by
      simpa [t,s] using hi))⟩
  all_goals ext i; by_cases hi : i ∈ s <;> simp [t,hi]

private noncomputable def opposite (C : (K → A) → K → A) (a : K → A) (i : K) :=
  if C a i = a i then ⊤ else C a i
private theorem Rule.opposite_anti {C : (K → A) → K → A} (c : Rule C) : Antitone (opposite C) := by
  intro a b h i
  by_cases he : C a i = a i
  · simp [opposite,he]
  have hlt := lt_of_le_of_ne (c.feasible a i) he
  have hmin : min (C b i) (a i) ≤ C a i := c.pers h i
  have hle : C b i ≤ C a i := (min_le_iff.mp hmin).resolve_right hlt.not_ge
  have hh : C b i ≠ b i := (hle.trans_lt (hlt.trans_le (h i))).ne
  simp [opposite,he,hh,hle]
private theorem pref_exists [Fintype K] {C D : (K → A) → K → A} (c : Rule C) (d : Rule D) :
    ∃ x, Stable C D x ∧ ∀ y, Stable C D y → C (x ⊔ y) = x := by
  classical
  let f : (K → A) →o (K → A) := ⟨fun a => opposite D (opposite C a),
    d.opposite_anti.comp c.opposite_anti⟩
  let a := f.gfp
  let b := opposite C a
  have ha : opposite D b = a := f.map_gfp
  have hc (i) : min (a i) (b i) = C a i := by
    dsimp [b,opposite]
    split <;> grind [c.feasible a i]
  have hd (i) : min (a i) (b i) = D b i := by
    conv_lhs => lhs; rw [← ha]
    dsimp [opposite]
    split <;> grind [d.feasible b i]
  have h : Offers C D (a ⊓ b) a b := by
    refine ⟨?_,rfl,funext (fun i => (hc i).symm),funext (fun i => (hd i).symm)⟩
    ext i
    by_cases H : C a i = a i
    · simp [b,opposite,H]
    · have hbi : b i = C a i := if_neg H
      have he : D b i = b i := (hd i).symm.trans ((hc i).trans hbi.symm)
      have hai : a i = ⊤ := (congrFun ha i).symm.trans (if_pos he)
      simp [hai]
  refine ⟨_,h.stable c d,?_⟩
  intro y hy
  obtain ⟨u,v,hu⟩ := hy.offers c d
  have hUV : opposite C u ≤ v := by
    intro i
    have meet : min (u i) (v i) = y i := congrFun hu.2.1 i
    have ct := congrFun hu.2.2.1 i
    by_cases H : C u i = u i
    · by_cases htop : v i = ⊤
      · simp [htop]
      · have eq : u i = ⊤ := by
          have := congrFun hu.1 i
          change max (u i) (v i) = ⊤ at this
          grind [max_choice (u i) (v i)]
        have : v i = ⊤ := by grind [min_def]
        contradiction
    · rw [opposite,if_neg H,ct,← meet]
      exact min_le_right .. 
  have hVU : u ≤ opposite D v := by
    intro i
    have meet : min (u i) (v i) = y i := congrFun hu.2.1 i
    have ct := congrFun hu.2.2.2 i
    by_cases H : D v i = v i
    · simp [opposite,H]
    · have he : y i = u i := by grind [min_def]
      rw [opposite,if_neg H,ct,he]
  have hua : u ≤ a := f.le_gfp (hVU.trans (d.opposite_anti hUV))
  have hya : y ≤ a := (hu.2.2.1 ▸ c.feasible u).trans hua
  rw [← h.2.2.1,c.station,sup_eq_left.mpr hya]

private theorem Offers.swap {C D : (K → A) → K → A} {x a b} (h : Offers C D x a b) :
    Offers D C x b a := ⟨sup_comm b a ▸ h.1,inf_comm b a ▸ h.2.1,h.2.2.2,h.2.2.1⟩

private theorem joinOffers {C D : (K → A) → K → A} (c : Rule C) (d : Rule D)
    (m : (K → A) → ℝ) (hm : StrictMono m) (hw : Monotone (m ∘ C)) (hf : Monotone (m ∘ D))
    {x a b y u v} (h : Offers C D x a b) (g : Offers C D y u v) :
    Offers C D (C (x ⊔ y)) (a ⊔ u) (b ⊓ v) := by
  let L := a ⊔ u
  let R := b ⊓ v
  have top : L ⊔ R = ⊤ := by
    ext i
    have hx : max (a i) (b i) = ⊤ := congrFun h.1 i
    have hy : max (u i) (v i) = ⊤ := congrFun g.1 i
    change max (max (a i) (u i)) (min (b i) (v i)) = ⊤
    grind [max_def,min_def]
  have left : C L ≤ L ⊓ R := by
    apply le_inf (c.feasible L)
    apply le_inf
    · intro i
      have hh : min (C L i) (a i) ≤ C a i := c.pers (show a ≤ L from le_sup_left) i
      have hx : max (a i) (b i) = ⊤ := congrFun h.1 i
      have hx' : min (a i) (b i) = C a i := congrFun (h.2.1.trans h.2.2.1.symm) i
      rcases max_choice (a i) (b i) with ha | hb
      · simpa [ha.symm.trans hx, ← hx'] using hh
      · rw [hb.symm.trans hx]; exact le_top
    · intro i
      have hh : min (C L i) (u i) ≤ C u i := c.pers (show u ≤ L from le_sup_right) i
      have hy : max (u i) (v i) = ⊤ := congrFun g.1 i
      have hy' : min (u i) (v i) = C u i := congrFun (g.2.1.trans g.2.2.1.symm) i
      rcases max_choice (u i) (v i) with ha | hb
      · simpa [ha.symm.trans hy, ← hy'] using hh
      · rw [hb.symm.trans hy]; exact le_top
  have right : L ⊓ R ≤ D R := by
    intro i
    have hh : min (D b i) (R i) ≤ D R i := d.pers (show R ≤ b from inf_le_left) i
    have gg : min (D v i) (R i) ≤ D R i := d.pers (show R ≤ v from inf_le_right) i
    have hx' : min (a i) (b i) = D b i := congrFun (h.2.1.trans h.2.2.2.symm) i
    have hy' : min (u i) (v i) = D v i := congrFun (g.2.1.trans g.2.2.2.symm) i
    change min (max (a i) (u i)) (R i) ≤ D R i
    have rb : R i ≤ b i := inf_le_left
    have rv : R i ≤ v i := inf_le_right
    rw [← hx', min_assoc,min_eq_right rb] at hh
    rw [← hy', min_assoc,min_eq_right rv] at gg
    exact (inf_sup_right (a i) (u i) (R i)).le.trans (max_le hh gg)
  have le : m (D R) ≤ m (C L) := calc
    _ ≤ m (D b) := hf (show R ≤ b from inf_le_left)
    _ = m (C a) := congrArg m (h.2.2.2.trans h.2.2.1.symm)
    _ ≤ _ := hw (show a ≤ L from le_sup_left)
  have eq := (left.trans right).eq_of_not_lt (fun hl => le.not_gt (hm hl))
  have eq' : C L = C (x ⊔ y) := by rw [show L = a ⊔ u from rfl,c.union_eq,h.2.2.1,g.2.2.1]
  exact ⟨top,(le_antisymm (right.trans eq.ge) left).trans eq',eq',eq.symm.trans eq'⟩

private theorem quotient_lattice {P S : Type*} [DistribLattice P] (f : P → S)
    (onto : Function.Surjective f) (join meet : S → S → S)
    (hj : ∀ a b, join (f a) (f b) = f (a ⊔ b)) (hm : ∀ a b, meet (f a) (f b) = f (a ⊓ b)) :
    FormsDistribLattice S (fun a b => join a b = b) := by
  letI : Max S := ⟨join⟩
  letI : Min S := ⟨meet⟩
  change ∀ a b, f a ⊔ f b = f (a ⊔ b) at hj
  change ∀ a b, f a ⊓ f b = f (a ⊓ b) at hm
  letI : Lattice S := Lattice.mk'
    (fun a b => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; rw [hj,hj,sup_comm])
    (fun a b c => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; obtain ⟨c,rfl⟩ := onto c; simp only [hj,sup_assoc])
    (fun a b => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; rw [hm,hm,inf_comm])
    (fun a b c => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; obtain ⟨c,rfl⟩ := onto c; simp only [hm,inf_assoc])
    (fun a b => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; simp only [hj,hm,sup_inf_self])
    (fun a b => by obtain ⟨a,rfl⟩ := onto a; obtain ⟨b,rfl⟩ := onto b; simp only [hj,hm,inf_sup_self])
  letI : DistribLattice S := { (inferInstance : Lattice S) with
    le_sup_inf := fun a b c => by
      obtain ⟨a,rfl⟩ := onto a
      obtain ⟨b,rfl⟩ := onto b
      obtain ⟨c,rfl⟩ := onto c
      exact le_of_eq (by simp only [hj,hm,sup_inf_left]) }
  exact ⟨inferInstance,fun a b => sup_eq_right.symm⟩

private theorem stable_lattice [Fintype K] {C D : (K → A) → K → A} (c : Rule C) (d : Rule D)
    (m : (K → A) → ℝ) (hm : StrictMono m) (hw : Monotone (m ∘ C)) (hf : Monotone (m ∘ D)) :
    FormsDistribLattice {x // Stable C D x} (fun a b => C (a.1 ⊔ b.1) = b.1) := by
  classical
  let P : Sublattice ((K → A) × (K → A)ᵒᵈ) := {
    carrier := {ab | Offers C D (C ab.1) ab.1 ab.2}
    supClosed' := by
      intro x hx y hy
      have hh := joinOffers c d m hm hw hf hx hy
      change Offers C D (C (x.1 ⊔ y.1)) _ _
      rw [hh.2.2.1]
      exact hh
    infClosed' := by
      intro x hx y hy
      have hh := (joinOffers d c m hm hf hw hx.swap hy.swap).swap
      change Offers C D (C (x.1 ⊓ y.1)) _ _
      rw [hh.2.2.1]
      exact hh }
  let f (v : P) : {x // Stable C D x} := ⟨C v.1.1,v.2.stable c d⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨a,b,h⟩ := x.2.offers c d
    refine ⟨⟨(a,b),?_⟩,Subtype.ext h.2.2.1⟩
    change Offers C D (C a) a b
    rwa [h.2.2.1]
  have js (x y : {x // Stable C D x}) : Stable C D (C (x.1 ⊔ y.1)) := by
    obtain ⟨u,v,h⟩ := x.2.offers c d
    obtain ⟨a,b,g⟩ := y.2.offers c d
    exact (joinOffers c d m hm hw hf h g).stable c d
  have ms (x y : {x // Stable C D x}) : Stable C D (D (x.1 ⊔ y.1)) := by
    obtain ⟨u,v,h⟩ := x.2.offers c d
    obtain ⟨a,b,g⟩ := y.2.offers c d
    exact (joinOffers d c m hm hf hw h.swap g.swap).swap.stable c d
  obtain ⟨l,hl⟩ := quotient_lattice f onto (fun x y => ⟨_,js x y⟩) (fun x y => ⟨_,ms x y⟩)
    (fun x y => Subtype.ext ((joinOffers c d m hm hw hf x.2 y.2).2.2.1.symm))
    (fun x y => Subtype.ext ((joinOffers d c m hm hf hw x.2.swap y.2.swap).2.2.2.symm))
  exact ⟨l,fun a b => (hl a b).trans Subtype.ext_iff⟩

private abbrev UnitBox (q : ℕ) := Set.Icc (0 : ℝ) (q : ℝ)
variable {K I J : Type*} {q : ℕ}
local instance boxFact : Fact ((0 : ℝ) ≤ q) := ⟨Nat.cast_nonneg _⟩
private def row (e : K ≃ I × J) (x : K → UnitBox q) (i : I) : J → ℝ := fun j => x (e.symm (i,j))
private def Laws (q : ℕ) (f : I → (J → ℝ) → J → ℝ) :=
  ∀ i, IsChoiceFunction (f i) ∧ IsBoundedCF q (f i) ∧ IsContinuousCF (f i) ∧
    IsPersistentCF (f i) ∧ IsConsistentCF (f i)
private def family (e : K ≃ I × J) (f : I → (J → ℝ) → J → ℝ) (h : Laws q f)
    (x : K → UnitBox q) (k : K) : UnitBox q :=
  ⟨f (e k).1 (row e x (e k).1) (e k).2,
    (h _).1 _ (fun j => (x (e.symm (_,j))).2.1) |>.1 _,
    (h _).2.1 _ (fun j => (x (e.symm (_,j))).2.1) _⟩
private theorem family_rule (e : K ≃ I × J) (f : I → (J → ℝ) → J → ℝ) (h : Laws q f) :
    Rule (family e f h) := by
  have h0 (x : K → UnitBox q) i : 0 ≤ row e x i := fun j => (x (e.symm (i,j))).2.1
  constructor
  · intro x k
    have := ((h (e k).1).1 _ (h0 x (e k).1)).2 (e k).2
    change f (e k).1 _ _ ≤ (x k : ℝ)
    simpa [row] using this
  · intro x y hxy hyx
    funext k
    apply Subtype.ext
    apply congrFun ((h (e k).1).2.2.2.2 _ _ (h0 x _) (h0 y _) _ (fun j => hyx (e.symm (_,j)))) _
    intro j
    have H := hxy (e.symm ((e k).1,j))
    change f _ _ _ ≤ (y (e.symm ((e k).1,j)) : ℝ) at H
    simpa [row] using H
  · intro x y hyx k
    change min (f (e k).1 _ _) (y k : ℝ) ≤ f (e k).1 _ _
    simpa [row] using (h (e k).1).2.2.2.1 _ _ (h0 x (e k).1) (h0 y _) (fun j => hyx (e.symm (_,j))) (e k).2

private theorem family_sat (e : K ≃ I × J) (f : I → (J → ℝ) → J → ℝ) (h : Laws q f)
    (x : K → UnitBox q) (i : I) (j : J) :
    Sat (family e f h) x (e.symm (i,j)) ↔ IsSatiated (f i) (row e x i) j := by
  constructor
  · intro H y hy
    have hy0 : 0 ≤ y := (show 0 ≤ row e x i from fun t => (x (e.symm (i,t))).2.1).trans hy
    let b (t : J) := min (y t) (q : ℝ)
    have hb : f i b = f i y := (h i).2.2.2.2 y b hy0 (fun t => le_min (hy0 t) (Nat.cast_nonneg _))
      (fun t => le_min (((h i).1 y hy0).2 t) ((h i).2.1 y hy0 t)) (fun _ => min_le_left ..)
    let X (k : K) : UnitBox q := ⟨max (x k : ℝ) (b (e k).2), (x k).2.1.trans (le_max_left ..),
      max_le (x k).2.2 (min_le_right ..)⟩
    have hh := H X (fun k => le_max_left (x k : ℝ) _)
    have hr : row e X i = b := by
      ext t
      have hl := le_min (hy t) (x (e.symm (i,t))).2.2
      simpa [row,X,b] using max_eq_right hl
    change f _ _ _ ≤ (x (e.symm (i,j)) : ℝ) at hh
    simpa only [e.apply_symm_apply,hr,hb,row] using hh
  · intro H y hy
    have hh := H (row e y i) (fun t => hy (e.symm (i,t)))
    change f _ _ _ ≤ (x (e.symm (i,j)) : ℝ)
    simpa only [e.apply_symm_apply,row] using hh
private theorem family_size [Fintype K] [Fintype I] [Fintype J]
    (e : K ≃ I × J) (f : I → (J → ℝ) → J → ℝ) (h : Laws q f) (hs : ∀ i, IsSizeMonotoneCF (f i)) :
    Monotone ((fun x : K → UnitBox q => ∑ k, (x k : ℝ)) ∘ family e f h) := by
  intro x y hxy
  have hh (i) := hs i (row e y i) (row e x i) (fun t => (y (e.symm (i,t))).2.1)
    (fun t => (x (e.symm (i,t))).2.1) (fun t => hxy (e.symm (i,t)))
  have h0 (x : K → UnitBox q) i := ((h i).1 _ (fun t => (x (e.symm (i,t))).2.1) :
    0 ≤ f i (row e x i) ∧ f i (row e x i) ≤ row e x i)
  change ∑ k, ((family e f h x k : UnitBox q) : ℝ) ≤ ∑ k, ((family e f h y k : UnitBox q) : ℝ)
  simp only [family]
  rw [← e.symm.sum_comp,← e.symm.sum_comp (fun k => f (e k).1 (row e y (e k).1) (e k).2)]
  simp only [e.apply_symm_apply,Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => by simpa only [abs_of_nonneg ((h0 _ i).1 _)] using hh i

end StableScheduleProof
open StableScheduleProof StableFairRandom

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : AGMarket I J) (q : ℕ) (hq : 0 < q)
    (hW : ∀ i, IsChoiceFunction (N.CW i) ∧ IsBoundedCF q (N.CW i) ∧
      IsContinuousCF (N.CW i) ∧ IsPersistentCF (N.CW i) ∧ IsConsistentCF (N.CW i))
    (hF : ∀ j, IsChoiceFunction (N.CF j) ∧ IsBoundedCF q (N.CF j) ∧
      IsContinuousCF (N.CF j) ∧ IsPersistentCF (N.CF j) ∧ IsConsistentCF (N.CF j)) :
    (∃ πs, N.IsAGStable πs ∧ ∀ π, N.IsAGStable π → N.workerLE π πs) ∧
    ((∀ i, IsSizeMonotoneCF (N.CW i)) → (∀ j, IsSizeMonotoneCF (N.CF j)) →
      FormsDistribLattice {π // N.IsAGStable π} (fun a b => N.workerLE a.1 b.1) ∧
      FormsDistribLattice {π // N.IsAGStable π} (fun a b => N.firmLE a.1 b.1)) := by
  classical
  letI : Fact ((0 : ℝ) ≤ q) := ⟨Nat.cast_nonneg q⟩
  let ew : I × J ≃ I × J := Equiv.refl (I × J)
  let ef := Equiv.prodComm I J
  let C := family ew N.CW hW
  let D := family ef N.CF hF
  have c := family_rule ew N.CW hW
  have d := family_rule ef N.CF hF
  let mat (x : I × J → UnitBox q) := row ew x
  have hst (x : I × J → UnitBox q) : Stable C D x ↔ N.IsAGStable (mat x) := by
    constructor
    · rintro ⟨H,G,S⟩
      refine ⟨fun i j => (x (i,j)).2.1,fun i => funext fun j => ?_,
        fun j => funext fun i => ?_,fun i j => ?_⟩
      · exact congrArg Subtype.val (congrFun H (i,j)).symm
      · exact congrArg Subtype.val (congrFun G (i,j)).symm
      · exact (S (i,j)).imp (family_sat ew N.CW hW x i j).mp (family_sat ef N.CF hF x j i).mp
    · rintro ⟨_,H,G,S⟩
      refine ⟨funext fun ⟨i,j⟩ => Subtype.ext (congrFun (H i) j).symm,
        funext fun ⟨i,j⟩ => Subtype.ext (congrFun (G j) i).symm,fun ⟨i,j⟩ =>
        (S i j).imp (family_sat ew N.CW hW x i j).mpr (family_sat ef N.CF hF x j i).mpr⟩
  let pack (π : I → J → ℝ) (h : N.IsAGStable π) (k : I × J) : UnitBox q :=
    ⟨π k.1 k.2,h.1 k.1 k.2,(congrFun (h.2.1 k.1) k.2).le.trans ((hW k.1).2.1 _ (h.1 k.1) k.2)⟩
  let E : {π // N.IsAGStable π} ≃ {x // Stable C D x} := {
    toFun := fun π => ⟨pack π π.2,(hst _).2 π.2⟩
    invFun := fun x => ⟨mat x,(hst _).1 x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have wp (x y : I × J → UnitBox q) : C (x ⊔ y) = y ↔ N.workerLE (mat x) (mat y) := by
    constructor
    · intro H i
      funext j
      change N.CW i (mat y i ⊔ mat x i) j = _
      rw [sup_comm]
      exact congrArg Subtype.val (congrFun H (i,j))
    · intro H
      funext k
      apply Subtype.ext
      have hh := congrFun (H k.1) k.2
      change N.CW k.1 (mat y k.1 ⊔ mat x k.1) k.2 = _ at hh
      rwa [sup_comm] at hh
  have fp (x y : I × J → UnitBox q) : D (x ⊔ y) = y ↔ N.firmLE (mat x) (mat y) := by
    constructor
    · intro H j
      funext i
      change N.CF j (col (mat y) j ⊔ col (mat x) j) i = _
      rw [sup_comm]
      exact congrArg Subtype.val (congrFun H (i,j))
    · intro H
      funext k
      apply Subtype.ext
      have hh := congrFun (H k.2) k.1
      change N.CF k.2 (col (mat y) k.2 ⊔ col (mat x) k.2) k.1 = _ at hh
      rwa [sup_comm] at hh
  obtain ⟨x,hx,hbest⟩ := pref_exists c d
  refine ⟨⟨mat x,(hst _).1 hx,fun π hπ => (wp (pack π hπ) x).1
    (by rw [sup_comm]; exact hbest _ ((hst _).2 hπ))⟩,?_⟩
  intro hw hf
  let mass (x : I × J → UnitBox q) := ∑ k, (x k : ℝ)
  have hm : StrictMono mass := by
    intro x y h
    obtain ⟨k,hk⟩ := Pi.lt_def.mp h |>.2
    exact Finset.sum_lt_sum (fun k _ => h.le k) ⟨k,Finset.mem_univ k,hk⟩
  have H := stable_lattice c d mass hm (family_size ew _ hW hw) (family_size ef _ hF hf)
  have G := stable_lattice d c mass hm (family_size ef _ hF hf) (family_size ew _ hW hw)
  have eq : Stable D C = Stable C D := by
    funext t
    apply propext
    exact ⟨fun h => ⟨h.2.1,h.1,fun i => (h.2.2 i).symm⟩,fun h => ⟨h.2.1,h.1,fun i => (h.2.2 i).symm⟩⟩
  rw [eq] at G
  constructor
  · obtain ⟨L,hL⟩ := H
    letI := L
    exact ⟨E.distribLattice,fun a b => (hL (E a) (E b)).trans (wp _ _)⟩
  · obtain ⟨L,hL⟩ := G
    letI := L
    exact ⟨E.distribLattice,fun a b => (hL (E a) (E b)).trans (fp _ _)⟩
