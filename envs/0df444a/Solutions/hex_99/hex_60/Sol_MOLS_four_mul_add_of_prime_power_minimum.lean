-- Prove2me | solution 1 for MOLS.four_mul_add_of_prime_power_minimum
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T07:25:20.405882+00:00
-- url     : https://prove2.me/submissions/86435ff5-a341-4ccc-9a0e-5e124f2cad6e

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

section -- Construction source


namespace MOLS.Constructions

/-- Relabel rows, columns and both symbol sets along the same equivalence. -/
def ofEquiv {n : ℕ} {A : Type*} (e : Fin n ≃ A) (f : A × A → A × A)
    (hf : f.Injective)
    (hr₁ : ∀ r, (fun c => (f (r,c)).1).Injective)
    (hr₂ : ∀ r, (fun c => (f (r,c)).2).Injective)
    (hc₁ : ∀ c, (fun r => (f (r,c)).1).Injective)
    (hc₂ : ∀ c, (fun r => (f (r,c)).2).Injective) : MOLS n where
  f p := (e.symm (f (e p.1,e p.2)).1, e.symm (f (e p.1,e p.2)).2)
  f_inj := (e.symm.prodCongr e.symm).injective.comp (hf.comp (e.prodCongr e).injective)
  r₁_inj r := e.symm.injective.comp ((hr₁ (e r)).comp e.injective)
  r₂_inj r := e.symm.injective.comp ((hr₂ (e r)).comp e.injective)
  c₁_inj c := e.symm.injective.comp ((hc₁ (e c)).comp e.injective)
  c₂_inj c := e.symm.injective.comp ((hc₂ (e c)).comp e.injective)

def empty : MOLS 0 where
  f := id
  f_inj := fun _ _ h => h
  r₁_inj r := r.elim0
  r₂_inj r := r.elim0
  c₁_inj c := c.elim0
  c₂_inj c := c.elim0

/-- The squares `r+c` and `r+a*c` are orthogonal when both slopes and their
difference are invertible. The other slope is one. -/
def linear {n : ℕ} {R : Type*} [CommRing R] (e : Fin n ≃ R) (a : R)
    (ha : IsUnit a) (hd : IsUnit (a - 1)) : MOLS n :=
  ofEquiv e (fun p => (p.1 + p.2,p.1 + a*p.2))
    (by
      intro p q h
      have h₁ : p.1+p.2 = q.1+q.2 := congrArg Prod.fst h
      have h₂ : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd h
      have hc : (a-1)*p.2 = (a-1)*q.2 := by linear_combination h₂ - h₁
      have hc' := hd.mul_right_inj.mp hc
      exact Prod.ext (by rw [hc'] at h₁; exact add_right_cancel h₁) hc')
    (fun _ _ _ h => add_left_cancel h)
    (fun _ _ _ h => ha.mul_right_inj.mp (add_left_cancel h))
    (fun _ _ _ h => add_right_cancel h)
    (fun _ _ _ h => add_right_cancel h)

noncomputable def oddOrder (n : ℕ) (hn : ¬ 2 ∣ n) : MOLS n := by
  letI : NeZero n := ⟨fun h => hn (h ▸ dvd_zero 2)⟩
  let e : Fin n ≃ ZMod n := Fintype.equivOfCardEq (by rw [Fintype.card_fin,ZMod.card])
  have hu : IsUnit (2 : ZMod n) := by
    exact (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hn)
  have hd : IsUnit ((2 : ZMod n)-1) := by
    rw [show (2 : ZMod n)-1 = 1 by ring]
    exact isUnit_one
  exact linear e 2 hu hd

/-- A finite field of order greater than two supplies the two distinct
nonzero slopes required by the linear construction. -/
noncomputable def primePower (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) (h : 2 < p^r) :
    MOLS (p^r) := by
  classical
  let F := GaloisField p r
  letI : Fintype F := Fintype.ofFinite F
  have hs : Fintype.card F = p^r := (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p r hr)
  let e : Fin (p^r) ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hs])
  have he : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
    by_contra! hn
    have ht : (Finset.univ : Finset F) ⊆ {0,1} := by
      intro a _
      by_cases ha : a = 0
      · simp [ha]
      · simp [hn a ha]
    have hl := Finset.card_le_card ht
    rw [Finset.card_univ,hs,Finset.card_pair (zero_ne_one : (0 : F) ≠ 1)] at hl
    omega
  let a := Classical.choose he
  obtain ⟨ha, hd⟩ := Classical.choose_spec he
  exact linear e a (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hd))

/-- The direct product of two pairs of orthogonal squares, using a
coordinatewise product alphabet. -/
def product {m n : ℕ} (A : MOLS m) (B : MOLS n) : MOLS (m*n) :=
  ofEquiv (finProdFinEquiv (m := m) (n := n)).symm
    (fun p =>
      let a := A.f (p.1.1,p.2.1)
      let b := B.f (p.1.2,p.2.2)
      ((a.1,b.1),(a.2,b.2)))
    (by
      intro p q h
      have hA : (p.1.1,p.2.1) = (q.1.1,q.2.1) := by
        apply A.f_inj
        exact Prod.ext (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.1.1) h)
          (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.2.1) h)
      have hB : (p.1.2,p.2.2) = (q.1.2,q.2.2) := by
        apply B.f_inj
        exact Prod.ext (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.1.2) h)
          (congrArg (fun z : ((Fin m × Fin n) × (Fin m × Fin n)) => z.2.2) h)
      apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Fin m × Fin m => z.1) hA)
          (congrArg (fun z : Fin n × Fin n => z.1) hB)
      · exact Prod.ext (congrArg (fun z : Fin m × Fin m => z.2) hA)
          (congrArg (fun z : Fin n × Fin n => z.2) hB))
    (by
      intro r p q h
      apply Prod.ext
      · apply A.r₁_inj r.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.r₁_inj r.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro r p q h
      apply Prod.ext
      · apply A.r₂_inj r.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.r₂_inj r.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro c p q h
      apply Prod.ext
      · apply A.c₁_inj c.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.c₁_inj c.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)
    (by
      intro c p q h
      apply Prod.ext
      · apply A.c₂_inj c.1
        exact congrArg (fun z : Fin m × Fin n => z.1) h
      · apply B.c₂_inj c.2
        exact congrArg (fun z : Fin m × Fin n => z.2) h)

theorem order_of_four_dvd (n : ℕ) (h : 4 ∣ n) : Nonempty (MOLS n) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨empty⟩
  let r := n.factorization 2
  let q := ordCompl[2] n
  have hr : 2 ≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (by simpa using h)
  have hh : 2 < (2 : ℕ)^r :=
    (show 2 < (2 : ℕ)^2 from by decide).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hq : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp := product (primePower 2 r (by omega) hh) (oddOrder q hq)
  have he : 2 ^ r * q = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  exact ⟨he ▸ hp⟩

/-- The uniform positive range from the classical direct product construction. -/
theorem exists_of_not_two_mod_four {n : ℕ} (h : n % 4 ≠ 2) : Nonempty (MOLS n) := by
  by_cases he : 2 ∣ n
  · apply order_of_four_dvd
    omega
  · exact ⟨oddOrder n he⟩

/-- In each of the two output alphabets, moving away from (0,0) along either
axis must give the unique other symbol. The resulting equal output pairs
contradict orthogonality. -/
theorem not_order_two : ¬ Nonempty (MOLS 2) := by
  rintro ⟨A⟩
  have uniqueOther (a b t : Fin 2) (ha : a ≠ t) (hb : b ≠ t) : a = b := by
    fin_cases a <;> fin_cases b <;> fin_cases t <;> simp_all
  have hrow₁ : (A.f (0, 1)).1 ≠ (A.f (0, 0)).1 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.r₁_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hcol₁ : (A.f (1, 0)).1 ≠ (A.f (0, 0)).1 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.c₁_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hrow₂ : (A.f (0, 1)).2 ≠ (A.f (0, 0)).2 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.r₂_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have hcol₂ : (A.f (1, 0)).2 ≠ (A.f (0, 0)).2 := by
    intro h
    have e : (1 : Fin 2) = 0 := A.c₂_inj 0 h
    exact (by decide : (1 : Fin 2) ≠ 0) e
  have e₁ := uniqueOther _ _ _ hrow₁ hcol₁
  have e₂ := uniqueOther _ _ _ hrow₂ hcol₂
  have e : ((0, 1) : Fin 2 × Fin 2) = (1, 0) := A.f_inj (Prod.ext e₁ e₂)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst e)

end MOLS.Constructions

end

section -- OrderTen source


namespace MOLS.Constructions

/-- Parker (1959), §2, specialized to q=7 and primitive element 3.
Generated from the cyclic quadruples. The extra-symbol block selects
the linear pair at order 3. -/
def tenTable : Fin 10 → Fin 10 → Fin 10 × Fin 10 :=
  ![
    ![(0, 0), (4, 9), (1, 7), (9, 6), (2, 8), (8, 3), (7, 5), (6, 1), (5, 2), (3, 4)],
    ![(7, 6), (1, 1), (5, 9), (2, 7), (9, 0), (3, 8), (8, 4), (0, 2), (6, 3), (4, 5)],
    ![(8, 5), (7, 0), (2, 2), (6, 9), (3, 7), (9, 1), (4, 8), (1, 3), (0, 4), (5, 6)],
    ![(5, 8), (8, 6), (7, 1), (3, 3), (0, 9), (4, 7), (9, 2), (2, 4), (1, 5), (6, 0)],
    ![(9, 3), (6, 8), (8, 0), (7, 2), (4, 4), (1, 9), (5, 7), (3, 5), (2, 6), (0, 1)],
    ![(6, 7), (9, 4), (0, 8), (8, 1), (7, 3), (5, 5), (2, 9), (4, 6), (3, 0), (1, 2)],
    ![(3, 9), (0, 7), (9, 5), (1, 8), (8, 2), (7, 4), (6, 6), (5, 0), (4, 1), (2, 3)],
    ![(2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (0, 6), (1, 0), (7, 7), (8, 9), (9, 8)],
    ![(4, 2), (5, 3), (6, 4), (0, 5), (1, 6), (2, 0), (3, 1), (8, 8), (9, 7), (7, 9)],
    ![(1, 4), (2, 5), (3, 6), (4, 0), (5, 1), (6, 2), (0, 3), (9, 9), (7, 8), (8, 7)]
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def orderTen : MOLS 10 where
  f p := tenTable p.1 p.2
  f_inj := by
    change ∀ p q : Fin 10 × Fin 10, tenTable p.1 p.2 = tenTable q.1 q.2 → p = q
    decide
  r₁_inj := by
    change ∀ r c d : Fin 10, (tenTable r c).1 = (tenTable r d).1 → c = d
    decide
  r₂_inj := by
    change ∀ r c d : Fin 10, (tenTable r c).2 = (tenTable r d).2 → c = d
    decide
  c₁_inj := by
    change ∀ r c d : Fin 10, (tenTable c r).1 = (tenTable d r).1 → c = d
    decide
  c₂_inj := by
    change ∀ r c d : Fin 10, (tenTable c r).2 = (tenTable d r).2 → c = d
    decide

theorem exists_order_ten : Nonempty (MOLS 10) := ⟨orderTen⟩

end MOLS.Constructions

end

section -- PairArray source


namespace MOLS.PairArrays

def columns {I A K : Type*} (row : I → K → A) (i j : K) (r : I) : A × A :=
  (row r i, row r j)

/-- Every ordered pair of entries occurs once in every pair of distinct columns. -/
def CoversPairs {I A K : Type*} (row : I → K → A) : Prop :=
  ∀ i j, i ≠ j → (columns row i j).Bijective

noncomputable def toMOLS {n : ℕ} {I A : Type*} (e : Fin n ≃ A)
    {row : I → Fin 4 → A} (h : CoversPairs row) : MOLS n := by
  let coordinate : I ≃ A × A := Equiv.ofBijective (columns row 0 1) (h 0 1 (by decide))
  let locate := coordinate.symm
  have input (p : A × A) : columns row 0 1 (locate p) = p := by
    change coordinate (coordinate.symm p) = p
    exact Equiv.apply_symm_apply coordinate p
  have input0 (p : A × A) : row (locate p) 0 = p.1 := congrArg Prod.fst (input p)
  have input1 (p : A × A) : row (locate p) 1 = p.2 := congrArg Prod.snd (input p)
  refine Constructions.ofEquiv e (fun p => columns row 2 3 (locate p)) ?_ ?_ ?_ ?_ ?_
  · exact (h 2 3 (by decide)).1.comp locate.injective
  · intro r a b hEq
    have hr : locate (r,a) = locate (r,b) :=
      (h 0 2 (by decide)).1 (Prod.ext ((input0 (r,a)).trans (input0 (r,b)).symm) hEq)
    exact congrArg Prod.snd (locate.injective hr)
  · intro r a b hEq
    have hr : locate (r,a) = locate (r,b) :=
      (h 0 3 (by decide)).1 (Prod.ext ((input0 (r,a)).trans (input0 (r,b)).symm) hEq)
    exact congrArg Prod.snd (locate.injective hr)
  · intro c a b hEq
    have hr : locate (a,c) = locate (b,c) :=
      (h 1 2 (by decide)).1 (Prod.ext ((input1 (a,c)).trans (input1 (b,c)).symm) hEq)
    exact congrArg Prod.fst (locate.injective hr)
  · intro c a b hEq
    have hr : locate (a,c) = locate (b,c) :=
      (h 1 3 (by decide)).1 (Prod.ext ((input1 (a,c)).trans (input1 (b,c)).symm) hEq)
    exact congrArg Prod.fst (locate.injective hr)

end MOLS.PairArrays

end

section -- GroupPatch source


namespace MOLS.PairArrays

abbrev GroupPoint {A G : Type*} (group : A → G) (g : G) := {x : A // group x = g}
abbrev OffDiagonal (A : Type*) := {p : A × A // p.1 ≠ p.2}

abbrev PatchIndex {A G B : Type*} (group : A → G) (block : B → Set A) :=
  (Σ g : G, GroupPoint group g × GroupPoint group g) ⊕
    (Σ b : B, OffDiagonal (block b))

def patchedRows {A G B : Type*} (group : A → G) (block : B → Set A)
    (groupRows : ∀ g, GroupPoint group g × GroupPoint group g → Fin 4 → GroupPoint group g)
    (blockRows : ∀ b, block b × block b → Fin 4 → block b) :
    PatchIndex group block → Fin 4 → A
  | .inl ⟨g,r⟩, c => (groupRows g r c).val
  | .inr ⟨b,r⟩, c => (blockRows b r.val c).val

theorem block_pair_separated {A G : Type*} {group : A → G} {block : Set A}
    {row : block × block → Fin 4 → block} (pairs : CoversPairs row)
    (diagonal : ∀ x i, row (x,x) i = x)
    (transversal : ∀ x y : block, group x.val = group y.val → x = y)
    (r : OffDiagonal block) {i j : Fin 4} (hij : i ≠ j) :
    group (row r.val i).val ≠ group (row r.val j).val := by
  intro eq
  have h := transversal _ _ eq
  have eq' : columns row i j r.val = columns row i j (row r.val i,row r.val i) := by
    apply Prod.ext
    · exact (diagonal _ _).symm
    · exact h.symm.trans (diagonal _ _).symm
  have rfl' := (pairs i j hij).1 eq'
  exact r.property ((congrArg Prod.fst rfl').trans (congrArg Prod.snd rfl').symm)

/-- Fill groups with arrays and cross-group pairs with idempotent block arrays.
Each block contains at most one point from a group. Each pair from two different
groups lies in a unique block. -/
theorem patchedRows_covers {A G B : Type*} (group : A → G) (block : B → Set A)
    (groupRows : ∀ g, GroupPoint group g × GroupPoint group g → Fin 4 → GroupPoint group g)
    (blockRows : ∀ b, block b × block b → Fin 4 → block b)
    (groupsCover : ∀ g, CoversPairs (groupRows g))
    (blocksCover : ∀ b, CoversPairs (blockRows b))
    (diagonal : ∀ b x i, blockRows b (x,x) i = x)
    (transversal : ∀ b (x y : block b), group x.val = group y.val → x = y)
    (uniqueBlock : ∀ x y, group x ≠ group y → ∃! b, x ∈ block b ∧ y ∈ block b) :
    CoversPairs (patchedRows group block groupRows blockRows) := by
  intro i j hij
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨a,b⟩
  by_cases same : group a = group b
  · let g := group a
    let target : GroupPoint group g × GroupPoint group g := ⟨⟨a,rfl⟩,⟨b,same.symm⟩⟩
    obtain ⟨r,hr⟩ := (groupsCover g i j hij).2 target
    refine ⟨Sum.inl ⟨g,r⟩,?_,?_⟩
    · exact congrArg (fun p : GroupPoint group g × GroupPoint group g => (p.1.val,p.2.val)) hr
    · rintro (⟨g',r'⟩|⟨b',r'⟩) he
      · have e0 : (groupRows g' r' i).val = a := congrArg Prod.fst he
        have eg : g' = g := (groupRows g' r' i).property.symm.trans (congrArg group e0)
        subst g'
        have hr' : columns (groupRows g) i j r' = target :=
          Prod.ext (Subtype.ext e0) (Subtype.ext (congrArg Prod.snd he))
        have sameRow : r' = r := (groupsCover g i j hij).1 (hr'.trans hr.symm)
        rw [sameRow]
      · have e0 : (blockRows b' r'.val i).val = a := congrArg Prod.fst he
        have e1 : (blockRows b' r'.val j).val = b := congrArg Prod.snd he
        exact (block_pair_separated (blocksCover b') (diagonal b') (transversal b') r' hij
          ((congrArg group e0).trans (same.trans (congrArg group e1).symm))).elim
  · obtain ⟨k,⟨ha,hb⟩,unique⟩ := uniqueBlock a b same
    let target : block k × block k := ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨r,hr⟩ := (blocksCover k i j hij).2 target
    have od : r.1 ≠ r.2 := by
      intro eq
      have eq' : a = b :=
        (congrArg (fun p => p.1.val) hr).symm.trans (by
          calc
            (blockRows k r i).val = (blockRows k r j).val := by
              cases r with
              | mk x y =>
                change x = y at eq
                subst y
                rw [diagonal k x i, diagonal k x j]
            _ = b := congrArg (fun p => p.2.val) hr)
      exact same (congrArg group eq')
    refine ⟨Sum.inr ⟨k,⟨r,od⟩⟩,?_,?_⟩
    · exact congrArg (fun p : block k × block k => (p.1.val,p.2.val)) hr
    · rintro (⟨g',r'⟩|⟨k',r'⟩) he
      · have e0 : (groupRows g' r' i).val = a := congrArg Prod.fst he
        have e1 : (groupRows g' r' j).val = b := congrArg Prod.snd he
        exact (same ((congrArg group e0).symm.trans ((groupRows g' r' i).property.trans
          ((groupRows g' r' j).property.symm.trans (congrArg group e1))))).elim
      · have e0 : (blockRows k' r'.val i).val = a := congrArg Prod.fst he
        have e1 : (blockRows k' r'.val j).val = b := congrArg Prod.snd he
        have ek : k' = k := unique k' ⟨e0 ▸ (blockRows k' r'.val i).property,
                                      e1 ▸ (blockRows k' r'.val j).property⟩
        subst k'
        have hr' : columns (blockRows k) i j r'.val = target :=
          Prod.ext (Subtype.ext e0) (Subtype.ext e1)
        have eq := (blocksCover k i j hij).1 (hr'.trans hr.symm)
        have sameRow : r' = (⟨r,od⟩ : OffDiagonal (block k)) := Subtype.ext eq
        rw [sameRow]

end MOLS.PairArrays

end

section -- TruncatedTD source


namespace MOLS.PairArrays.Truncated

abbrev Point {A : Type*} (kept : Set A) := (Fin 4 × A) ⊕ kept

def group {A : Type*} {kept : Set A} : Point kept → Fin 5
  | .inl p => p.1.castSucc
  | .inr _ => Fin.last 4

def symbol {A : Type*} {kept : Set A} : Point kept → A
  | .inl p => p.2
  | .inr p => p.val

theorem points_eq {A : Type*} {kept : Set A} {p q : Point kept}
    (hg : group p = group q) (ha : symbol p = symbol q) : p = q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have he : p.1 = q.1 := Fin.ext (congrArg (fun i : Fin 5 => i.val) hg)
      exact congrArg Sum.inl (Prod.ext he ha)
    | inr q =>
      have he : p.1.val = 4 := congrArg Fin.val hg
      omega
  | inr p =>
    cases q with
    | inl q =>
      have he : 4 = q.1.val := congrArg Fin.val hg
      omega
    | inr q =>
      exact congrArg Sum.inr (Subtype.ext ha)

def block {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I) :
    Set (Point kept) :=
  {p | symbol p = row r (group p)}

theorem block_group_injective {I A : Type*} (row : I → Fin 5 → A) (kept : Set A)
    (r : I) (p q : block row kept r) (h : group p.val = group q.val) : p = q := by
  apply Subtype.ext
  exact points_eq h (p.property.trans ((congrArg (row r) h).trans q.property.symm))

theorem pair_has_unique_block {I A : Type*} {row : I → Fin 5 → A} (h : CoversPairs row)
    (kept : Set A) (p q : Point kept) (separate : group p ≠ group q) :
    ∃! r, p ∈ block row kept r ∧ q ∈ block row kept r := by
  obtain ⟨r,hr,unique⟩ := (h (group p) (group q) separate).existsUnique (symbol p,symbol q)
  refine ⟨r,⟨(congrArg Prod.fst hr).symm,(congrArg Prod.snd hr).symm⟩,?_⟩
  intro s hs
  exact unique s (Prod.ext hs.1.symm hs.2.symm)

/-- A five-column transversal array, truncated in its fifth group.
Four full groups and the surviving part of the fifth group are filled independently. -/
noncomputable def construct {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (h : CoversPairs row)
    (groups : ∀ g, GroupPoint (@group A kept) g × GroupPoint (@group A kept) g →
      Fin 4 → GroupPoint (@group A kept) g)
    (blocks : ∀ b, block row kept b × block row kept b → Fin 4 → block row kept b)
    (groupPairs : ∀ g, CoversPairs (groups g))
    (blockPairs : ∀ b, CoversPairs (blocks b))
    (diagonal : ∀ b y j, blocks b (y,y) j = y) :
    MOLS (4*m+x) := by
  let equivalence : Fin (4*m+x) ≃ Point kept :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr
      (finProdFinEquiv.symm.trans ((Equiv.refl (Fin 4)).prodCongr e)) ex)
  apply toMOLS equivalence
  exact patchedRows_covers group (block row kept) groups blocks groupPairs blockPairs diagonal
    (block_group_injective row kept) (pair_has_unique_block h kept)

end MOLS.PairArrays.Truncated

end

section -- PatchFill source


namespace MOLS.PairArrays

def relabel {A B K : Type*} (e : A ≃ B) (rows : A × A → K → A) (p : B × B) (j : K) : B :=
  e (rows (e.symm p.1,e.symm p.2) j)

theorem relabel_covers {A B K : Type*} (e : A ≃ B) {rows : A × A → K → A}
    (h : CoversPairs rows) : CoversPairs (relabel e rows) := by
  intro i j hij
  exact (e.prodCongr e).bijective.comp ((h i j hij).comp (e.symm.prodCongr e.symm).bijective)

theorem relabel_diag {A B K : Type*} (e : A ≃ B) {rows : A × A → K → A}
    (d : ∀ x j, rows (x,x) j = x) (x : B) (j : K) :
    relabel e rows (x,x) j = x := by
  simp [relabel,d]

def molsRows {n : ℕ} (s : MOLS n) (p : Fin n × Fin n) : Fin 4 → Fin n :=
  ![p.1,p.2,(s.f p).1,(s.f p).2]

theorem swap_injective {I A K : Type*} {rows : I → K → A} {i j : K}
    (h : (columns rows i j).Injective) : (columns rows j i).Injective := by
  intro p q eq
  exact h (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))

theorem molsRows_covers {n : ℕ} (s : MOLS n) : CoversPairs (molsRows s) := by
  have h01 : (columns (molsRows s) 0 1).Injective := fun _ _ he => he
  have h02 : (columns (molsRows s) 0 2).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    exact Prod.ext rfl (s.r₁_inj r (congrArg Prod.snd h))
  have h03 : (columns (molsRows s) 0 3).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hr : r = r' := congrArg Prod.fst h
    subst r'
    have eq := congrArg (fun p : Fin n × Fin n => p.2) h
    exact Prod.ext rfl (s.r₂_inj r eq)
  have h12 : (columns (molsRows s) 1 2).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hc : c = c' := congrArg Prod.fst h
    subst c'
    exact Prod.ext (s.c₁_inj c (congrArg Prod.snd h)) rfl
  have h13 : (columns (molsRows s) 1 3).Injective := by
    rintro ⟨r,c⟩ ⟨r',c'⟩ h
    have hc : c = c' := congrArg Prod.fst h
    subst c'
    have eq := congrArg (fun p : Fin n × Fin n => p.2) h
    exact Prod.ext (s.c₂_inj c eq) rfl
  have h23 : (columns (molsRows s) 2 3).Injective := s.f_inj
  intro i j hne
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h03 | exact h12 |
      exact h13 | exact h23 | exact swap_injective h01 | exact swap_injective h02 |
      exact swap_injective h03 | exact swap_injective h12 | exact swap_injective h13 |
      exact swap_injective h23

def xor4 (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def alpha4 : Fin 4 → Fin 4 := ![0,2,3,1]
def beta4 : Fin 4 → Fin 4 := ![0,3,1,2]

def idempotentFour (p : Fin 4 × Fin 4) : Fin 4 → Fin 4 :=
  ![p.1,p.2, xor4 (alpha4 p.1) (beta4 p.2), xor4 (beta4 p.1) (alpha4 p.2)]

def idempotentFive (p : Fin 5 × Fin 5) : Fin 4 → Fin 5 :=
  ![p.1,p.2, 2*p.1+4*p.2, 3*p.1+3*p.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem idempotentFour_covers : CoversPairs idempotentFour := by
  have check : ∀ (i j : Fin 4), i ≠ j → ∀ p q : Fin 4 × Fin 4,
      columns idempotentFour i j p = columns idempotentFour i j q → p=q := by decide +kernel
  intro i j h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨check i j h,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem idempotentFive_covers : CoversPairs idempotentFive := by
  have check : ∀ (i j : Fin 4), i ≠ j → ∀ p q : Fin 5 × Fin 5,
      columns idempotentFive i j p = columns idempotentFive i j q → p=q := by decide +kernel
  intro i j h
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨check i j h,rfl⟩

theorem idempotentFour_diag : ∀ x j, idempotentFour (x,x) j = x := by decide +kernel
theorem idempotentFive_diag : ∀ x j, idempotentFive (x,x) j = x := by decide +kernel

end MOLS.PairArrays

end

section -- TruncatedFill source


namespace MOLS.PairArrays.Truncated

def firstGroup {A : Type*} (kept : Set A) (i : Fin 4) :
    A ≃ GroupPoint (@group A kept) i.castSucc where
  toFun a := ⟨Sum.inl (i,a),rfl⟩
  invFun p := symbol p.val
  left_inv _ := rfl
  right_inv p := Subtype.ext (points_eq p.property.symm rfl)

noncomputable def lastGroup {A : Type*} (kept : Set A) :
    kept ≃ GroupPoint (@group A kept) (Fin.last 4) := by
  let f (a : kept) : GroupPoint (@group A kept) (Fin.last 4) := ⟨Sum.inr a,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    exact Sum.inr.inj (congrArg (fun a : GroupPoint (@group A kept) (Fin.last 4) => a.val) h)
  · rintro ⟨p,hp⟩
    cases p with
    | inl p =>
      have bad : p.1.val = 4 := congrArg (fun k : Fin 5 => k.val) hp
      exact (Nat.ne_of_lt p.1.isLt bad).elim
    | inr p => exact ⟨p,rfl⟩

def prefixBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I) (j : Fin 4) :
    block row kept r := ⟨Sum.inl (j,row r j.castSucc),rfl⟩

noncomputable def shortBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I)
    (missing : row r (Fin.last 4) ∉ kept) : Fin 4 ≃ block row kept r := by
  apply Equiv.ofBijective (prefixBlock row kept r)
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun z : block row kept r => (group z.val).val) h)
  · rintro ⟨p,hp⟩
    cases p with
    | inl p =>
      have e : p.2 = row r p.1.castSucc := hp
      exact ⟨p.1,Subtype.ext (congrArg Sum.inl (Prod.ext rfl e.symm))⟩
    | inr p =>
      have hval : p.val = row r (Fin.last 4) := hp
      exact (missing (hval ▸ p.property)).elim

noncomputable def longBlock {I A : Type*} (row : I → Fin 5 → A) (kept : Set A) (r : I)
    (present : row r (Fin.last 4) ∈ kept) : Fin 5 ≃ block row kept r := by
  let f (j : Fin 5) : block row kept r :=
    if h : j.val < 4 then prefixBlock row kept r ⟨j.val,h⟩
    else ⟨Sum.inr ⟨row r (Fin.last 4),present⟩,rfl⟩
  have project (j : Fin 5) : group (f j).val = j := by
    dsimp [f]
    split
    · exact Fin.ext rfl
    · exact Fin.ext (by change 4 = j.val; have := j.isLt; omega)
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact (project a).symm.trans ((congrArg (fun p : block row kept r => group p.val) h).trans (project b))
  · intro p
    exact ⟨group p.val,block_group_injective row kept r _ p (project (group p.val))⟩

/-- The source's four full groups and one truncated group construction. -/
noncomputable def complete {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (cover : CoversPairs row)
    (full : MOLS m) (part : MOLS x) : MOLS (4*m+x) := by
  classical
  let groups (g : Fin 5) :
      {f : GroupPoint (@group A kept) g × GroupPoint (@group A kept) g → Fin 4 →
        GroupPoint (@group A kept) g // CoversPairs f} := by
    by_cases h : g.val < 4
    · let i : Fin 4 := ⟨g.val,h⟩
      have e' : i.castSucc = g := Fin.ext rfl
      rw [← e']
      let eqv := e.trans (firstGroup kept i)
      exact ⟨relabel eqv (molsRows full), relabel_covers eqv (molsRows_covers full)⟩
    · have e' : g = Fin.last 4 := Fin.ext (by change g.val = 4; have := g.isLt; omega)
      rw [e']
      let eqv := ex.trans (lastGroup kept)
      exact ⟨relabel eqv (molsRows part),relabel_covers eqv (molsRows_covers part)⟩
  let blocks (r : I) : {f : block row kept r × block row kept r → Fin 4 → block row kept r //
      CoversPairs f ∧ ∀ p j, f (p,p) j = p} := by
    by_cases present : row r (Fin.last 4) ∈ kept
    · let eqv := longBlock row kept r present
      exact ⟨relabel eqv idempotentFive,relabel_covers eqv idempotentFive_covers,
        relabel_diag eqv idempotentFive_diag⟩
    · let eqv := shortBlock row kept r present
      exact ⟨relabel eqv idempotentFour,relabel_covers eqv idempotentFour_covers,
        relabel_diag eqv idempotentFour_diag⟩
  exact construct e kept ex row cover (fun g => (groups g).val) (fun r => (blocks r).val)
    (fun g => (groups g).property) (fun r => (blocks r).property.1) (fun r => (blocks r).property.2)

theorem existence_four_mul_add {I A : Type*} {m x : ℕ}
    (e : Fin m ≃ A) (kept : Set A) (ex : Fin x ≃ kept)
    (row : I → Fin 5 → A) (cover : CoversPairs row)
    (full : Nonempty (MOLS m)) (part : Nonempty (MOLS x)) :
    Nonempty (MOLS (4*m+x)) := by
  obtain ⟨fm⟩ := full
  obtain ⟨fx⟩ := part
  exact ⟨complete e kept ex row cover fm fx⟩

end MOLS.PairArrays.Truncated

end

section -- LinearTD source


namespace MOLS.PairArrays

def linearRows {R : Type*} [CommRing R] (a b : R) (p : R × R) : Fin 5 → R :=
  ![p.1,p.2,p.1+p.2,p.1+a*p.2,p.1+b*p.2]

theorem slopePairInj {R : Type*} [CommRing R] {a b : R} (h : IsUnit (b-a)) :
    (fun p : R × R => (p.1+a*p.2,p.1+b*p.2)).Injective := by
  intro p q he
  have e1 : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.fst he
  have e2 : p.1+b*p.2 = q.1+b*q.2 := congrArg Prod.snd he
  have eq : (b-a)*p.2 = (b-a)*q.2 := by linear_combination e2 - e1
  have es := h.mul_right_inj.mp eq
  rw [es] at e1
  exact Prod.ext (add_right_cancel e1) es

theorem leftSlopeInj {R : Type*} [CommRing R] {a : R} (h : IsUnit a) :
    (fun p : R × R => (p.1,p.1+a*p.2)).Injective := by
  intro p q e
  have el := congrArg Prod.fst e
  have es : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd e
  rw [el] at es
  exact Prod.ext el (h.mul_right_inj.mp (add_left_cancel es))

theorem rightSlopeInj {R : Type*} [CommRing R] (a : R) :
    (fun p : R × R => (p.2,p.1+a*p.2)).Injective := by
  intro p q e
  have es := congrArg Prod.fst e
  change p.2 = q.2 at es
  have el : p.1+a*p.2 = q.1+a*q.2 := congrArg Prod.snd e
  rw [es] at el
  exact Prod.ext (add_right_cancel el) es

theorem linearRows_covers {R : Type*} [CommRing R] [Fintype R] {a b : R}
    (au : IsUnit a) (bu : IsUnit b) (asu : IsUnit (a-1)) (bsu : IsUnit (b-1))
    (du : IsUnit (b-a)) : CoversPairs (linearRows a b) := by
  have h01 : (columns (linearRows a b) 0 1).Injective := fun _ _ h => h
  have h02 : (columns (linearRows a b) 0 2).Injective := by
    change (fun p : R × R => (p.1,p.1+p.2)).Injective
    simpa only [one_mul] using (leftSlopeInj (a := (1 : R)) isUnit_one)
  have h03 : (columns (linearRows a b) 0 3).Injective := leftSlopeInj au
  have h04 : (columns (linearRows a b) 0 4).Injective := leftSlopeInj bu
  have h12 : (columns (linearRows a b) 1 2).Injective := by
    change (fun p : R × R => (p.2,p.1+p.2)).Injective
    simpa only [one_mul] using (rightSlopeInj (1 : R))
  have h13 : (columns (linearRows a b) 1 3).Injective := rightSlopeInj a
  have h14 : (columns (linearRows a b) 1 4).Injective := rightSlopeInj b
  have h23 : (columns (linearRows a b) 2 3).Injective := by
    change (fun p : R × R => (p.1+p.2,p.1+a*p.2)).Injective
    simpa only [one_mul] using (slopePairInj asu)
  have h24 : (columns (linearRows a b) 2 4).Injective := by
    change (fun p : R × R => (p.1+p.2,p.1+b*p.2)).Injective
    simpa only [one_mul] using (slopePairInj bsu)
  have h34 : (columns (linearRows a b) 3 4).Injective := slopePairInj du
  intro i j hne
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h03 | exact h04 |
      exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 |
      exact swap_injective h01 | exact swap_injective h02 | exact swap_injective h03 |
      exact swap_injective h04 | exact swap_injective h12 | exact swap_injective h13 |
      exact swap_injective h14 | exact swap_injective h23 | exact swap_injective h24 |
      exact swap_injective h34

def residuePrefix {m x : ℕ} [NeZero m] (bound : x ≤ m) : Fin x ≃ {r : ZMod m // r.val < x} where
  toFun i := ⟨(i.val : ZMod m), (ZMod.val_natCast_of_lt (i.isLt.trans_le bound)).symm ▸ i.isLt⟩
  invFun z := ⟨z.val.val,z.property⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt (i.isLt.trans_le bound))
  right_inv z := Subtype.ext (ZMod.natCast_zmod_val z.val)

/-- Four full groups and a ten-point fifth group give a pair at order 4m+10
for every m at least ten coprime to six. -/
theorem exists_four_mul_add_ten {m : ℕ} (bm : 10 ≤ m) (coprime : Nat.Coprime 6 m) :
    Nonempty (MOLS (4*m+10)) := by
  let _ : NeZero m := ⟨by omega⟩
  have c2 : Nat.Coprime 2 m := coprime.coprime_dvd_left (by decide : 2 ∣ 6)
  have c3 : Nat.Coprime 3 m := coprime.coprime_dvd_left (by decide : 3 ∣ 6)
  have u2 : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr c2
  have u3 : IsUnit (3 : ZMod m) := (ZMod.isUnit_iff_coprime 3 m).mpr c3
  have u21 : IsUnit ((2 : ZMod m)-1) := by
    rw [show (2 : ZMod m)-1 = 1 by ring]
    exact isUnit_one
  have u31 : IsUnit ((3 : ZMod m)-1) := by
    rw [show (3 : ZMod m)-1 = 2 by ring]
    exact u2
  have u32 : IsUnit ((3 : ZMod m)-2) := by
    rw [show (3 : ZMod m)-2 = 1 by ring]
    exact isUnit_one
  exact Truncated.existence_four_mul_add (ZMod.finEquiv m).toEquiv _ (residuePrefix bm)
    (linearRows 2 3) (linearRows_covers u2 u3 u21 u31 u32)
    ⟨Constructions.oddOrder m ((Nat.prime_two.coprime_iff_not_dvd).mp c2)⟩
    Constructions.exists_order_ten

end MOLS.PairArrays

end

section -- Products source


open scoped BigOperators

namespace MOLS.PairArrays

def HasFive (n : ℕ) : Prop :=
  ∃ row : (Fin n × Fin n) → Fin 5 → Fin n, CoversPairs row

theorem covers_relabel {I J A B K : Type*} {row : I → K → A}
    (h : CoversPairs row) (e : J ≃ I) (f : A ≃ B) :
    CoversPairs (fun r k => f (row (e r) k)) := by
  intro i j hij
  change Function.Bijective ((Equiv.prodCongr f f) ∘ (columns row i j) ∘ e)
  exact (Equiv.prodCongr f f).bijective.comp ((h i j hij).comp e.bijective)

theorem covers_product {I J A B K : Type*} {l : I → K → A} {r : J → K → B}
    (hl : CoversPairs l) (hr : CoversPairs r) :
    CoversPairs (fun p : I × J => fun k => (l p.1 k, r p.2 k)) := by
  intro i j hij
  let e := Equiv.prodCongr (Equiv.ofBijective (columns l i j) (hl i j hij))
    (Equiv.ofBijective (columns r i j) (hr i j hij))
  let f := Equiv.prodProdProdComm A A B B
  change Function.Bijective (f ∘ e)
  exact f.bijective.comp e.bijective

theorem hasFive_mul {a b : ℕ} (ha : HasFive a) (hb : HasFive b) : HasFive (a*b) := by
  obtain ⟨left, hl⟩ := ha
  obtain ⟨right, hr⟩ := hb
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let f := (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm (Fin a) (Fin b) (Fin a) (Fin b))
  exact ⟨_, covers_relabel (covers_product hl hr) f e.symm⟩

theorem hasFive_one : HasFive 1 := by
  refine ⟨fun _ _ => 0, ?_⟩
  exact fun _ _ _ => Function.bijective_of_subsingleton _

private theorem exists_outside {F : Type*} [Fintype F] (s : Finset F)
    (h : s.card < Fintype.card F) : ∃ a : F, a ∉ s := by
  classical
  by_contra! hall
  have he : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
  simp [he] at h

theorem hasFive_prime_power {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (lower : 4 ≤ p^k) :
    HasFive (p^k) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = p^k :=
    (Nat.card_eq_fintype_card (α := F)).symm.trans (GaloisField.card p k hk)
  have ht : ({0,1} : Finset F).card ≤ 2 :=
    (Finset.card_insert_le (0:F) {1}).trans (by simp)
  obtain ⟨a,ha⟩ := exists_outside ({0,1} : Finset F) (by omega)
  have hu : ({a,0,1} : Finset F).card ≤ 3 :=
    (Finset.card_insert_le a {0,1}).trans (by omega)
  obtain ⟨b,hb⟩ := exists_outside ({a,0,1} : Finset F) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  let e : Fin (p^k) ≃ F := (Fintype.equivFinOfCardEq card).symm
  refine ⟨_, covers_relabel (linearRows_covers (a := a) (b := b) ?_ ?_ ?_ ?_ ?_)
    (Equiv.prodCongr e e) e.symm⟩
  · exact isUnit_iff_ne_zero.mpr ha.1
  · exact isUnit_iff_ne_zero.mpr hb.2.1
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha.2)
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.2.2)
  · exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hb.1)

theorem hasFive_prod {I : Type*} (s : Finset I) (q : I → ℕ)
    (h : ∀ i ∈ s, HasFive (q i)) : HasFive (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hasFive_one
  | @insert i b hi ih =>
    rw [Finset.prod_insert hi]
    exact hasFive_mul (h i (Finset.mem_insert_self i b))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasFive_of_prime_power_minimum {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, 4 ≤ p ^ n.factorization p) : HasFive n := by
  have fact := Nat.prod_factorization_pow_eq_self hn
  change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n at fact
  rw [← fact]
  apply hasFive_prod
  intro p hp
  have hk := Finsupp.mem_support_iff.mp hp
  rw [Nat.support_factorization] at hp
  exact hasFive_prime_power (Nat.prime_of_mem_primeFactors hp) hk (h p hp)

theorem hasFive_thirtysix_mul {g : ℕ} (hg : g ≠ 0) : HasFive (36*g) := by
  have hn : 36*g ≠ 0 := mul_ne_zero (by decide) hg
  refine hasFive_of_prime_power_minimum hn ?_
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < (36*g).factorization p := by
    have hs : p ∈ (36*g).factorization.support := by simpa only [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  by_cases h : 4 ≤ p
  · exact h.trans (Nat.le_self_pow hpos.ne' p)
  have hl := prime.two_le
  have cases : p = 2 ∨ p = 3 := by omega
  rcases cases with rfl | rfl
  · have div : 2^2 ∣ 36*g := (by decide : 2^2 ∣ 36).trans (dvd_mul_right _ _)
    have h₂ := (prime.pow_dvd_iff_le_factorization hn).mp div
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) h₂)
  · have div : 3^2 ∣ 36*g := (by decide : 3^2 ∣ 36).trans (dvd_mul_right _ _)
    have h₃ := (prime.pow_dvd_iff_le_factorization hn).mp div
    exact (by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_right (by decide) h₃)

theorem exists_four_mul_add_of_five {m x : ℕ}
    (hm : HasFive m) (hx : x ≤ m) (part : Nonempty (MOLS x)) :
    Nonempty (MOLS (4*m+x)) := by
  obtain ⟨row,cover⟩ := hm
  let kept : Set (Fin m) := {i | i.val < x}
  let ex : Fin x ≃ kept :=
    { toFun := fun i => ⟨Fin.castLE hx i, i.isLt⟩
      invFun := fun i => ⟨i.val.val,i.property⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  have cut : CoversPairs (fun (r : Fin m × Fin m) (i : Fin 4) => row r i.castSucc) := by
    intro i j h
    exact cover i.castSucc j.castSucc (fun he => h (Fin.ext (congrArg (fun v : Fin 5 => v.val) he)))
  exact Truncated.existence_four_mul_add (Equiv.refl _) kept ex row cover
    ⟨toMOLS (Equiv.refl _) cut⟩ part

theorem exists_order74 : Nonempty (MOLS 74) := by
  have h := hasFive_prime_power (by decide : Nat.Prime 2) (by decide : 4 ≠ 0) (by decide)
  exact exists_four_mul_add_of_five h (by decide : 10 ≤ 2^4) Constructions.exists_order_ten

end MOLS.PairArrays

end


theorem solution {m x : ℕ} (hm : m ≠ 0) (hx : x ≤ m)
    (hpow : ∀ p ∈ m.primeFactors, 4 ≤ p ^ m.factorization p)
    (seed : Nonempty (MOLS x)) : Nonempty (MOLS (4*m+x)) :=
  MOLS.PairArrays.exists_four_mul_add_of_five
    (MOLS.PairArrays.hasFive_of_prime_power_minimum hm hpow) hx seed
