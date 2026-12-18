-- Prove2me | solution 1 for AdvFTQC.LargeAlphabet.claim_6_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:55:47.091806+00:00
-- url     : https://prove2.me/submissions/b687f4ea-a34e-478f-a660-5a7d37100e3a

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation
import Theorems.hex_30.hex_43.Thm_AdvFTQC_LargeAlphabet_lemma_6_12

open scoped BigOperators Matrix
set_option linter.unusedSectionVars false

namespace C614
open AdvFTQC.LargeAlphabet

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `O` acts classically on matrix units: `|x⟩⟨x'| ↦ |g x⟩⟨g x'|` if `c x x'`, else `0`. -/
def IsCl {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (O : SupOp F X Y) (g : (X → F) → (Y → F)) (c : (X → F) → (X → F) → Prop) : Prop :=
  ∀ x x', (c x x' → O (Matrix.single x x' 1) = Matrix.single (g x) (g x') 1) ∧
    (¬ c x x' → O (Matrix.single x x' 1) = 0)

theorem IsCl.comp {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {O₁ : SupOp F X Y} {O₂ : SupOp F Y Z} {g₁ g₂} {c₁ c₂}
    (h₁ : IsCl O₁ g₁ c₁) (h₂ : IsCl O₂ g₂ c₂) :
    IsCl (O₂ ∘ₗ O₁) (g₂ ∘ g₁) (fun x x' => c₁ x x' ∧ c₂ (g₁ x) (g₁ x')) := by
  intro x x'
  constructor
  · rintro ⟨hc₁, hc₂⟩
    rw [LinearMap.comp_apply, (h₁ x x').1 hc₁, (h₂ _ _).1 hc₂]
    rfl
  · intro hc
    rw [LinearMap.comp_apply]
    by_cases hc₁ : c₁ x x'
    · rw [(h₁ x x').1 hc₁, (h₂ _ _).2 (fun h => hc ⟨hc₁, h⟩)]
    · rw [(h₁ x x').2 hc₁, map_zero]

theorem IsCl.id {X : Type} [Fintype X] [DecidableEq X] :
    IsCl (LinearMap.id : SupOp F X X) (fun x => x) (fun _ _ => True) := by
  intro x x'
  exact ⟨fun _ => rfl, fun h => absurd trivial h⟩

theorem IsCl.congr {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {O : SupOp F X Y} {g g' : (X → F) → (Y → F)} {c c' : (X → F) → (X → F) → Prop}
    (h : IsCl O g c) (hg : ∀ x, g x = g' x) (hc : ∀ x x', c x x' ↔ c' x x') : IsCl O g' c' := by
  intro x x'
  refine ⟨fun h1 => ?_, fun h1 => (h x x').2 (fun h2 => h1 ((hc x x').1 h2))⟩
  rw [(h x x').1 ((hc x x').2 h1), hg, hg]

open Classical in
/-- the matrix `|y⟩⟨x| ↦ [y = f x]` -/
noncomputable def bmat {X Y : Type} (f : (X → F) → (Y → F)) : Matrix (Y → F) (X → F) ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem sandwich_bmat {X : Type} [Fintype X] [DecidableEq X] (f : (X → F) → (X → F)) :
    IsCl (sandwich (bmat f) (bmat f)ᴴ) f (fun _ _ => True) := by
  classical
  intro x x'
  refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
  have h1 : bmat f * Matrix.single x x' (1 : ℂ) = Matrix.single (f x) x' 1 := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.single_apply, bmat, Matrix.of_apply, ite_and, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hy : y = f x <;> by_cases hz : x' = z <;> simp [hy, hz, eq_comm]
  have h2 : Matrix.single (f x) x' (1 : ℂ) * (bmat f)ᴴ = Matrix.single (f x) (f x') 1 := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.single_apply, bmat, Matrix.of_apply, ite_and, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.conjTranspose_apply]
    by_cases hy : f x = y <;> by_cases hz : z = f x' <;> simp [hy, hz, eq_comm]
  simp only [sandwich, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [← Matrix.mul_assoc, h1, h2]

theorem ofLiouville_single {X Y : Type} [Fintype X] [DecidableEq X]
    (L : Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ) (x x' : X → F) :
    ofLiouville L (Matrix.single x x' 1) = Matrix.of fun y y' => L (y, y') (x, x') := by
  ext y y'
  simp only [ofLiouville, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.single_apply,
    ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extend_eq_iff {X N : Type} (e : X ↪ N) (a : X → F) (x y : N → F) :
    Function.extend e a x = y ↔ (a = y ∘ e ∧ ∀ v, v ∉ Set.range e → x v = y v) := by
  constructor
  · rintro rfl
    refine ⟨?_, fun v hv => ?_⟩
    · funext i
      simp [e.injective.extend_apply]
    · rw [Function.extend_apply']
      intro ⟨i, hi⟩; exact hv ⟨i, hi⟩
  · rintro ⟨ha, hoff⟩
    funext v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hv
      rw [e.injective.extend_apply, ha]; rfl
    · rw [Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hv ⟨i, hi⟩)]
      exact hoff v hv

/-- placing a classical superoperator on the qudits `e(X)` -/
theorem placeSup_cl {X N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N]
    (e : X ↪ N) {O : SupOp F X X} {f : (X → F) → (X → F)} {c : (X → F) → (X → F) → Prop}
    (hO : IsCl O f c) :
    IsCl (placeSup e O) (fun x => Function.extend e (f (x ∘ e)) x)
      (fun x x' => c (x ∘ e) (x' ∘ e)) := by
  classical
  intro x x'
  constructor
  · intro hc
    unfold placeSup
    refine Eq.trans (ofLiouville_single _ x x') ?_
    ext y y'
    simp only [Matrix.of_apply, liouville]
    rw [(hO _ _).1 hc]
    simp only [Matrix.single_apply]
    by_cases h1 : Function.extend e (f (x ∘ ⇑e)) x = y ∧ Function.extend e (f (x' ∘ ⇑e)) x' = y'
    · rw [if_pos h1]
      obtain ⟨h1a, h1b⟩ := h1
      rw [extend_eq_iff] at h1a h1b
      rw [if_pos ⟨h1a.1, h1b.1⟩, if_pos (fun v hv => ⟨(h1a.2 v hv).symm, (h1b.2 v hv).symm⟩),
        one_mul]
    · rw [if_neg h1]
      by_cases h2 : f (x ∘ ⇑e) = y ∘ ⇑e ∧ f (x' ∘ ⇑e) = y' ∘ ⇑e
      · rw [if_pos h2]
        by_cases h3 : ∀ v, v ∉ Set.range ⇑e → y v = x v ∧ y' v = x' v
        · exfalso; apply h1
          exact ⟨(extend_eq_iff e _ x y).2 ⟨h2.1, fun v hv => (h3 v hv).1.symm⟩,
            (extend_eq_iff e _ x' y').2 ⟨h2.2, fun v hv => (h3 v hv).2.symm⟩⟩
        · rw [if_neg h3, mul_zero]
      · rw [if_neg h2, zero_mul]
  · intro hc
    unfold placeSup
    refine Eq.trans (ofLiouville_single _ x x') ?_
    ext y y'
    simp only [Matrix.of_apply, liouville]
    rw [(hO _ _).2 hc]
    simp

/-! ### the three gate types -/

theorem gateX_eq (a : F) : gateX a = bmat (fun (x : Unit → F) (_ : Unit) => x () + a) := by
  classical
  ext y x
  simp only [gateX, bmat, Matrix.of_apply]
  by_cases h : y () = x () + a
  · rw [if_pos h, if_pos]; funext u; exact h
  · rw [if_neg h, if_neg]; intro h'; exact h (congrFun h' ())

theorem gateCCX_eq (a : F) : gateCCX a =
    bmat (fun (x : Fin 3 → F) (r : Fin 3) => if r = 2 then a * x 0 * x 1 + x 2 else x r) := by
  classical
  ext y x
  simp only [gateCCX, bmat, Matrix.of_apply]
  by_cases h : y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = a * x 0 * x 1 + x 2
  · rw [if_pos h, if_pos]
    funext r; fin_cases r
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rw [if_neg h, if_neg]
    intro h'
    exact h ⟨congrFun h' 0, congrFun h' 1, congrFun h' 2⟩

theorem initZ_cl : IsCl (initZ Unit : SupOp F Unit Unit) (fun _ => 0) (fun a a' => a = a') := by
  intro x x'
  constructor
  · intro hx
    unfold initZ
    refine Eq.trans (ofLiouville_single _ x x') ?_
    ext y y'
    simp only [Matrix.of_apply, Matrix.single_apply]
    by_cases h : y = 0 ∧ y' = 0
    · rw [if_pos ⟨h.1, h.2, hx⟩, if_pos ⟨h.1.symm, h.2.symm⟩]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  · intro hx
    unfold initZ
    refine Eq.trans (ofLiouville_single _ x x') ?_
    ext y y'
    simp only [Matrix.of_apply]
    rw [if_neg (fun h' => hx h'.2.2)]
    rfl

theorem extend_unit {N : Type} [DecidableEq N] (v : N) (c : F) (x : N → F) :
    Function.extend (unitEmb v) (fun _ => c) x = Function.update x v c := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self]
    exact (unitEmb w).injective.extend_apply _ _ ()
  · rw [Function.update_of_ne hw, Function.extend_apply']
    rintro ⟨u, hu⟩; exact hw hu.symm

theorem cl_pauliX {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (a : F) (v : N) :
    IsCl ((Gate.pauliX a v : Gate F N M).sup ζ) (fun x => Function.update x v (x v + a))
      (fun _ _ => True) := by
  have h := placeSup_cl (unitEmb v) (sandwich_bmat (fun (x : Unit → F) (_ : Unit) => x () + a))
  rw [← gateX_eq] at h
  refine IsCl.congr h (fun x => ?_) (fun _ _ => Iff.rfl)
  exact extend_unit v (x v + a) x

theorem cl_init {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (v : N) :
    IsCl ((Gate.init false v : Gate F N M).sup ζ) (fun x => Function.update x v 0)
      (fun x x' => x v = x' v) := by
  have h := placeSup_cl (unitEmb v) (initZ_cl (F := F))
  refine IsCl.congr h (fun x => ?_) (fun x x' => ?_)
  · exact extend_unit v 0 x
  · constructor
    · intro h'; exact congrFun h' ()
    · intro h'; funext u; exact h'

theorem cl_ccx {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (a : F) (e : Fin 3 ↪ N) :
    IsCl ((Gate.ccx a e : Gate F N M).sup ζ)
      (fun x => Function.update x (e 2) (a * x (e 0) * x (e 1) + x (e 2))) (fun _ _ => True) := by
  have h := placeSup_cl e (sandwich_bmat
    (fun (x : Fin 3 → F) (r : Fin 3) => if r = 2 then a * x 0 * x 1 + x 2 else x r))
  rw [← gateCCX_eq] at h
  refine IsCl.congr h (fun x => ?_) (fun _ _ => Iff.rfl)
  funext w
  by_cases hw : w ∈ Set.range e
  · obtain ⟨r, rfl⟩ := hw
    rw [e.injective.extend_apply]
    by_cases hr : r = 2
    · subst hr; simp
    · rw [if_neg hr, Function.update_of_ne (fun h => hr (e.injective h))]
      rfl
  · rw [Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hw ⟨r, hr⟩),
      Function.update_of_ne (fun h => hw ⟨2, h.symm⟩)]

/-! ### layers, time steps, swap circuits -/

/-- composite classical map of a list of gates (`foldr`: the last gate acts first) -/
def lmap {N G : Type} (m : G → (N → F) → (N → F)) : List G → (N → F) → (N → F)
  | [] => fun x => x
  | g :: gs => m g ∘ lmap m gs

def lcond {N G : Type} (m : G → (N → F) → (N → F)) (c : G → (N → F) → (N → F) → Prop) :
    List G → (N → F) → (N → F) → Prop
  | [] => fun _ _ => True
  | g :: gs => fun x x' => lcond m c gs x x' ∧ c g (lmap m gs x) (lmap m gs x')

theorem cl_layer {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ)
    (m : Gate F N M → (N → F) → (N → F)) (c : Gate F N M → (N → F) → (N → F) → Prop) :
    ∀ gs : List (Gate F N M), (∀ g ∈ gs, IsCl (g.sup ζ) (m g) (c g)) →
      IsCl (layerSup gs ζ) (lmap m gs) (lcond m c gs)
  | [], _ => IsCl.id
  | g :: gs, h => by
    have ih := cl_layer ζ m c gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    have := IsCl.comp ih (h g List.mem_cons_self)
    exact this

/-- composition of a list of superoperators, the head acting first -/
def lcomp {N ι : Type} [Fintype N] [DecidableEq N] (O : ι → SupOp F N N) :
    List ι → SupOp F N N
  | [] => LinearMap.id
  | i :: l => lcomp O l ∘ₗ O i

theorem foldl_eq_lcomp {N ι : Type} [Fintype N] [DecidableEq N] (O : ι → SupOp F N N) :
    ∀ (l : List ι) (X : Op F N), l.foldl (fun X i => O i X) X = lcomp O l X
  | [], _ => rfl
  | i :: l, X => by
    rw [List.foldl_cons, foldl_eq_lcomp O l]
    rfl

def tmap {N ι : Type} (g : ι → (N → F) → (N → F)) : List ι → (N → F) → (N → F)
  | [] => fun x => x
  | i :: l => tmap g l ∘ g i

def tcond {N ι : Type} (g : ι → (N → F) → (N → F)) (c : ι → (N → F) → (N → F) → Prop) :
    List ι → (N → F) → (N → F) → Prop
  | [] => fun _ _ => True
  | i :: l => fun x x' => c i x x' ∧ tcond g c l (g i x) (g i x')

theorem cl_lcomp {N ι : Type} [Fintype N] [DecidableEq N] (O : ι → SupOp F N N)
    (g : ι → (N → F) → (N → F)) (c : ι → (N → F) → (N → F) → Prop) :
    ∀ l : List ι, (∀ i ∈ l, IsCl (O i) (g i) (c i)) → IsCl (lcomp O l) (tmap g l) (tcond g c l)
  | [], _ => IsCl.id
  | i :: l, h => by
    have ih := cl_lcomp O g c l (fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))
    exact IsCl.comp (h i List.mem_cons_self) ih

theorem finRange_add (n m : ℕ) : List.finRange (n + m) =
    (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
      List.getElem_map]
    split_ifs with h
    · ext; simp
    · ext; simp; omega

theorem basisMapOp_eq_bmat {X : Type} [Fintype X] [DecidableEq X] (f : (X → F) → (X → F)) :
    (basisMapOp f : Matrix (X → F) (X → F) ℂ) = bmat f := by
  classical
  ext y x
  simp only [basisMapOp, bmat, Matrix.of_apply]
  by_cases h : y = f x <;> simp [h]

theorem cl_swapSup {S : Type} [Fintype S] [DecidableEq S] (a b : S) :
    IsCl (swapSup a b : SupOp F S S) (fun x => x ∘ Equiv.swap a b) (fun _ _ => True) := by
  unfold swapSup
  rw [basisMapOp_eq_bmat]
  exact sandwich_bmat _

theorem cl_relabel {S : Type} [Fintype S] [DecidableEq S] (π : Equiv.Perm S) :
    IsCl (relabelSup π : SupOp F S S) (fun x => x ∘ π.symm) (fun _ _ => True) := by
  intro x x'
  refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
  ext y y'
  show (Matrix.single x x' (1 : ℂ)) (y ∘ π) (y' ∘ π) = Matrix.single (x ∘ π.symm) (x' ∘ π.symm) 1 y y'
  simp only [Matrix.single_apply]
  have e1 : (x = y ∘ π) ↔ (x ∘ π.symm = y) := by
    constructor
    · rintro rfl; funext v; simp
    · rintro rfl; funext v; simp
  have e2 : (x' = y' ∘ π) ↔ (x' ∘ π.symm = y') := by
    constructor
    · rintro rfl; funext v; simp
    · rintro rfl; funext v; simp
  by_cases h : x ∘ π.symm = y ∧ x' ∘ π.symm = y'
  · rw [if_pos h, if_pos ⟨e1.2 h.1, e2.2 h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨e1.1 h'.1, e2.1 h'.2⟩)]

theorem IsCl.map_unique {X : Type} [Fintype X] [DecidableEq X] {O : SupOp F X X} {g₁ g₂}
    (h₁ : IsCl O g₁ (fun _ _ => True)) (h₂ : IsCl O g₂ (fun _ _ => True)) : g₁ = g₂ := by
  funext x
  have e := ((h₁ x x).1 trivial).symm.trans ((h₂ x x).1 trivial)
  have := congrFun (congrFun e (g₁ x)) (g₁ x)
  rw [Matrix.single_apply_same] at this
  by_contra hne
  have h0 : (Matrix.single (g₂ x) (g₂ x) (1 : ℂ)) (g₁ x) (g₁ x) = 0 := by
    rw [Matrix.single_apply, if_neg (fun h => hne h.1.symm)]
  rw [h0] at this
  exact one_ne_zero this

def slmap {S : Type} [DecidableEq S] : List (S × S) → (S → F) → (S → F)
  | [] => fun x => x
  | p :: ps => (fun x => x ∘ Equiv.swap p.1 p.2) ∘ slmap ps

theorem cl_swapLayer {S : Type} [Fintype S] [DecidableEq S] :
    ∀ ps : List (S × S), IsCl (swapLayerSup ps : SupOp F S S) (slmap ps) (fun _ _ => True)
  | [] => IsCl.id
  | p :: ps => by
    have := IsCl.comp (cl_swapLayer ps) (cl_swapSup (F := F) p.1 p.2)
    exact IsCl.congr this (fun _ => rfl) (fun _ _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩)

theorem cl_foldl_comp {S ι : Type} [Fintype S] [DecidableEq S] (L : ι → SupOp F S S)
    (gl : ι → (S → F) → (S → F)) (hL : ∀ i, IsCl (L i) (gl i) (fun _ _ => True)) :
    ∀ (l : List ι) (acc : SupOp F S S) (gacc : (S → F) → (S → F)),
      IsCl acc gacc (fun _ _ => True) →
      IsCl (l.foldl (fun acc t => L t ∘ₗ acc) acc) (l.foldl (fun f t => gl t ∘ f) gacc)
        (fun _ _ => True)
  | [], _, _, h => h
  | i :: l, acc, gacc, h => by
    simp only [List.foldl_cons]
    apply cl_foldl_comp L gl hL l
    exact IsCl.congr (IsCl.comp h (hL i)) (fun _ => rfl)
      (fun _ _ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩)

/-- the classical map of a circuit over `{Swap}` -/
theorem cl_swapCircuit {S : Type} [Fintype S] [DecidableEq S] {T : ℕ}
    (layers : Fin T → List (S × S)) :
    IsCl (swapCircuitSup layers : SupOp F S S)
      ((List.finRange T).foldl (fun f t => slmap (layers t) ∘ f) (fun x => x)) (fun _ _ => True) :=
  cl_foldl_comp _ _ (fun t => cl_swapLayer (layers t)) _ _ _ IsCl.id

/-! ### reduced output of a classical circuit -/

theorem embedZero_refl {N : Type} [Fintype N] [DecidableEq N] (σ : Op F N) :
    embedZero (Function.Embedding.refl N) σ = σ := by
  ext y y'
  simp only [embedZero, Matrix.of_apply, Function.Embedding.refl_apply]
  rw [if_pos (fun v hv => absurd ⟨v, rfl⟩ hv), mul_one]
  rfl

theorem ptraceTo_refl {N : Type} [Fintype N] [DecidableEq N] (X : Op F N) :
    ptraceTo (Function.Embedding.refl N) X = X := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a']
    · rw [if_pos ⟨rfl, rfl, fun v hv => absurd ⟨v, rfl⟩ hv⟩]
    · intro b _ hb
      rw [if_neg (fun h => hb h.2.1)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [if_neg (fun h => hb h.1)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ptraceTo_single {H N : Type} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
    (e : H ↪ N) (z z' : N → F) (a a' : H → F) :
    ptraceTo e (Matrix.single z z' (1 : ℂ)) a a' =
      if z ∘ e = a ∧ z' ∘ e = a' ∧ ∀ v, v ∉ Set.range e → z v = z' v then 1 else 0 := by
  simp only [ptraceTo, Matrix.of_apply]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z']
    · simp only [Matrix.single_apply_same]
    · intro b _ hb
      split_ifs
      · rw [Matrix.single_apply, if_neg (fun h => hb h.2.symm)]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => ?_
    split_ifs
    · rw [Matrix.single_apply, if_neg (fun h => hb h.1.symm)]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem postRun_apply {N M : Type} [Fintype N] [DecidableEq N] {T : ℕ}
    (Q : Circuit F N N N M T) (hin : Q.inE = Function.Embedding.refl N)
    (hout : Q.outE = Function.Embedding.refl N) (ζ : M → ℂ) (ρ : Op F N) (y y' : N → F) :
    Q.postRun ζ ρ y y' = ∑ x, ∑ x', lcomp (fun t => Q.step t ζ) (List.finRange T)
      (Matrix.single x x' 1) y y' * ρ x x' := by
  simp only [Circuit.postRun, ofLiouville, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  rw [hin, hout, embedZero_refl, ptraceTo_refl, foldl_eq_lcomp]

/-- `ptraceTo e` as a linear map -/
noncomputable def ptL {H N : Type} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
    (e : H ↪ N) : Op F N →ₗ[ℂ] Op F H where
  toFun X := ptraceTo e X
  map_add' X Y := by
    ext a a'
    simp only [ptraceTo, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp
  map_smul' c X := by
    ext a a'
    simp only [ptraceTo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp

open Classical in
/-- gluing values on `e(H)` and off it -/
noncomputable def glue {H N : Type} (e : H ↪ N) (c : H → F) (b : {v // v ∉ Set.range e} → F) :
    N → F :=
  Function.extend e c (fun v => if h : v ∈ Set.range e then 0 else b ⟨v, h⟩)

theorem glue_eq_iff {H N : Type} (e : H ↪ N) (c : H → F) (b : {v // v ∉ Set.range e} → F)
    (x : N → F) : glue e c b = x ↔ (c = x ∘ e ∧ ∀ v : {v // v ∉ Set.range e}, b v = x v) := by
  classical
  rw [glue, extend_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v => ?_⟩
    have := h2 v.1 v.2
    rwa [dif_neg v.2] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    rw [dif_neg hv]
    exact h2 ⟨v, hv⟩

theorem final_assembly {H N M : Type} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
    {T : ℕ} (e : H ↪ N) (π : Equiv.Perm H) (Q : Circuit F N N N M T) (ζ : M → ℂ)
    (hin : Q.inE = Function.Embedding.refl N) (hout : Q.outE = Function.Embedding.refl N)
    (G : (N → F) → (N → F)) (Cond : (N → F) → (N → F) → Prop)
    (hQ : IsCl (lcomp (fun t => Q.step t ζ) (List.finRange T)) G Cond)
    (hG : ∀ x, G x ∘ e = (x ∘ e) ∘ π.symm)
    (hC : ∀ x x', (Cond x x' ∧ ∀ v, v ∉ Set.range e → G x v = G x' v) ↔
      ∀ v, v ∉ Set.range e → x v = x' v)
    (A : Op F H) (B : Op F {v // v ∉ Set.range e}) :
    ptraceTo e (Q.postRun ζ (joinOp e A B)) = B.trace • relabelSup π A := by
  classical
  set L := lcomp (fun t => Q.step t ζ) (List.finRange T) with hLdef
  have hpost : Q.postRun ζ (joinOp e A B) =
      ∑ x, ∑ x', (joinOp e A B x x') • L (Matrix.single x x' 1) := by
    ext y y'
    rw [postRun_apply Q hin hout]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    ring
  have hent : ∀ x x' a a', ptraceTo e (L (Matrix.single x x' 1)) a a' =
      if (∀ v, v ∉ Set.range e → x v = x' v) ∧ (x ∘ e) ∘ π.symm = a ∧ (x' ∘ e) ∘ π.symm = a'
      then 1 else 0 := by
    intro x x' a a'
    by_cases hc : Cond x x'
    · rw [(hQ x x').1 hc, ptraceTo_single, hG, hG]
      by_cases hoff : ∀ v, v ∉ Set.range e → x v = x' v
      · have hG' := ((hC x x').2 hoff).2
        by_cases hh : (x ∘ e) ∘ π.symm = a ∧ (x' ∘ e) ∘ π.symm = a'
        · rw [if_pos ⟨hh.1, hh.2, hG'⟩, if_pos ⟨hoff, hh.1, hh.2⟩]
        · rw [if_neg (fun h => hh ⟨h.1, h.2.1⟩), if_neg (fun h => hh ⟨h.2.1, h.2.2⟩)]
      · rw [if_neg (fun h => hoff ((hC x x').1 ⟨hc, h.2.2⟩)), if_neg (fun h => hoff h.1)]
    · rw [(hQ x x').2 hc]
      have h0 : ptraceTo e (0 : Op F N) = 0 := (ptL e).map_zero
      rw [h0, if_neg (fun h => hc ((hC x x').2 h.1).1)]
      rfl
  ext a a'
  have h1 : ptraceTo e (Q.postRun ζ (joinOp e A B)) a a' =
      ∑ x, ∑ x', joinOp e A B x x' *
        (if (∀ v, v ∉ Set.range e → x v = x' v) ∧ (x ∘ e) ∘ π.symm = a ∧ (x' ∘ e) ∘ π.symm = a'
          then 1 else 0) := by
    have := congrArg (fun M => M a a') (congrArg (ptL e) hpost)
    simp only [map_sum, map_smul] at this
    change ptraceTo e (Q.postRun ζ (joinOp e A B)) a a' = _ at this
    rw [this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [← hent x x' a a']
    rfl
  rw [h1]
  have hπ : ∀ (y : N → F) (c : H → F), (y ∘ e) ∘ π.symm = c ↔ y ∘ e = c ∘ π := by
    intro y c
    constructor
    · rintro rfl; funext i; simp
    · rintro h; rw [h]; funext i; simp
  -- the inner sum
  have hinner : ∀ x : N → F, (∑ x', joinOp e A B x x' *
      (if (∀ v, v ∉ Set.range e → x v = x' v) ∧ (x ∘ e) ∘ π.symm = a ∧ (x' ∘ e) ∘ π.symm = a'
        then 1 else 0)) =
      if x ∘ e = a ∘ π then A (a ∘ π) (a' ∘ π) * B (fun v => x v) (fun v => x v) else 0 := by
    intro x
    set x₀ := glue e (a' ∘ π) (fun v => x v) with hx₀
    have hx₀e : x₀ ∘ e = a' ∘ π := ((glue_eq_iff e _ _ x₀).1 rfl).1.symm
    have hx₀off : ∀ v : {v // v ∉ Set.range e}, x v = x₀ v := ((glue_eq_iff e _ _ x₀).1 rfl).2
    rw [Finset.sum_eq_single x₀]
    · by_cases hxa : x ∘ e = a ∘ π
      · rw [if_pos hxa, if_pos ⟨fun v hv => hx₀off ⟨v, hv⟩, (hπ x a).2 hxa, (hπ x₀ a').2 hx₀e⟩,
          mul_one]
        simp only [joinOp, Matrix.of_apply]
        rw [hxa, hx₀e]
        congr 1
        congr 1
        funext v
        exact (hx₀off v).symm
      · rw [if_neg hxa, if_neg (fun h => hxa ((hπ x a).1 h.2.1)), mul_zero]
    · intro x' _ hx'
      rw [if_neg, mul_zero]
      rintro ⟨hoff, -, ha'⟩
      apply hx'
      rw [eq_comm, hx₀, glue_eq_iff]
      exact ⟨((hπ x' a').1 ha').symm, fun v => hoff v.1 v.2⟩
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  have hB : ∑ x ∈ Finset.univ.filter (fun x : N → F => x ∘ e = a ∘ π),
      B (fun v => x v) (fun v => x v) = B.trace := by
    rw [Matrix.trace]
    refine Finset.sum_nbij' (fun x v => x v) (fun b => glue e (a ∘ π) b) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro b _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((glue_eq_iff e _ _ _).1 rfl).1.symm
    · intro x hx
      have hx' : x ∘ e = a ∘ π := by simpa using hx
      rw [glue_eq_iff]
      replace hx := hx'
      exact ⟨hx.symm, fun v => rfl⟩
    · intro b _
      funext v
      exact (((glue_eq_iff e (a ∘ π) b _).1 rfl).2 v).symm
    · intro x _; rfl
  rw [hB, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-! ### pointwise descriptions of layers -/

/-- classical maps of the gates `X^a`, `CCX^a`, `Init_Z` -/
def gmap {N M : Type} [DecidableEq N] : Gate F N M → (N → F) → (N → F)
  | Gate.pauliX a v => fun x => Function.update x v (x v + a)
  | Gate.ccx a e => fun x => Function.update x (e 2) (a * x (e 0) * x (e 1) + x (e 2))
  | Gate.init α v => fun x => if α then x else Function.update x v 0
  | _ => fun x => x

def gcond {N M : Type} : Gate F N M → (N → F) → (N → F) → Prop
  | Gate.init _ v => fun x x' => x v = x' v
  | _ => fun _ _ => True

theorem cl_gate {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) (g : Gate F N M)
    (hg : IsInitZXCCX g) : IsCl (g.sup ζ) (gmap g) (gcond g) := by
  cases g with
  | pauliX a v => exact cl_pauliX ζ a v
  | ccx a e => exact cl_ccx ζ a e
  | init α v =>
    cases α with
    | false => exact cl_init ζ v
    | true => exact absurd hg (by simp [IsInitZXCCX])
  | had d v => exact absurd hg (by simp [IsInitZXCCX])
  | pauliZ a v => exact absurd hg (by simp [IsInitZXCCX])
  | cx a e => exact absurd hg (by simp [IsInitZXCCX])
  | cf α m₁ m₂ f e b => exact absurd hg (by simp [IsInitZXCCX])

theorem lmap_init {N M : Type} [DecidableEq N] :
    ∀ (vs : List N) (x : N → F) (w : N),
      lmap gmap ((vs.map (Gate.init false)) : List (Gate F N M)) x w = if w ∈ vs then 0 else x w
  | [], x, w => by simp [lmap]
  | v :: vs, x, w => by
    simp only [List.map_cons, lmap, Function.comp_apply, gmap, Bool.false_eq_true, if_false]
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, lmap_init vs x w]
      simp [hw]

theorem lcond_init {N M : Type} [DecidableEq N] :
    ∀ (vs : List N) (x x' : N → F),
      lcond gmap gcond ((vs.map (Gate.init false)) : List (Gate F N M)) x x' ↔ ∀ v ∈ vs, x v = x' v
  | [], x, x' => by simp [lcond]
  | v :: vs, x, x' => by
    simp only [List.map_cons, lcond, gcond]
    rw [lcond_init vs x x', lmap_init vs x v, lmap_init vs x' v]
    constructor
    · rintro ⟨h1, h2⟩ w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · by_cases hv : w ∈ vs
        · exact h1 w hv
        · rwa [if_neg hv, if_neg hv] at h2
      · exact h1 w hw
    · intro h
      refine ⟨fun w hw => h w (List.mem_cons_of_mem _ hw), ?_⟩
      split_ifs
      · rfl
      · exact h v List.mem_cons_self

theorem lmap_X {N M : Type} [DecidableEq N] :
    ∀ (vs : List N), vs.Nodup → ∀ (x : N → F) (w : N),
      lmap gmap ((vs.map (Gate.pauliX 1)) : List (Gate F N M)) x w =
        x w + if w ∈ vs then 1 else 0
  | [], _, x, w => by simp [lmap]
  | v :: vs, hnd, x, w => by
    simp only [List.map_cons, lmap, Function.comp_apply, gmap]
    have hnd' := List.nodup_cons.1 hnd
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, lmap_X vs hnd'.2 x w, if_neg hnd'.1]
      simp
    · rw [Function.update_of_ne hw, lmap_X vs hnd'.2 x w]
      simp [hw]

theorem lcond_true {N M : Type} [DecidableEq N] (gs : List (Gate F N M))
    (h : ∀ g ∈ gs, ∀ x x', gcond g x x') (x x' : N → F) : lcond gmap gcond gs x x' := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')), h g List.mem_cons_self _ _⟩

/-- simultaneous `CCX` updates on gates whose qudits are pairwise disjoint -/
theorem lmap_ccx {N M : Type} [DecidableEq N] (a : F) :
    ∀ (es : List (Fin 3 ↪ N)), es.Pairwise (fun e e' => ∀ r r', e r ≠ e' r') → ∀ (x : N → F),
      (∀ e ∈ es, lmap gmap ((es.map (Gate.ccx a)) : List (Gate F N M)) x (e 2) =
        a * x (e 0) * x (e 1) + x (e 2)) ∧
      (∀ w, (∀ e ∈ es, e 2 ≠ w) →
        lmap gmap ((es.map (Gate.ccx a)) : List (Gate F N M)) x w = x w)
  | [], _, x => ⟨fun e he => absurd he (by simp), fun w _ => rfl⟩
  | e :: es, hp, x => by
    have hp' := List.pairwise_cons.1 hp
    have ih := lmap_ccx (M := M) a es hp'.2 x
    simp only [List.map_cons, lmap, Function.comp_apply, gmap]
    have hfr : ∀ r, lmap gmap ((es.map (Gate.ccx a)) : List (Gate F N M)) x (e r) = x (e r) :=
      fun r => ih.2 _ (fun e' he' h => hp'.1 e' he' r 2 h.symm)
    refine ⟨fun e' he' => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · rw [Function.update_self, hfr 0, hfr 1, hfr 2]
      · rw [Function.update_of_ne (fun h => hp'.1 e' he' 2 2 h.symm), ih.1 e' he']
    · rw [Function.update_of_ne (fun h => hw e List.mem_cons_self h.symm),
        ih.2 w (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))]

/-- pointwise description of a layer of disjoint swaps -/
theorem slmap_spec {S : Type} [DecidableEq S] :
    ∀ (ps : List (S × S)), (∀ p ∈ ps, p.1 ≠ p.2) →
      ps.Pairwise (fun p p' => p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2) →
      ∀ f : S → F,
      (∀ p ∈ ps, slmap ps f p.1 = f p.2 ∧ slmap ps f p.2 = f p.1) ∧
      (∀ y, (∀ p ∈ ps, p.1 ≠ y ∧ p.2 ≠ y) → slmap ps f y = f y)
  | [], _, _, f => ⟨fun p hp => absurd hp (by simp), fun y _ => rfl⟩
  | p :: ps, hne, hpw, f => by
    have hpw' := List.pairwise_cons.1 hpw
    have ih := slmap_spec ps (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hpw'.2 f
    have hstep : ∀ y, slmap (p :: ps) f y = slmap ps f (Equiv.swap p.1 p.2 y) := fun y => rfl
    have hp12 := hne p List.mem_cons_self
    refine ⟨fun q hq => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · rw [hstep, hstep, Equiv.swap_apply_left, Equiv.swap_apply_right]
        constructor
        · exact ih.2 _ (fun q' hq' => ⟨(hpw'.1 q' hq').2.2.1.symm, (hpw'.1 q' hq').2.2.2.symm⟩)
        · exact ih.2 _ (fun q' hq' => ⟨(hpw'.1 q' hq').1.symm, (hpw'.1 q' hq').2.1.symm⟩)
      · have h1 := hpw'.1 q hq
        rw [hstep, hstep, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1.1) (Ne.symm h1.2.2.1),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm h1.2.1) (Ne.symm h1.2.2.2)]
        exact ih.1 q hq
    · have hy0 := hy p List.mem_cons_self
      rw [hstep, Equiv.swap_apply_of_ne_of_ne (Ne.symm hy0.1) (Ne.symm hy0.2)]
      exact ih.2 y (fun q hq => hy q (List.mem_cons_of_mem _ hq))

/-! ### geometry of the hypercube arrangement -/

section Geometry

variable {u k s : ℕ}

theorem four_pow_le : 4 ^ u ≤ bbar u := by unfold bbar; omega

/-- the data block with base-4 digits `d` -/
def blk (d : Fin u → Fin 4) : Fin (bbar u) := Fin.castLE four_pow_le (finFunctionFinEquiv d)

/-- the ancilla block attached to `blk d` -/
def blkA (d : Fin u → Fin 4) : Fin (bbar u) :=
  ⟨(finFunctionFinEquiv d).val + 4 ^ u, by unfold bbar; have := (finFunctionFinEquiv d).2; omega⟩

theorem blk_val (d : Fin u → Fin 4) : (blk d).val = (finFunctionFinEquiv d).val := rfl

theorem blk_lt (d : Fin u → Fin 4) : (blk d).val < 4 ^ u := (finFunctionFinEquiv d).2

theorem blkA_ge (d : Fin u → Fin 4) : 4 ^ u ≤ (blkA d).val := by simp [blkA]

theorem blk_inj {d d' : Fin u → Fin 4} (h : blk d = blk d') : d = d' := by
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [blk_val] using this

theorem blkA_inj {d d' : Fin u → Fin 4} (h : blkA d = blkA d') : d = d' := by
  apply finFunctionFinEquiv.injective
  apply Fin.ext
  have := congrArg Fin.val h
  simp [blkA] at this
  exact this

theorem blk_ne_blkA (d d' : Fin u → Fin 4) : blk d ≠ blkA d' := by
  intro h
  have h1 := blk_lt d
  have h2 := blkA_ge d'
  rw [h] at h1
  omega

/-- block digit and in-block position of a coordinate value `z ∈ [2^s] ⊆ [4k]` -/
def dz (h : 2 ^ s ≤ 4 * k) (z : Fin (2 ^ s)) : Fin 4 := (finProdFinEquiv.symm (Fin.castLE h z)).1
def pz (h : 2 ^ s ≤ 4 * k) (z : Fin (2 ^ s)) : Fin k := (finProdFinEquiv.symm (Fin.castLE h z)).2

theorem hyperEmb_eq (h : 2 ^ s ≤ 4 * k) (y : Fin u → Fin (2 ^ s)) :
    hyperEmb h y = (blk (fun i => dz h (y i)), fun i => pz h (y i)) := rfl

theorem dz_pz_inj (h : 2 ^ s ≤ 4 * k) {z z' : Fin (2 ^ s)} (h1 : dz h z = dz h z')
    (h2 : pz h z = pz h z') : z = z' := by
  have : finProdFinEquiv.symm (Fin.castLE h z) = finProdFinEquiv.symm (Fin.castLE h z') :=
    Prod.ext h1 h2
  have := finProdFinEquiv.symm.injective this
  exact Fin.castLE_injective h this

/-- bit `β` of `z` -/
def bitOf (z : Fin (2 ^ s)) (β : Fin s) : Fin 2 := finFunctionFinEquiv.symm z β

/-- `z` with bit `β` set to `1` -/
def zplus (β : Fin s) (z : Fin (2 ^ s)) : Fin (2 ^ s) :=
  finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm z) β 1)

theorem bitOf_zplus (β : Fin s) (z : Fin (2 ^ s)) : bitOf (zplus β z) β = 1 := by
  simp [bitOf, zplus]

theorem zplus_inj (β : Fin s) {z z' : Fin (2 ^ s)} (hz : bitOf z β = 0) (hz' : bitOf z' β = 0)
    (h : zplus β z = zplus β z') : z = z' := by
  have h1 := finFunctionFinEquiv.injective h
  apply finFunctionFinEquiv.symm.injective
  funext β'
  by_cases hb : β' = β
  · subst hb; exact hz.trans hz'.symm
  · have := congrFun h1 β'
    simpa [Function.update_of_ne hb] using this

theorem zplus_ne (β : Fin s) {z z' : Fin (2 ^ s)} (hz' : bitOf z' β = 0) : zplus β z ≠ z' := by
  intro h
  have := bitOf_zplus β z
  rw [h, hz'] at this
  exact absurd this (by decide)

/-! `transPos` -/

theorem transPos_self {n : ℕ} (i : Fin u) (j : Fin n) (κ : {i' // i' ≠ i} → Fin n) :
    transPos i j κ i = j := by simp [transPos]

theorem transPos_ne {n : ℕ} (i : Fin u) (j : Fin n) (κ : {i' // i' ≠ i} → Fin n) (i' : Fin u)
    (hi : i' ≠ i) : transPos i j κ i' = κ ⟨i', hi⟩ := by simp [transPos, hi]

theorem transPos_inj {n : ℕ} (i : Fin u) {j j' : Fin n} {κ κ' : {i' // i' ≠ i} → Fin n}
    (h : transPos i j κ = transPos i j' κ') : j = j' ∧ κ = κ' := by
  refine ⟨?_, ?_⟩
  · have := congrFun h i
    rwa [transPos_self, transPos_self] at this
  · funext i'
    have := congrFun h i'.1
    rwa [transPos_ne i j κ i'.1 i'.2, transPos_ne i j' κ' i'.1 i'.2] at this

theorem transPos_rec {n : ℕ} (i : Fin u) (f : Fin u → Fin n) :
    transPos i (f i) (fun i' => f i'.1) = f := by
  funext i'
  by_cases hi : i' = i
  · subst hi; exact transPos_self _ _ _
  · exact transPos_ne _ _ _ _ hi

end Geometry

/-! ### gadgets -/

section Gadgets

variable {u k s : ℕ}

/-- a gadget: off-`i` block digits, a coordinate value with bit `β` zero, off-`i` positions -/
abbrev Gad (u k s : ℕ) (i : Fin u) (β : Fin s) : Type :=
  ({i' // i' ≠ i} → Fin 4) × {z : Fin (2 ^ s) // bitOf z β = 0} × ({i' // i' ≠ i} → Fin k)

/-- the four slices of a gadget family: indicator, data, partner data, swap ancilla -/
def sl (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (dOff : {i' // i' ≠ i} → Fin 4)
    (z : Fin (2 ^ s)) : Fin 4 → Fin (bbar u) × Fin k :=
  ![(blkA (transPos i (dz h z) dOff), pz h z), (blk (transPos i (dz h z) dOff), pz h z),
    (blk (transPos i (dz h (zplus β z)) dOff), pz h (zplus β z)),
    (blkA (transPos i (dz h (zplus β z)) dOff), pz h (zplus β z))]

/-- the frame of a gadget -/
def frame (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (g : Gad u k s i β) (r : Fin 4) : Lg u k :=
  ((sl h i β g.1 g.2.1.1 r).1, transPos i (sl h i β g.1 g.2.1.1 r).2 g.2.2)

theorem pos_inj_blk (i : Fin u) {d d' : Fin u → Fin 4} {j j' : Fin k}
    {κ κ' : {i' // i' ≠ i} → Fin k}
    (hh : ((blk d, transPos i j κ) : Lg u k) = (blk d', transPos i j' κ')) :
    d = d' ∧ j = j' ∧ κ = κ' := by
  have h1 := blk_inj (congrArg Prod.fst hh)
  have h2 := transPos_inj i (congrArg Prod.snd hh)
  exact ⟨h1, h2.1, h2.2⟩

theorem pos_inj_blkA (i : Fin u) {d d' : Fin u → Fin 4} {j j' : Fin k}
    {κ κ' : {i' // i' ≠ i} → Fin k}
    (hh : ((blkA d, transPos i j κ) : Lg u k) = (blkA d', transPos i j' κ')) :
    d = d' ∧ j = j' ∧ κ = κ' := by
  have h1 := blkA_inj (congrArg Prod.fst hh)
  have h2 := transPos_inj i (congrArg Prod.snd hh)
  exact ⟨h1, h2.1, h2.2⟩

theorem frame_inj (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) {g g' : Gad u k s i β}
    {r r' : Fin 4} (hh : frame h i β g r = frame h i β g' r') : g = g' ∧ r = r' := by
  obtain ⟨dOff, ⟨z, hz⟩, κ⟩ := g
  obtain ⟨dOff', ⟨z', hz'⟩, κ'⟩ := g'
  have key : ∀ {w w' : Fin (2 ^ s)}, transPos i (dz h w) dOff = transPos i (dz h w') dOff' →
      pz h w = pz h w' → w = w' ∧ dOff = dOff' := by
    intro w w' h1 h2
    have := transPos_inj i h1
    exact ⟨dz_pz_inj h this.1 h2, this.2⟩
  have fin : z = z' → dOff = dOff' → κ = κ' →
      ((dOff, ⟨z, hz⟩, κ) : Gad u k s i β) = (dOff', ⟨z', hz'⟩, κ') := by
    rintro rfl rfl rfl; rfl
  fin_cases r <;> fin_cases r' <;> simp only [frame, sl] at hh <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.cons_val_succ] at hh
  all_goals first
    | (exact absurd (congrArg Prod.fst hh) (blk_ne_blkA _ _))
    | (exact absurd (congrArg Prod.fst hh).symm (blk_ne_blkA _ _))
    | skip
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blkA i hh
    obtain ⟨h4, h5⟩ := key h1 h2
    exact ⟨fin h4 h5 h3, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blkA i hh
    obtain ⟨h4, -⟩ := key h1 h2
    exact absurd h4 (zplus_ne β hz).symm
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blk i hh
    obtain ⟨h4, h5⟩ := key h1 h2
    exact ⟨fin h4 h5 h3, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blk i hh
    obtain ⟨h4, -⟩ := key h1 h2
    exact absurd h4 (zplus_ne β hz).symm
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blk i hh
    obtain ⟨h4, -⟩ := key h1 h2
    exact absurd h4 (zplus_ne β hz')
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blk i hh
    obtain ⟨h4, h5⟩ := key h1 h2
    exact ⟨fin (zplus_inj β hz hz' h4) h5 h3, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blkA i hh
    obtain ⟨h4, -⟩ := key h1 h2
    exact absurd h4 (zplus_ne β hz')
  · obtain ⟨h1, h2, h3⟩ := pos_inj_blkA i hh
    obtain ⟨h4, h5⟩ := key h1 h2
    exact ⟨fin (zplus_inj β hz hz' h4) h5 h3, rfl⟩

end Gadgets

/-! ### CCX layers over all gadgets -/

section CCXLayers

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s)

/-- the gate embedding of a gadget for the roles `ro` (controls `ro 0`, `ro 1`, target `ro 2`) -/
def femb (g : Gad u k s i β) (ro : Fin 3 ↪ Fin 4) : Fin 3 ↪ Lg u k :=
  ⟨fun t => frame h i β g (ro t), fun _ _ ht => ro.injective (frame_inj h i β ht).2⟩

/-- the embeddings of one CCX layer -/
noncomputable def ccxEmbs (ro : Fin 3 ↪ Fin 4) : List (Fin 3 ↪ Lg u k) :=
  (Finset.univ : Finset (Gad u k s i β)).toList.map (fun g => femb h i β g ro)

theorem ccxEmbs_pairwise (ro : Fin 3 ↪ Fin 4) :
    (ccxEmbs h i β ro).Pairwise (fun e e' => ∀ r r', e r ≠ e' r') := by
  unfold ccxEmbs
  rw [List.pairwise_map]
  refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) ?_
  intro g _ g' _ hne r r' hh
  exact hne (frame_inj h i β hh).1

theorem mem_ccxEmbs (ro : Fin 3 ↪ Fin 4) (e : Fin 3 ↪ Lg u k) :
    e ∈ ccxEmbs h i β ro ↔ ∃ g, e = femb h i β g ro := by
  simp [ccxEmbs, eq_comm]

/-- one CCX layer, pointwise on frames -/
theorem layer_frame (a : F) (ro : Fin 3 ↪ Fin 4) (y : Lg u k → F) (g : Gad u k s i β)
    (r : Fin 4) :
    lmap gmap (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)) y
      (frame h i β g r) =
      if r = ro 2 then a * y (frame h i β g (ro 0)) * y (frame h i β g (ro 1)) +
        y (frame h i β g r) else y (frame h i β g r) := by
  have hl := lmap_ccx (M := Empty) a (ccxEmbs h i β ro) (ccxEmbs_pairwise h i β ro) y
  split_ifs with hr
  · subst hr
    exact hl.1 (femb h i β g ro) ((mem_ccxEmbs h i β ro _).2 ⟨g, rfl⟩)
  · refine hl.2 _ (fun e he hh => ?_)
    obtain ⟨g', rfl⟩ := (mem_ccxEmbs h i β ro e).1 he
    exact hr (frame_inj h i β hh).2.symm

theorem layer_off (a : F) (ro : Fin 3 ↪ Fin 4) (y : Lg u k → F) (v : Lg u k)
    (hv : ∀ g r, frame h i β g r ≠ v) :
    lmap gmap (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)) y v = y v := by
  have hl := lmap_ccx (M := Empty) a (ccxEmbs h i β ro) (ccxEmbs_pairwise h i β ro) y
  refine hl.2 _ (fun e he hh => ?_)
  obtain ⟨g', rfl⟩ := (mem_ccxEmbs h i β ro e).1 he
  exact hv g' _ hh

/-- the six role assignments of the controlled swap -/
def ro1 : Fin 3 ↪ Fin 4 := ⟨![0, 1, 3], by decide⟩
def ro2 : Fin 3 ↪ Fin 4 := ⟨![0, 3, 1], by decide⟩
def ro3 : Fin 3 ↪ Fin 4 := ⟨![0, 2, 1], by decide⟩
def ro4 : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
def ro5 : Fin 3 ↪ Fin 4 := ⟨![0, 3, 2], by decide⟩
def ro6 : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩

theorem ro1_0 : ro1 0 = 0 := rfl
theorem ro1_1 : ro1 1 = 1 := rfl
theorem ro1_2 : ro1 2 = 3 := rfl
theorem ro2_0 : ro2 0 = 0 := rfl
theorem ro2_1 : ro2 1 = 3 := rfl
theorem ro2_2 : ro2 2 = 1 := rfl
theorem ro3_0 : ro3 0 = 0 := rfl
theorem ro3_1 : ro3 1 = 2 := rfl
theorem ro3_2 : ro3 2 = 1 := rfl
theorem ro4_0 : ro4 0 = 0 := rfl
theorem ro4_1 : ro4 1 = 1 := rfl
theorem ro4_2 : ro4 2 = 2 := rfl
theorem ro5_0 : ro5 0 = 0 := rfl
theorem ro5_1 : ro5 1 = 3 := rfl
theorem ro5_2 : ro5 2 = 2 := rfl
theorem ro6_0 : ro6 0 = 0 := rfl
theorem ro6_1 : ro6 1 = 2 := rfl
theorem ro6_2 : ro6 2 = 3 := rfl

/-- the map of CCX layer `n` (`n = 1, …, 6`) -/
noncomputable def Lc (a : F) (ro : Fin 3 ↪ Fin 4) (y : Lg u k → F) : Lg u k → F :=
  lmap gmap (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)) y

theorem six_layers (y : Lg u k → F) (hy3 : ∀ g, y (frame h i β g 3) = 0)
    (hy0 : ∀ g, y (frame h i β g 0) = 0 ∨ y (frame h i β g 0) = 1) :
    let w := Lc h i β (-1) ro6 (Lc h i β 1 ro5 (Lc h i β (-1) ro4 (Lc h i β 1 ro3
      (Lc h i β (-1) ro2 (Lc h i β 1 ro1 y)))))
    (∀ g, w (frame h i β g 0) = y (frame h i β g 0) ∧
      w (frame h i β g 1) = (1 - y (frame h i β g 0)) * y (frame h i β g 1) +
        y (frame h i β g 0) * y (frame h i β g 2) ∧
      w (frame h i β g 2) = (1 - y (frame h i β g 0)) * y (frame h i β g 2) +
        y (frame h i β g 0) * y (frame h i β g 1) ∧
      w (frame h i β g 3) = 0) ∧
    (∀ v, (∀ g r, frame h i β g r ≠ v) → w v = y v) := by
  intro w
  constructor
  · intro g
    simp only [w, Lc, layer_frame, ro1_0, ro1_1, ro1_2, ro2_0, ro2_1, ro2_2, ro3_0, ro3_1, ro3_2,
      ro4_0, ro4_1, ro4_2, ro5_0, ro5_1, ro5_2, ro6_0, ro6_1, ro6_2]
    simp (config := { decide := true }) only [if_true, if_false]
    rw [hy3 g]
    rcases hy0 g with hc | hc <;> rw [hc] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  · intro v hv
    simp only [w, Lc]
    rw [layer_off h i β _ _ _ v hv, layer_off h i β _ _ _ v hv, layer_off h i β _ _ _ v hv,
      layer_off h i β _ _ _ v hv, layer_off h i β _ _ _ v hv, layer_off h i β _ _ _ v hv]

end CCXLayers

/-! ### the initialization and indicator layers -/

section InitX

variable {u k s : ℕ}

/-- all ancilla qudits, listed slice by slice along direction `i0` -/
noncomputable def ancList (i0 : Fin u) : List (Lg u k) :=
  ((Finset.univ.filter (fun σ : Fin (bbar u) × Fin k => 4 ^ u ≤ σ.1.val)) ×ˢ
    (Finset.univ : Finset ({i' // i' ≠ i0} → Fin k))).toList.map
    (fun p => (p.1.1, transPos i0 p.1.2 p.2))

theorem mem_ancList (i0 : Fin u) (w : Lg u k) : w ∈ ancList i0 ↔ 4 ^ u ≤ w.1.val := by
  simp only [ancList, List.mem_map, Finset.mem_toList, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨⟨⟨b, j⟩, κ⟩, hb, rfl⟩
    exact hb
  · intro hw
    refine ⟨((w.1, w.2 i0), fun i' => w.2 i'.1), hw, ?_⟩
    simp only
    rw [transPos_rec]

theorem ancList_nodup (i0 : Fin u) : (ancList (k := k) i0).Nodup := by
  unfold ancList
  refine (Finset.nodup_toList _).map_on ?_
  rintro ⟨⟨b, j⟩, κ⟩ _ ⟨⟨b', j'⟩, κ'⟩ _ hh
  simp only [Prod.mk.injEq] at hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨h3, h4⟩ := transPos_inj i0 h2
  subst h1; subst h3; subst h4; rfl

/-- the ancilla qudit attached to the hypercube point `y` -/
def xposH (h : 2 ^ s ≤ 4 * k) (y : Fin u → Fin (2 ^ s)) : Lg u k :=
  (blkA (fun i => dz h (y i)), fun i => pz h (y i))

theorem xposH_inj (h : 2 ^ s ≤ 4 * k) {y y' : Fin u → Fin (2 ^ s)} (hh : xposH h y = xposH h y') :
    y = y' := by
  have h1 := blkA_inj (congrArg Prod.fst hh)
  have h2 := congrArg Prod.snd hh
  funext i
  exact dz_pz_inj h (congrFun h1 i) (congrFun h2 i)

theorem xposH_anc (h : 2 ^ s ≤ 4 * k) (y : Fin u → Fin (2 ^ s)) : 4 ^ u ≤ (xposH h y).1.val :=
  blkA_ge _

/-- the gadget of a hypercube point whose coordinate `i` has bit `β` zero -/
def gad (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (y : Fin u → Fin (2 ^ s))
    (hy : bitOf (y i) β = 0) : Gad u k s i β :=
  (fun i' => dz h (y i'.1), ⟨y i, hy⟩, fun i' => pz h (y i'.1))

/-- the partner of a hypercube point: bit `β` of coordinate `i` set -/
def yplus (i : Fin u) (β : Fin s) (y : Fin u → Fin (2 ^ s)) : Fin u → Fin (2 ^ s) :=
  Function.update y i (zplus β (y i))

theorem frame_gad_0 (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (y : Fin u → Fin (2 ^ s))
    (hy : bitOf (y i) β = 0) : frame h i β (gad h i β y hy) 0 = xposH h y := by
  simp only [frame, sl, gad, xposH, Matrix.cons_val_zero]
  rw [transPos_rec i (fun i => dz h (y i)), transPos_rec i (fun i => pz h (y i))]

theorem frame_gad_1 (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (y : Fin u → Fin (2 ^ s))
    (hy : bitOf (y i) β = 0) : frame h i β (gad h i β y hy) 1 = hyperEmb h y := by
  simp only [frame, sl, gad, Matrix.cons_val_one, Matrix.cons_val_zero, hyperEmb_eq]
  rw [transPos_rec i (fun i => dz h (y i)), transPos_rec i (fun i => pz h (y i))]

theorem frame_gad_2 (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s) (y : Fin u → Fin (2 ^ s))
    (hy : bitOf (y i) β = 0) : frame h i β (gad h i β y hy) 2 = hyperEmb h (yplus i β y) := by
  simp only [frame, sl, gad, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, hyperEmb_eq, yplus]
  have e1 : transPos i (dz h (zplus β (y i))) (fun i' : {i' // i' ≠ i} => dz h (y i'.1)) =
      fun i'' => dz h (Function.update y i (zplus β (y i)) i'') := by
    rw [← transPos_rec i (fun i'' => dz h (Function.update y i (zplus β (y i)) i''))]
    congr 1
    · simp
    · funext i'; simp [Function.update_of_ne i'.2]
  have e2 : transPos i (pz h (zplus β (y i))) (fun i' : {i' // i' ≠ i} => pz h (y i'.1)) =
      fun i'' => pz h (Function.update y i (zplus β (y i)) i'') := by
    rw [← transPos_rec i (fun i'' => pz h (Function.update y i (zplus β (y i)) i''))]
    congr 1
    · simp
    · funext i'; simp [Function.update_of_ne i'.2]
  rw [e1, e2]

end InitX

/-! ### semantics of one macro step -/

section MacroSem

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s)

/-- the classical map of one macro step (init, indicators, six CCX layers) -/
noncomputable def Mmap (i0 : Fin u) (xs : List (Fin u → Fin (2 ^ s))) (x : Lg u k → F) :
    Lg u k → F :=
  Lc h i β (-1) ro6 (Lc h i β 1 ro5 (Lc h i β (-1) ro4 (Lc h i β 1 ro3 (Lc h i β (-1) ro2
    (Lc h i β 1 ro1
      (lmap gmap ((((xs.map (xposH h)).map (Gate.pauliX 1)) : List (Gate F (Lg u k) Empty)))
        (lmap gmap (((ancList i0).map (Gate.init false)) : List (Gate F (Lg u k) Empty)) x)))))))

theorem macro_spec (i0 : Fin u) (xs : List (Fin u → Fin (2 ^ s))) (hnd : xs.Nodup)
    (hxs : ∀ y ∈ xs, bitOf (y i) β = 0) (x : Lg u k → F) :
    (∀ (y : Fin u → Fin (2 ^ s)) (hy : bitOf (y i) β = 0),
      (y ∈ xs → Mmap h i β i0 xs x (hyperEmb h y) = x (hyperEmb h (yplus i β y)) ∧
        Mmap h i β i0 xs x (hyperEmb h (yplus i β y)) = x (hyperEmb h y)) ∧
      (y ∉ xs → Mmap h i β i0 xs x (hyperEmb h y) = x (hyperEmb h y) ∧
        Mmap h i β i0 xs x (hyperEmb h (yplus i β y)) = x (hyperEmb h (yplus i β y)))) ∧
    (∀ v : Lg u k, v.1.val < 4 ^ u → v ∉ Set.range (hyperEmb h) → Mmap h i β i0 xs x v = x v) ∧
    (∀ v : Lg u k, 4 ^ u ≤ v.1.val →
      (v ∈ xs.map (xposH h) → Mmap h i β i0 xs x v = 1) ∧
      (v ∉ xs.map (xposH h) → Mmap h i β i0 xs x v = 0)) := by
  set z0 := lmap gmap (((ancList i0).map (Gate.init false)) : List (Gate F (Lg u k) Empty)) x
    with hz0
  set z1 := lmap gmap ((((xs.map (xposH h)).map (Gate.pauliX 1)) : List (Gate F (Lg u k) Empty)))
    z0 with hz1
  have hX_nd : (xs.map (xposH h)).Nodup := hnd.map (fun _ _ hh => xposH_inj h hh)
  have hXanc : ∀ v, v ∈ xs.map (xposH h) → 4 ^ u ≤ v.1.val := by
    intro v hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hv
    exact xposH_anc h y
  have hdata : ∀ v : Lg u k, v.1.val < 4 ^ u → z1 v = x v := by
    intro v hv
    rw [hz1, lmap_X _ hX_nd, hz0, lmap_init, if_neg (fun h' => by
        have := (mem_ancList (k := k) i0 v).1 h'; omega),
      if_neg (fun h' => by have := hXanc v h'; omega), add_zero]
  have hanc1 : ∀ v : Lg u k, v ∈ xs.map (xposH h) → z1 v = 1 := by
    intro v hv
    rw [hz1, lmap_X _ hX_nd, hz0, lmap_init, if_pos ((mem_ancList (k := k) i0 v).2 (hXanc v hv)),
      if_pos hv, zero_add]
  have hanc0 : ∀ v : Lg u k, 4 ^ u ≤ v.1.val → v ∉ xs.map (xposH h) → z1 v = 0 := by
    intro v hv hv'
    rw [hz1, lmap_X _ hX_nd, hz0, lmap_init, if_pos ((mem_ancList (k := k) i0 v).2 hv),
      if_neg hv', add_zero]
  have hfr0 : ∀ g : Gad u k s i β, 4 ^ u ≤ (frame h i β g 0).1.val := fun g => blkA_ge _
  have hfr3 : ∀ g : Gad u k s i β, 4 ^ u ≤ (frame h i β g 3).1.val := fun g => blkA_ge _
  have hfr1 : ∀ g : Gad u k s i β, (frame h i β g 1).1.val < 4 ^ u := fun g => blk_lt _
  have hfr2 : ∀ g : Gad u k s i β, (frame h i β g 2).1.val < 4 ^ u := fun g => blk_lt _
  have hmemX : ∀ g : Gad u k s i β, ∀ r, frame h i β g r ∈ xs.map (xposH h) →
      r = 0 ∧ ∃ y, ∃ hy : y ∈ xs, g = gad h i β y (hxs y hy) := by
    intro g r hr
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hr
    rw [← frame_gad_0 h i β y (hxs y hy)] at hyx
    obtain ⟨h1, h2⟩ := frame_inj h i β hyx
    exact ⟨h2.symm, y, hy, h1.symm⟩
  have hy3 : ∀ g, z1 (frame h i β g 3) = 0 := by
    intro g
    refine hanc0 _ (hfr3 g) (fun hm => ?_)
    exact absurd (hmemX g 3 hm).1 (by decide)
  have hy0 : ∀ g, z1 (frame h i β g 0) = 0 ∨ z1 (frame h i β g 0) = 1 := by
    intro g
    by_cases hm : frame h i β g 0 ∈ xs.map (xposH h)
    · right; exact hanc1 _ hm
    · left; exact hanc0 _ (hfr0 g) hm
  obtain ⟨hS1, hS2⟩ := six_layers h i β z1 hy3 hy0
  have hM : ∀ v, Mmap h i β i0 xs x v = Lc h i β (-1) ro6 (Lc h i β 1 ro5 (Lc h i β (-1) ro4
      (Lc h i β 1 ro3 (Lc h i β (-1) ro2 (Lc h i β 1 ro1 z1))))) v := fun v => rfl
  refine ⟨fun y hy => ?_, fun v hv1 hv2 => ?_, fun v hv => ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := hS1 (gad h i β y hy)
    rw [frame_gad_1, frame_gad_2] at h1 h2
    have hd1 : z1 (hyperEmb h y) = x (hyperEmb h y) :=
      hdata _ (by rw [← frame_gad_1 h i β y hy]; exact hfr1 _)
    have hd2 : z1 (hyperEmb h (yplus i β y)) = x (hyperEmb h (yplus i β y)) :=
      hdata _ (by rw [← frame_gad_2 h i β y hy]; exact hfr2 _)
    constructor
    · intro hyx
      have hc : z1 (frame h i β (gad h i β y hy) 0) = 1 := by
        rw [frame_gad_0]; exact hanc1 _ (List.mem_map_of_mem hyx)
      rw [hM, hM, h1, h2, hc, hd1, hd2]
      constructor <;> ring
    · intro hyx
      have hc : z1 (frame h i β (gad h i β y hy) 0) = 0 := by
        rw [frame_gad_0]
        refine hanc0 _ (xposH_anc h y) (fun hm => hyx ?_)
        obtain ⟨y', hy', hh⟩ := List.mem_map.1 hm
        rwa [xposH_inj h hh] at hy'
      rw [hM, hM, h1, h2, hc, hd1, hd2]
      constructor <;> ring
  · rw [hM]
    by_cases hfr : ∀ g r, frame h i β g r ≠ v
    · rw [hS2 v hfr, hdata v hv1]
    · push Not at hfr
      obtain ⟨g, r, rfl⟩ := hfr
      obtain ⟨h0, h1, h2, h3⟩ := hS1 g
      have hc0 : z1 (frame h i β g 0) = 0 := by
        refine hanc0 _ (hfr0 g) (fun hm => ?_)
        obtain ⟨-, y, hy, rfl⟩ := hmemX g 0 hm
        apply hv2
        fin_cases r
        · exact absurd hv1 (by have := hfr0 (gad h i β y (hxs y hy)); simp at this ⊢; omega)
        · exact ⟨y, (frame_gad_1 h i β y _).symm⟩
        · exact ⟨yplus i β y, (frame_gad_2 h i β y _).symm⟩
        · exact absurd hv1 (by have := hfr3 (gad h i β y (hxs y hy)); simp at this ⊢; omega)
      fin_cases r
      · exact absurd hv1 (by have := hfr0 g; simp at this ⊢; omega)
      · simp only [Fin.mk_one] at h1 ⊢
        rw [h1, hc0, hdata _ (hfr1 g)]; ring
      · simp only [Fin.reduceFinMk] at h2 ⊢
        rw [h2, hc0, hdata _ (hfr2 g)]; ring
      · exact absurd hv1 (by have := hfr3 g; simp at this ⊢; omega)
  · have key : Mmap h i β i0 xs x v = z1 v := by
      rw [hM]
      by_cases hfr : ∀ g r, frame h i β g r ≠ v
      · rw [hS2 v hfr]
      · push Not at hfr
        obtain ⟨g, r, rfl⟩ := hfr
        obtain ⟨h0, h1, h2, h3⟩ := hS1 g
        fin_cases r
        · simp only [Fin.zero_eta] at h0 ⊢
          exact h0
        · exact absurd hv (by have := hfr1 g; simp at this ⊢; omega)
        · exact absurd hv (by have := hfr2 g; simp at this ⊢; omega)
        · simp only [Fin.reduceFinMk] at h3 ⊢
          rw [h3, hy3 g]
    rw [key]
    exact ⟨fun hm => hanc1 v hm, fun hm => hanc0 v hv hm⟩

end MacroSem

/-! ### time blocks -/

theorem lcomp_append {N ι : Type} [Fintype N] [DecidableEq N] (O : ι → SupOp F N N) :
    ∀ l₁ l₂ : List ι, lcomp O (l₁ ++ l₂) = lcomp O l₂ ∘ₗ lcomp O l₁
  | [], l₂ => by simp [lcomp]
  | i :: l₁, l₂ => by
    simp only [List.cons_append, lcomp]
    rw [lcomp_append O l₁ l₂, LinearMap.comp_assoc]

theorem lcomp_map {N ι κ : Type} [Fintype N] [DecidableEq N] (O : ι → SupOp F N N) (f : κ → ι) :
    ∀ l : List κ, lcomp O (l.map f) = lcomp (O ∘ f) l
  | [] => rfl
  | i :: l => by simp only [List.map_cons, lcomp]; rw [lcomp_map O f l]; rfl

theorem lcomp_blocks {N : Type} [Fintype N] [DecidableEq N] (S : ℕ → ℕ → SupOp F N N) :
    ∀ m : ℕ, lcomp (fun t : Fin (8 * m) => S (t.val / 8) (t.val % 8)) (List.finRange (8 * m)) =
      lcomp (fun j : Fin m => lcomp (fun r : Fin 8 => S j.val r.val) (List.finRange 8))
        (List.finRange m)
  | 0 => by simp [lcomp]
  | m + 1 => by
    have e1 : List.finRange (8 * (m + 1)) =
        (List.finRange (8 * m)).map (Fin.castAdd 8) ++ (List.finRange 8).map (Fin.natAdd (8 * m)) :=
      finRange_add (8 * m) 8
    rw [e1, lcomp_append, lcomp_map, lcomp_map]
    rw [List.finRange_succ_last (n := m), lcomp_append, lcomp_map]
    have ih := lcomp_blocks S m
    have e2 : ((fun t : Fin (8 * (m + 1)) => S (t.val / 8) (t.val % 8)) ∘ Fin.castAdd 8) =
        fun t : Fin (8 * m) => S (t.val / 8) (t.val % 8) := by
      funext t; simp
    have e3 : ((fun t : Fin (8 * (m + 1)) => S (t.val / 8) (t.val % 8)) ∘ Fin.natAdd (8 * m)) =
        fun r : Fin 8 => S m r.val := by
      funext r
      simp only [Function.comp_apply, Fin.val_natAdd]
      congr 1
      · omega
      · omega
    rw [e2, e3, ih]
    simp only [lcomp, LinearMap.id_comp]
    rfl

/-! ### the layers of a macro step: gate set, disjointness, transversal structure -/

section LayerProps

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s)

theorem ccx_props (a : F) (ro : Fin 3 ↪ Fin 4) :
    (∀ g ∈ (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)),
      IsInitZXCCX g) ∧
    (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)).Pairwise
      (fun g g' => Disjoint g.qudits g'.qudits) ∧
    IsTransversalLayer (((ccxEmbs h i β ro).map (Gate.ccx a)) : List (Gate F (Lg u k) Empty)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hg
    trivial
  · rw [List.pairwise_map]
    refine (ccxEmbs_pairwise h i β ro).imp ?_
    intro e e' he
    simp only [Gate.qudits]
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨r', -, hr'⟩ := Finset.mem_map.1 hv'
    exact he r r' hr'.symm
  · refine List.Nodup.map (fun e e' hh => ?_) ?_
    · cases hh; rfl
    · unfold ccxEmbs
      refine (Finset.nodup_toList _).map (fun g g' hh => ?_)
      have := congrArg (fun e : Fin 3 ↪ Lg u k => e 0) hh
      exact (frame_inj h i β this).1
  · right; right; right; right; right; left
    refine ⟨a, i, Finset.univ.image (fun p : ({i' // i' ≠ i} → Fin 4) ×
      {z : Fin (2 ^ s) // bitOf z β = 0} => fun t => sl h i β p.1 p.2.1 (ro t)), ?_⟩
    intro g
    constructor
    · intro hg
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
      obtain ⟨gd, rfl⟩ := (mem_ccxEmbs h i β ro e).1 he
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (gd.1, gd.2.1)), gd.2.2,
        femb h i β gd ro, fun r => rfl, rfl⟩
    · rintro ⟨sv, hs, κ, e, he, rfl⟩
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
      have he' : e = femb h i β (p.1, p.2, κ) ro :=
        Function.Embedding.ext (fun r => by rw [he r]; rfl)
      subst he'
      exact List.mem_map.2 ⟨_, (mem_ccxEmbs h i β ro _).2 ⟨_, rfl⟩, rfl⟩

theorem init_props (i0 : Fin u) :
    (∀ g ∈ (((ancList (k := k) i0).map (Gate.init false)) : List (Gate F (Lg u k) Empty)),
      IsInitZXCCX g) ∧
    (((ancList (k := k) i0).map (Gate.init false)) : List (Gate F (Lg u k) Empty)).Pairwise
      (fun g g' => Disjoint g.qudits g'.qudits) ∧
    IsTransversalLayer (((ancList (k := k) i0).map (Gate.init false)) :
      List (Gate F (Lg u k) Empty)) := by
  have hnd := ancList_nodup (k := k) i0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg
    trivial
  · rw [List.pairwise_map]
    refine hnd.imp (fun hne => ?_)
    simp only [Gate.qudits, Finset.disjoint_singleton]
    exact hne
  · exact hnd.map (fun v v' hh => by cases hh; rfl)
  · right; right; right; left
    refine ⟨false, i0, Finset.univ.filter (fun σ : Fin (bbar u) × Fin k => 4 ^ u ≤ σ.1.val), ?_⟩
    intro g
    constructor
    · intro hg
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
      have hv' := (mem_ancList i0 v).1 hv
      refine ⟨(v.1, v.2 i0), by simpa using hv', fun i' => v.2 i'.1, ?_⟩
      simp only
      rw [transPos_rec]
    · rintro ⟨σ, hσ, κ, rfl⟩
      refine List.mem_map.2 ⟨_, (mem_ancList i0 _).2 ?_, rfl⟩
      simpa using hσ

theorem X_props (xs : List (Fin u → Fin (2 ^ s))) (hnd : xs.Nodup) :
    (∀ g ∈ (((xs.map (xposH h)).map (Gate.pauliX 1)) : List (Gate F (Lg u k) Empty)),
      IsInitZXCCX g) ∧
    (((xs.map (xposH h)).map (Gate.pauliX 1)) : List (Gate F (Lg u k) Empty)).Pairwise
      (fun g g' => Disjoint g.qudits g'.qudits) ∧
    IsTransversalLayer (((xs.map (xposH h)).map (Gate.pauliX 1)) :
      List (Gate F (Lg u k) Empty)) := by
  have hnd' : (xs.map (xposH h)).Nodup := hnd.map (fun _ _ hh => xposH_inj h hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg
    trivial
  · rw [List.pairwise_map]
    refine hnd'.imp (fun hne => ?_)
    simp only [Gate.qudits, Finset.disjoint_singleton]
    exact hne
  · exact hnd'.map (fun v v' hh => by cases hh; rfl)
  · left
    intro g hg
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg
    exact ⟨1, v, rfl⟩

end LayerProps

/-! ### one macro step as a superoperator -/

section MacroCl

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k) (i : Fin u) (β : Fin s)

/-- the eight time steps of one macro step -/
noncomputable def subL (i0 : Fin u) (xs : List (Fin u → Fin (2 ^ s))) :
    Fin 8 → List (Gate F (Lg u k) Empty) :=
  ![(ancList i0).map (Gate.init false), (xs.map (xposH h)).map (Gate.pauliX 1),
    (ccxEmbs h i β ro1).map (Gate.ccx 1), (ccxEmbs h i β ro2).map (Gate.ccx (-1)),
    (ccxEmbs h i β ro3).map (Gate.ccx 1), (ccxEmbs h i β ro4).map (Gate.ccx (-1)),
    (ccxEmbs h i β ro5).map (Gate.ccx 1), (ccxEmbs h i β ro6).map (Gate.ccx (-1))]

theorem subL_props (i0 : Fin u) (xs : List (Fin u → Fin (2 ^ s))) (hnd : xs.Nodup) (r : Fin 8) :
    (∀ g ∈ subL (F := F) h i β i0 xs r, IsInitZXCCX g) ∧
    (subL (F := F) h i β i0 xs r).Pairwise (fun g g' => Disjoint g.qudits g'.qudits) ∧
    IsTransversalLayer (subL (F := F) h i β i0 xs r) := by
  fin_cases r
  · exact init_props i0
  · exact X_props h xs hnd
  · exact ccx_props h i β 1 ro1
  · exact ccx_props h i β (-1) ro2
  · exact ccx_props h i β 1 ro3
  · exact ccx_props h i β (-1) ro4
  · exact ccx_props h i β 1 ro5
  · exact ccx_props h i β (-1) ro6

theorem macro_cl (i0 : Fin u) (xs : List (Fin u → Fin (2 ^ s))) (hnd : xs.Nodup) (ζ : Empty → ℂ) :
    IsCl (lcomp (fun r : Fin 8 => layerSup (subL (F := F) h i β i0 xs r) ζ) (List.finRange 8))
      (Mmap h i β i0 xs) (fun x x' => ∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v) := by
  have hcl : ∀ r ∈ List.finRange 8, IsCl (layerSup (subL (F := F) h i β i0 xs r) ζ)
      (lmap gmap (subL (F := F) h i β i0 xs r)) (lcond gmap gcond (subL (F := F) h i β i0 xs r)) :=
    fun r _ => cl_layer ζ gmap gcond _ (fun g hg => cl_gate ζ g ((subL_props h i β i0 xs hnd r).1 g hg))
  have H := cl_lcomp _ _ _ _ hcl
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  refine IsCl.congr H (fun x => ?_) (fun x x' => ?_)
  · rw [hfr]; rfl
  · rw [hfr]
    simp only [tcond]
    have ht : ∀ (r : Fin 8), r ≠ 0 → ∀ y y', lcond gmap gcond (subL (F := F) h i β i0 xs r) y y' := by
      intro r hr y y'
      refine lcond_true _ (fun g hg z z' => ?_) y y'
      have := (subL_props h i β i0 xs hnd r).1 g hg
      fin_cases r
      · exact absurd rfl hr
      all_goals
        simp only [subL] at hg
        first
          | (obtain ⟨e, _, rfl⟩ := List.mem_map.1 hg; trivial)
    have e0 : lcond gmap gcond (subL (F := F) h i β i0 xs 0) x x' ↔
        ∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v := by
      show lcond gmap gcond (((ancList i0).map (Gate.init false)) : List (Gate F (Lg u k) Empty)) x x' ↔ _
      rw [lcond_init]
      exact ⟨fun hh v hv => hh v ((mem_ancList i0 v).2 hv), fun hh v hv => hh v ((mem_ancList i0 v).1 hv)⟩
    rw [e0]
    constructor
    · intro hh; exact hh.1
    · intro hh
      exact ⟨hh, ht 1 (by decide) _ _, ht 2 (by decide) _ _, ht 3 (by decide) _ _,
        ht 4 (by decide) _ _, ht 5 (by decide) _ _, ht 6 (by decide) _ _, ht 7 (by decide) _ _,
        trivial⟩

end MacroCl

/-! ### bits of the hypercube -/

section Bits

variable {u s : ℕ}

/-- the hypercube `[2^s]^u` as bit strings `[2]^{u s}` -/
def bitEq : (Fin u → Fin (2 ^ s)) ≃ (Fin (u * s) → Fin 2) :=
  (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv.symm).trans
    ((Equiv.curry (Fin u) (Fin s) (Fin 2)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))

theorem bitEq_apply (y : Fin u → Fin (2 ^ s)) (i' : Fin (u * s)) :
    bitEq y i' = finFunctionFinEquiv.symm (y (finProdFinEquiv.symm i').1) (finProdFinEquiv.symm i').2 :=
  rfl

theorem bitEq_symm_apply (p : Fin (u * s) → Fin 2) (i : Fin u) :
    bitEq.symm p i = finFunctionFinEquiv (fun β => p (finProdFinEquiv (i, β))) := rfl

/-- `z` with bit `β` cleared -/
def zminus (β : Fin s) (z : Fin (2 ^ s)) : Fin (2 ^ s) :=
  finFunctionFinEquiv (Function.update (finFunctionFinEquiv.symm z) β 0)

theorem bitOf_zminus (β : Fin s) (z : Fin (2 ^ s)) : bitOf (zminus β z) β = 0 := by
  simp [bitOf, zminus]

theorem zplus_zminus (β : Fin s) (z : Fin (2 ^ s)) (hz : bitOf z β = 1) :
    zplus β (zminus β z) = z := by
  apply finFunctionFinEquiv.symm.injective
  simp only [zplus, zminus, Equiv.symm_apply_apply]
  funext β'
  by_cases hb : β' = β
  · subst hb; simpa [bitOf] using hz.symm
  · simp [Function.update_of_ne hb]

theorem bit_cases (z : Fin (2 ^ s)) (β : Fin s) : bitOf z β = 0 ∨ bitOf z β = 1 := by
  have := (bitOf z β).2
  rcases Fin.exists_fin_two.1 ⟨bitOf z β, rfl⟩ with h | h
  · left; exact h
  · right; exact h

/-- the pair structure of a swap along one bit coordinate -/
theorem pair_struct (p p' : Fin (u * s) → Fin 2) (i' : Fin (u * s)) (hne : p ≠ p')
    (hp : ∀ i'', i'' ≠ i' → p i'' = p' i'') (h0 : p i' = 0) :
    bitOf (bitEq.symm p (finProdFinEquiv.symm i').1) (finProdFinEquiv.symm i').2 = 0 ∧
    bitEq.symm p' = yplus (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm i').2 (bitEq.symm p) := by
  set i := (finProdFinEquiv.symm i').1 with hi
  set β := (finProdFinEquiv.symm i').2 with hβ
  have hi' : finProdFinEquiv (i, β) = i' := by
    rw [hi, hβ]
    exact finProdFinEquiv.apply_symm_apply i'
  have h1 : p' i' = 1 := by
    have hne' : p i' ≠ p' i' := by
      intro hh
      apply hne
      funext i''
      by_cases h'' : i'' = i'
      · subst h''; exact hh
      · exact hp i'' h''
    rcases Fin.exists_fin_two.1 ⟨p' i', rfl⟩ with h | h
    · exact absurd (h0.trans h.symm) hne'
    · exact h
  constructor
  · simp only [bitOf, bitEq_symm_apply, Equiv.symm_apply_apply, hi']
    exact h0
  · funext j
    by_cases hj : j = i
    · subst hj
      simp only [yplus, Function.update_self, zplus, bitEq_symm_apply, Equiv.symm_apply_apply]
      congr 1
      funext β'
      by_cases hb : β' = β
      · subst hb; rw [Function.update_self, hi', h1]
      · rw [Function.update_of_ne hb]
        apply (hp _ _).symm
        intro hh
        apply hb
        have := congrArg finProdFinEquiv.symm (hh.trans hi'.symm)
        simp at this
        exact this
    · simp only [yplus, Function.update_of_ne hj, bitEq_symm_apply]
      congr 1
      funext β'
      apply (hp _ _).symm
      intro hh
      apply hj
      have := congrArg finProdFinEquiv.symm (hh.trans hi'.symm)
      simp at this
      exact this.1

end Bits

/-! ### transport of swap circuits along `bitEq` -/

section Transport

theorem slmap_transport {S H : Type} [DecidableEq S] [DecidableEq H] (e : H ≃ S) :
    ∀ (ps : List (S × S)) (f : H → F),
      slmap (ps.map (fun p => (e.symm p.1, e.symm p.2))) f = slmap ps (f ∘ e.symm) ∘ e
  | [], f => by funext y; simp [slmap]
  | p :: ps, f => by
    have ih := slmap_transport e ps f
    have hsw : ∀ y, e (Equiv.swap (e.symm p.1) (e.symm p.2) y) = Equiv.swap p.1 p.2 (e y) := by
      intro y
      by_cases h1 : y = e.symm p.1
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : y = e.symm p.2
        · subst h2; simp [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
            (fun h => h1 (by rw [← h]; simp)) (fun h => h2 (by rw [← h]; simp))]
    funext y
    show slmap (ps.map (fun p => (e.symm p.1, e.symm p.2))) f
        (Equiv.swap (e.symm p.1) (e.symm p.2) y) =
      slmap ps (f ∘ e.symm) (Equiv.swap p.1 p.2 (e y))
    rw [ih, Function.comp_apply, hsw]

theorem foldl_slmap_acc {S ι : Type} [DecidableEq S] (L : ι → List (S × S)) :
    ∀ (l : List ι) (acc : (S → F) → (S → F)),
      l.foldl (fun f t => slmap (L t) ∘ f) acc = l.foldl (fun f t => slmap (L t) ∘ f) id ∘ acc
  | [], acc => rfl
  | t :: l, acc => by
    simp only [List.foldl_cons]
    rw [foldl_slmap_acc L l (slmap (L t) ∘ acc), foldl_slmap_acc L l (slmap (L t) ∘ id)]
    rfl

theorem foldl_slmap_transport {S H ι : Type} [DecidableEq S] [DecidableEq H] (e : H ≃ S)
    (L : ι → List (S × S)) :
    ∀ (l : List ι) (f : H → F),
      l.foldl (fun g t => slmap ((L t).map (fun p => (e.symm p.1, e.symm p.2))) ∘ g) id f =
        l.foldl (fun g t => slmap (L t) ∘ g) id (f ∘ e.symm) ∘ e
  | [], f => by
    simp only [List.foldl_nil, id]
    funext y; simp
  | t :: l, f => by
    simp only [List.foldl_cons]
    rw [foldl_slmap_acc _ l, foldl_slmap_acc _ l]
    simp only [Function.comp_apply, Function.comp_id]
    rw [foldl_slmap_transport e L l, slmap_transport e (L t) f]
    rw [show (slmap (L t) (f ∘ ⇑e.symm) ∘ ⇑e) ∘ ⇑e.symm = slmap (L t) (f ∘ ⇑e.symm) from by
      funext y; simp]
    rw [foldl_slmap_acc _ l (slmap (L t))]
    rfl

end Transport

/-! ### one macro step on the hypercube -/

section HyperStep

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k)

/-- the bit-zero side of a swap pair along coordinate `i'` -/
def side0 (i' : Fin (u * s)) (p : (Fin (u * s) → Fin 2) × (Fin (u * s) → Fin 2)) :
    Fin u → Fin (2 ^ s) :=
  if p.1 i' = 0 then bitEq.symm p.1 else bitEq.symm p.2

theorem other_zero {n : ℕ} (p p' : Fin n → Fin 2) (i' : Fin n) (hne : p ≠ p')
    (hp : ∀ i'', i'' ≠ i' → p i'' = p' i'') (h1 : p i' ≠ 0) : p' i' = 0 := by
  have hne' : p i' ≠ p' i' := by
    intro hh; apply hne; funext i''
    by_cases h'' : i'' = i'
    · subst h''; exact hh
    · exact hp i'' h''
  rcases Fin.exists_fin_two.1 ⟨p i', rfl⟩ with ha | ha
  · exact absurd ha h1
  · rcases Fin.exists_fin_two.1 ⟨p' i', rfl⟩ with hb | hb
    · exact hb
    · exact absurd (ha.trans hb.symm) hne'

theorem side0_spec (i' : Fin (u * s)) (p : (Fin (u * s) → Fin 2) × (Fin (u * s) → Fin 2))
    (hne : p.1 ≠ p.2) (hp : ∀ i'', i'' ≠ i' → p.1 i'' = p.2 i'') :
    bitOf (side0 i' p (finProdFinEquiv.symm i').1) (finProdFinEquiv.symm i').2 = 0 ∧
    ((p.1 i' = 0 ∧ side0 i' p = bitEq.symm p.1 ∧
        bitEq.symm p.2 = yplus (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm i').2
          (bitEq.symm p.1)) ∨
     (p.1 i' ≠ 0 ∧ side0 i' p = bitEq.symm p.2 ∧
        bitEq.symm p.1 = yplus (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm i').2
          (bitEq.symm p.2))) := by
  by_cases h0 : p.1 i' = 0
  · have := pair_struct p.1 p.2 i' hne hp h0
    have hs : side0 i' p = bitEq.symm p.1 := by simp [side0, h0]
    rw [hs]
    exact ⟨this.1, Or.inl ⟨h0, rfl, this.2⟩⟩
  · have h0' := other_zero p.1 p.2 i' hne hp h0
    have := pair_struct p.2 p.1 i' (Ne.symm hne) (fun i'' hi => (hp i'' hi).symm) h0'
    have hs : side0 i' p = bitEq.symm p.2 := by simp [side0, h0]
    rw [hs]
    exact ⟨this.1, Or.inr ⟨h0, rfl, this.2⟩⟩

theorem hyper_step (i0 : Fin u) (i' : Fin (u * s))
    (LS : List ((Fin (u * s) → Fin 2) × (Fin (u * s) → Fin 2)))
    (hne : ∀ p ∈ LS, p.1 ≠ p.2)
    (hpw : LS.Pairwise (fun p p' => p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2))
    (hsc : ∀ p ∈ LS, ∀ i'', i'' ≠ i' → p.1 i'' = p.2 i'') :
    (LS.map (side0 i')).Nodup ∧
    (∀ y ∈ LS.map (side0 i'),
      bitOf (y (finProdFinEquiv.symm i').1) (finProdFinEquiv.symm i').2 = 0) ∧
    ∀ x : Lg u k → F,
      (Mmap h (finProdFinEquiv.symm i').1 (finProdFinEquiv.symm i').2 i0 (LS.map (side0 i')) x) ∘
        hyperEmb h =
      slmap (LS.map (fun p => (bitEq.symm p.1, bitEq.symm p.2))) (x ∘ hyperEmb h) := by
  set i := (finProdFinEquiv.symm i').1 with hi
  set β := (finProdFinEquiv.symm i').2 with hβ
  have hmem : ∀ p ∈ LS, ∀ y, y = side0 i' p → y = bitEq.symm p.1 ∨ y = bitEq.symm p.2 := by
    intro p _ y hy
    rw [hy, side0]
    split_ifs
    · left; rfl
    · right; rfl
  have hnd : (LS.map (side0 i')).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine hpw.imp_of_mem (fun {p p'} hp hp' hh => ?_)
    intro heq
    rcases hmem p hp _ rfl with h1 | h1 <;> rcases hmem p' hp' _ heq with h2 | h2
    · exact hh.1 (bitEq.symm.injective (h1.symm.trans h2))
    · exact hh.2.1 (bitEq.symm.injective (h1.symm.trans h2))
    · exact hh.2.2.1 (bitEq.symm.injective (h1.symm.trans h2))
    · exact hh.2.2.2 (bitEq.symm.injective (h1.symm.trans h2))
  have hbit : ∀ y ∈ LS.map (side0 i'), bitOf (y i) β = 0 := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (side0_spec i' p (hne p hp) (hsc p hp)).1
  refine ⟨hnd, hbit, fun x => ?_⟩
  have hLHne : ∀ q ∈ LS.map (fun p => (bitEq.symm p.1, bitEq.symm p.2)), q.1 ≠ q.2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact fun hh => hne p hp (bitEq.symm.injective hh)
  have hLHpw : (LS.map (fun p => (bitEq.symm p.1, bitEq.symm p.2))).Pairwise
      (fun q q' => q.1 ≠ q'.1 ∧ q.1 ≠ q'.2 ∧ q.2 ≠ q'.1 ∧ q.2 ≠ q'.2) := by
    rw [List.pairwise_map]
    refine hpw.imp (fun hh => ⟨fun e => hh.1 (bitEq.symm.injective e),
      fun e => hh.2.1 (bitEq.symm.injective e), fun e => hh.2.2.1 (bitEq.symm.injective e),
      fun e => hh.2.2.2 (bitEq.symm.injective e)⟩)
  obtain ⟨hT1, hT2⟩ := slmap_spec _ hLHne hLHpw (x ∘ hyperEmb h)
  have hM := macro_spec h i β i0 (LS.map (side0 i')) hnd hbit x
  funext y
  simp only [Function.comp_apply]
  by_cases hA : ∃ p ∈ LS, y = bitEq.symm p.1 ∨ y = bitEq.symm p.2
  · obtain ⟨p, hp, hy⟩ := hA
    have hT := hT1 (bitEq.symm p.1, bitEq.symm p.2) (List.mem_map.2 ⟨p, hp, rfl⟩)
    have hx0 : side0 i' p ∈ LS.map (side0 i') := List.mem_map_of_mem hp
    obtain ⟨hb0, hcase⟩ := side0_spec i' p (hne p hp) (hsc p hp)
    have hMy := (hM.1 (side0 i' p) hb0).1 hx0
    rcases hcase with ⟨-, hs, hpl⟩ | ⟨-, hs, hpl⟩
    · rw [hs] at hMy
      rw [← hpl] at hMy
      rcases hy with rfl | rfl
      · rw [hMy.1, hT.1]; rfl
      · rw [hMy.2, hT.2]; rfl
    · rw [hs] at hMy
      rw [← hpl] at hMy
      rcases hy with rfl | rfl
      · rw [hMy.2, hT.1]; rfl
      · rw [hMy.1, hT.2]; rfl
  · push Not at hA
    rw [hT2 y (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact ⟨fun e => (hA p hp).1 e.symm, fun e => (hA p hp).2 e.symm⟩)]
    rcases bit_cases (y i) β with hb | hb
    · have hny : y ∉ LS.map (side0 i') := by
        intro hy
        obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hy
        rcases hmem p hp y hpy.symm with e | e
        · exact (hA p hp).1 e
        · exact (hA p hp).2 e
      exact ((hM.1 y hb).2 hny).1
    · set ym := Function.update y i (zminus β (y i)) with hym
      have hbm : bitOf (ym i) β = 0 := by rw [hym, Function.update_self]; exact bitOf_zminus β _
      have hyp : yplus i β ym = y := by
        rw [yplus, hym, Function.update_self, zplus_zminus β _ hb, Function.update_idem,
          Function.update_eq_self]
      have hnym : ym ∉ LS.map (side0 i') := by
        intro hy
        obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hy
        obtain ⟨-, hcase⟩ := side0_spec i' p (hne p hp) (hsc p hp)
        rcases hcase with ⟨-, hs, hpl⟩ | ⟨-, hs, hpl⟩
        · rw [hs] at hpy
          apply (hA p hp).2
          rw [hpl, hpy, hyp]
        · rw [hs] at hpy
          apply (hA p hp).1
          rw [hpl, hpy, hyp]
      have := ((hM.1 ym hbm).2 hnym).2
      rw [hyp] at this
      exact this

end HyperStep

/-! ### composing macro steps -/

section Compose

variable {u k s : ℕ} (h : 2 ^ s ≤ 4 * k)

theorem tmap_props {ι : Type} (M : ι → (Lg u k → F) → (Lg u k → F))
    (hMb : ∀ j x v, v.1.val < 4 ^ u → v ∉ Set.range (hyperEmb h) → M j x v = x v)
    (hMc : ∀ j x x' v, 4 ^ u ≤ v.1.val → M j x v = M j x' v) :
    ∀ l : List ι,
      (∀ x v, v.1.val < 4 ^ u → v ∉ Set.range (hyperEmb h) → tmap M l x v = x v) ∧
      (l ≠ [] → ∀ x x' v, 4 ^ u ≤ v.1.val → tmap M l x v = tmap M l x' v) ∧
      (l ≠ [] → ∀ x x', tcond M (fun _ x x' => ∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v) l x x' ↔
        ∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v)
  | [] => ⟨fun x v _ _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  | t :: l => by
    obtain ⟨ih1, ih2, ih3⟩ := tmap_props M hMb hMc l
    refine ⟨fun x v hv1 hv2 => ?_, fun _ x x' v hv => ?_, fun _ x x' => ?_⟩
    · show tmap M l (M t x) v = x v
      rw [ih1 _ v hv1 hv2, hMb t x v hv1 hv2]
    · show tmap M l (M t x) v = tmap M l (M t x') v
      by_cases hl : l = []
      · subst hl; exact hMc t x x' v hv
      · exact ih2 hl _ _ v hv
    · show (∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v) ∧ tcond M _ l (M t x) (M t x') ↔ _
      by_cases hl : l = []
      · subst hl; exact ⟨fun hh => hh.1, fun hh => ⟨hh, trivial⟩⟩
      · rw [ih3 hl]
        exact ⟨fun hh => hh.1, fun hh => ⟨hh, fun v hv => hMc t x x' v hv⟩⟩

theorem tmap_hyper {ι : Type} (M : ι → (Lg u k → F) → (Lg u k → F))
    (LH : ι → List ((Fin u → Fin (2 ^ s)) × (Fin u → Fin (2 ^ s))))
    (hM : ∀ j x, (M j x) ∘ hyperEmb h = slmap (LH j) (x ∘ hyperEmb h)) :
    ∀ (l : List ι) (x : Lg u k → F),
      (tmap M l x) ∘ hyperEmb h = l.foldl (fun g t => slmap (LH t) ∘ g) id (x ∘ hyperEmb h)
  | [], x => rfl
  | t :: l, x => by
    show (tmap M l (M t x)) ∘ hyperEmb h = _
    rw [tmap_hyper M LH hM l, hM t x, List.foldl_cons, foldl_slmap_acc _ l (slmap (LH t) ∘ id)]
    rfl

end Compose

/-! ### the circuit of Claim 6.14 -/

theorem empty_props {u k : ℕ} :
    (∀ g ∈ ([] : List (Gate F (Lg u k) Empty)), IsInitZXCCX g) ∧
    ([] : List (Gate F (Lg u k) Empty)).Pairwise (fun g g' => Disjoint g.qudits g'.qudits) ∧
    IsTransversalLayer ([] : List (Gate F (Lg u k) Empty)) :=
  ⟨fun g hg => absurd hg List.not_mem_nil, List.Pairwise.nil,
    ⟨List.nodup_nil, Or.inl (fun g hg => absurd hg List.not_mem_nil)⟩⟩

theorem main614 : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u k s : ℕ), 4 ≤ u →
      ∀ (h : 2 ^ s ≤ 4 * k) (π : Equiv.Perm (Fin u → Fin (2 ^ s))),
      ∃ (T : ℕ) (Q : Circuit F (Lg u k) (Lg u k) (Lg u k) Empty T),
        Q.inE = Function.Embedding.refl _ ∧ Q.outE = Function.Embedding.refl _ ∧
        Q.UsesGateSet IsInitZXCCX ∧ Q.HasTransversalStructure ∧
        (T : ℝ) ≤ C * ((s : ℝ) * u) ^ 2 ∧
        ∀ (A : Op F (Fin u → Fin (2 ^ s))) (B : Op F {v // v ∉ Set.range (hyperEmb (u := u) h)}),
          ptraceTo (hyperEmb h) (Q.postRun (fun _ => 1) (joinOp (hyperEmb h) A B)) =
            B.trace • relabelSup π A := by
  obtain ⟨C₀, hC₀, h612⟩ := AdvFTQC.LargeAlphabet.lemma_6_12
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro F _ _ _ u k s hu h π
  set πS : Equiv.Perm (Fin (u * s) → Fin 2) := (bitEq.symm.trans π).trans bitEq with hπS
  obtain ⟨Tb, LS, hT, hpairs, hsc, hsw⟩ := h612 (F := F) (u * s) πS
  choose iOf hiOf using hsc
  have i0 : Fin u := ⟨0, by omega⟩
  have hstep := fun j : Fin Tb => hyper_step (F := F) (k := k) h i0 (iOf j) (LS j)
    (hpairs j).1 (hpairs j).2 (hiOf j)
  let glist : ℕ → ℕ → List (Gate F (Lg u k) Empty) := fun j r =>
    if hj : j < Tb then (if hr : r < 8 then
      subL h (finProdFinEquiv.symm (iOf ⟨j, hj⟩)).1 (finProdFinEquiv.symm (iOf ⟨j, hj⟩)).2 i0
        ((LS ⟨j, hj⟩).map (side0 (iOf ⟨j, hj⟩))) ⟨r, hr⟩ else []) else []
  have hglist : ∀ j r, (∀ g ∈ glist j r, IsInitZXCCX g) ∧
      (glist j r).Pairwise (fun g g' => Disjoint g.qudits g'.qudits) ∧
      IsTransversalLayer (glist j r) := by
    intro j r
    simp only [glist]
    split_ifs with hj hr
    · exact subL_props h _ _ i0 _ (hstep ⟨j, hj⟩).1 ⟨r, hr⟩
    · exact empty_props
    · exact empty_props
  let Q : Circuit F (Lg u k) (Lg u k) (Lg u k) Empty (8 * Tb) :=
    ⟨Function.Embedding.refl _, Function.Embedding.refl _,
      fun t ζ => layerSup (glist (t.val / 8) (t.val % 8)) ζ⟩
  refine ⟨8 * Tb, Q, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun t => glist (t.val / 8) (t.val % 8), fun t g hg => (hglist _ _).1 g hg,
      fun t => (hglist _ _).2.1, fun t ζ => rfl, fun x => x.elim⟩
  · exact ⟨fun t => glist (t.val / 8) (t.val % 8), fun t => (hglist _ _).2.1, fun t ζ => rfl,
      fun x => x.elim, fun t => (hglist _ _).2.2⟩
  · have hT' : (Tb : ℝ) ≤ C₀ * ((s : ℝ) * u) ^ 2 := by
      have := hT
      push_cast at this
      rw [mul_comm (s : ℝ) (u : ℝ)]
      exact this
    push_cast
    nlinarith
  · intro A B
    let Mj : Fin Tb → (Lg u k → F) → (Lg u k → F) := fun j =>
      Mmap h (finProdFinEquiv.symm (iOf j)).1 (finProdFinEquiv.symm (iOf j)).2 i0
        ((LS j).map (side0 (iOf j)))
    let cj : Fin Tb → (Lg u k → F) → (Lg u k → F) → Prop :=
      fun _ x x' => ∀ v : Lg u k, 4 ^ u ≤ v.1.val → x v = x' v
    have hQ : IsCl (lcomp (fun t => Q.step t (fun _ => 1)) (List.finRange (8 * Tb)))
        (tmap Mj (List.finRange Tb)) (tcond Mj cj (List.finRange Tb)) := by
      have e1 := lcomp_blocks (fun j r => layerSup (glist j r) (fun _ : Empty => (1 : ℂ))) Tb
      have e2 : lcomp (fun t => Q.step t (fun _ => 1)) (List.finRange (8 * Tb)) =
          lcomp (fun t : Fin (8 * Tb) => (fun j r => layerSup (glist j r)
            (fun _ : Empty => (1 : ℂ))) (t.val / 8) (t.val % 8)) (List.finRange (8 * Tb)) := rfl
      rw [e2, e1]
      refine cl_lcomp _ _ _ _ (fun j _ => ?_)
      have e3 : (fun r : Fin 8 => layerSup (glist j.val r.val) (fun _ : Empty => (1 : ℂ))) =
          fun r : Fin 8 => layerSup (subL h (finProdFinEquiv.symm (iOf j)).1
            (finProdFinEquiv.symm (iOf j)).2 i0 ((LS j).map (side0 (iOf j))) r)
            (fun _ : Empty => (1 : ℂ)) := by
        funext r
        simp only [glist, dif_pos j.2, dif_pos r.2]
      show IsCl (lcomp (fun r : Fin 8 => layerSup (glist j.val r.val) (fun _ : Empty => (1 : ℂ)))
        (List.finRange 8)) (Mj j) (cj j)
      rw [e3]
      exact macro_cl h _ _ i0 _ (hstep j).1 _
    have hanc_rng : ∀ v : Lg u k, 4 ^ u ≤ v.1.val → v ∉ Set.range (hyperEmb h) := by
      rintro v hv ⟨y, rfl⟩
      rw [hyperEmb_eq] at hv
      have := blk_lt (fun i => dz h (y i))
      simp only at hv
      omega
    have hMb : ∀ j x v, v.1.val < 4 ^ u → v ∉ Set.range (hyperEmb h) → Mj j x v = x v :=
      fun j x v hv1 hv2 => (macro_spec h _ _ i0 _ (hstep j).1 (hstep j).2.1 x).2.1 v hv1 hv2
    have hMc : ∀ j x x' v, 4 ^ u ≤ v.1.val → Mj j x v = Mj j x' v := by
      intro j x x' v hv
      have h1 := ((macro_spec h _ _ i0 _ (hstep j).1 (hstep j).2.1 x).2.2 v hv)
      have h2 := ((macro_spec h _ _ i0 _ (hstep j).1 (hstep j).2.1 x').2.2 v hv)
      by_cases hm : v ∈ ((LS j).map (side0 (iOf j))).map (xposH h)
      · exact (h1.1 hm).trans (h2.1 hm).symm
      · exact (h1.2 hm).trans (h2.2 hm).symm
    have hprops := tmap_props h Mj hMb hMc (List.finRange Tb)
    refine final_assembly (hyperEmb h) π Q (fun _ => 1) rfl rfl _ _ hQ ?_ ?_ A B
    · intro x
      have hH := tmap_hyper h Mj (fun j => (LS j).map (fun p => (bitEq.symm p.1, bitEq.symm p.2)))
        (fun j x => (hstep j).2.2 x) (List.finRange Tb) x
      rw [hH, foldl_slmap_transport bitEq LS]
      have hΨ := IsCl.map_unique (cl_swapCircuit (F := F) LS)
        (by rw [hsw]; exact cl_relabel (F := F) πS)
      have hΨ' : (List.finRange Tb).foldl (fun g t => slmap (LS t) ∘ g) id =
          fun f => f ∘ πS.symm := hΨ
      rw [hΨ']
      funext y
      simp [hπS]
    · intro x x'
      by_cases hl : List.finRange Tb = []
      · rw [hl]
        exact ⟨fun hh => hh.2, fun hh => ⟨trivial, hh⟩⟩
      · rw [hprops.2.2 hl]
        constructor
        · rintro ⟨hanc, hoff⟩ v hv
          by_cases hdv : v.1.val < 4 ^ u
          · have := hoff v hv
            rwa [hprops.1 x v hdv hv, hprops.1 x' v hdv hv] at this
          · exact hanc v (by omega)
        · intro hoff
          refine ⟨fun v hv => hoff v (hanc_rng v hv), fun v hv => ?_⟩
          by_cases hdv : v.1.val < 4 ^ u
          · rw [hprops.1 x v hdv hv, hprops.1 x' v hdv hv]; exact hoff v hv
          · exact hprops.2.1 hl x x' v (by omega)

end C614

open AdvFTQC.LargeAlphabet

/-- **Claim 6.14** (in the proof of Lemma 6.11; arXiv:2608.16857v2, p. 70). -/
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u k s : ℕ), 4 ≤ u →
      ∀ (h : 2 ^ s ≤ 4 * k) (π : Equiv.Perm (Fin u → Fin (2 ^ s))),
      ∃ (T : ℕ) (Q : Circuit F (Lg u k) (Lg u k) (Lg u k) Empty T),
        Q.inE = Function.Embedding.refl _ ∧ Q.outE = Function.Embedding.refl _ ∧
        Q.UsesGateSet IsInitZXCCX ∧ Q.HasTransversalStructure ∧
        (T : ℝ) ≤ C * ((s : ℝ) * u) ^ 2 ∧
        ∀ (A : Op F (Fin u → Fin (2 ^ s))) (B : Op F {v // v ∉ Set.range (hyperEmb (u := u) h)}),
          ptraceTo (hyperEmb h) (Q.postRun (fun _ => 1) (joinOp (hyperEmb h) A B)) =
            B.trace • relabelSup π A :=
  C614.main614
