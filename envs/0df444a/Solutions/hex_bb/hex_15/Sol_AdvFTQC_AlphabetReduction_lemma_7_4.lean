-- Prove2me | solution 1 for AdvFTQC.AlphabetReduction.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:01:43.387325+00:00
-- url     : https://prove2.me/submissions/f69f0d78-c50e-45b4-b600-5172d19ec616

import Mathlib
import Definitions.hex_d6.hex_29.Def_AdvFTQC_AlphabetReduction_FieldExt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option autoImplicit false

open scoped BigOperators Matrix
open AdvFTQC.AlphabetReduction

namespace C75
open AdvFTQC.Gadgets

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Basic
variable {N : Type} [Fintype N] [DecidableEq N]

lemma bm_apply (f : (N → F) → (N → F)) (y x : N → F) :
    basisMapOp f y x = if y = f x then (1:ℂ) else 0 := rfl

lemma bm_mul_single (f : (N → F) → (N → F)) (x x' : N → F) :
    basisMapOp f * Matrix.single x x' (1:ℂ) = Matrix.single (f x) x' 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [bm_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · have : (a = f x) ↔ (f x = a) := eq_comm
    simp only [this, true_and]
    split_ifs <;> simp_all
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma single_mul_bmH (f : (N → F) → (N → F)) (x x' : N → F) :
    Matrix.single x x' (1:ℂ) * (basisMapOp f)ᴴ = Matrix.single x (f x') 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, bm_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x']
  · have : (b = f x') ↔ (f x' = b) := eq_comm
    simp only [this, and_true]
    split_ifs <;> simp_all
  · intro z _ hz
    have : ¬ (x' = z) := fun h => hz h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ x') h

lemma sandwich_bm_single (f : (N → F) → (N → F)) (x x' : N → F) :
    sandwich (basisMapOp f) (basisMapOp f)ᴴ (Matrix.single x x' (1:ℂ)) =
      Matrix.single (f x) (f x') 1 := by
  show basisMapOp f * (Matrix.single x x' 1 * (basisMapOp f)ᴴ) = _
  rw [single_mul_bmH, bm_mul_single]

lemma bm_mul_bm (f g : (N → F) → (N → F)) :
    basisMapOp f * basisMapOp g = basisMapOp (f ∘ g) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [bm_apply, Function.comp]
  rw [Finset.sum_eq_single (g b)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sandwich_bm_comp (f g : (N → F) → (N → F)) :
    sandwich (basisMapOp f) (basisMapOp f)ᴴ ∘ₗ sandwich (basisMapOp g) (basisMapOp g)ᴴ =
      sandwich (basisMapOp (f ∘ g)) (basisMapOp (f ∘ g))ᴴ := by
  apply LinearMap.ext; intro ρ
  show basisMapOp f * ((basisMapOp g * (ρ * (basisMapOp g)ᴴ)) * (basisMapOp f)ᴴ) =
    basisMapOp (f ∘ g) * (ρ * (basisMapOp (f ∘ g))ᴴ)
  rw [← bm_mul_bm, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A linear map on operators is determined by its values on matrix units. -/
lemma supOp_ext {X Y : Type} [Fintype X] [DecidableEq X] (O O' : SupOp F X Y)
    (h : ∀ x x' : X → F, O (Matrix.single x x' 1) = O' (Matrix.single x x' 1)) : O = O' := by
  apply LinearMap.ext; intro ρ
  rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  have : Matrix.single x x' (ρ x x') = (ρ x x') • Matrix.single x x' (1:ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]

end Basic

section Gates
variable {N : Type} [Fintype N] [DecidableEq N]

lemma ofLiouville_single {X Y : Type} [Fintype X] [DecidableEq X]
    (L : Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ) (x x' : X → F) :
    ofLiouville L (Matrix.single x x' (1:ℂ)) = Matrix.of fun y y' => L (y, y') (x, x') := by
  ext y y'
  show (∑ z, ∑ z', L (y, y') (z, z') * Matrix.single x x' (1:ℂ) z z') = L (y, y') (x, x')
  rw [Finset.sum_eq_single x, Finset.sum_eq_single x']
  · simp [Matrix.single_apply]
  · intro z _ hz; simp [Matrix.single_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    apply Finset.sum_eq_zero; intro z' _
    simp [Matrix.single_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma inv_range_apply {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N) (j : X) (h : e j ∈ Set.range e) :
    e.invOfMemRange ⟨e j, h⟩ = j :=
  e.right_inv_of_invOfMemRange j

/-- The classical map obtained by placing `g` on the qudits `e`. -/
noncomputable def liftMap {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N) (g : (X → F) → (X → F)) (x : N → F) :
    N → F :=
  fun v => if h : v ∈ Set.range e then g (x ∘ e) (e.invOfMemRange ⟨v, h⟩) else x v

lemma liftMap_iff {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N) (g : (X → F) → (X → F)) (x y : N → F) :
    (g (x ∘ e) = y ∘ e ∧ ∀ v, v ∉ Set.range e → y v = x v) ↔ liftMap e g x = y := by
  constructor
  · rintro ⟨h1, h2⟩; funext v
    unfold liftMap
    split_ifs with h
    · have hv : e (e.invOfMemRange ⟨v, h⟩) = v := e.left_inv_of_invOfMemRange ⟨v, h⟩
      calc g (x ∘ e) (e.invOfMemRange ⟨v, h⟩) = (y ∘ e) (e.invOfMemRange ⟨v, h⟩) :=
            congr_fun h1 _
        _ = y v := by rw [Function.comp_apply, hv]
    · exact (h2 v h).symm
  · rintro rfl
    refine ⟨?_, ?_⟩
    · funext j
      simp only [Function.comp, liftMap]
      rw [dif_pos (Set.mem_range_self j)]
      rw [inv_range_apply]
    · intro v hv
      simp only [liftMap]; rw [dif_neg hv]

lemma placeSup_bm {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N) (g : (X → F) → (X → F)) :
    placeSup e (sandwich (basisMapOp g) (basisMapOp g)ᴴ) =
      sandwich (basisMapOp (liftMap e g)) (basisMapOp (liftMap e g))ᴴ := by
  apply supOp_ext; intro x x'
  rw [sandwich_bm_single]
  unfold placeSup
  erw [ofLiouville_single]
  ext y y'
  simp only [Matrix.of_apply, liouville, sandwich_bm_single, Matrix.single_apply]
  have H1 := liftMap_iff e g x y
  have H2 := liftMap_iff e g x' y'
  have key : ((g (x ∘ e) = y ∘ e ∧ g (x' ∘ e) = y' ∘ e) ∧
      (∀ v, v ∉ Set.range e → y v = x v ∧ y' v = x' v)) ↔
      (liftMap e g x = y ∧ liftMap e g x' = y') := by
    rw [← H1, ← H2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun v hv => (h3 v hv).1⟩, ⟨h2, fun v hv => (h3 v hv).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, fun v hv => ⟨h3 v hv, h4 v hv⟩⟩
  rw [ite_zero_mul_ite_zero, mul_one]
  by_cases hc : (g (x ∘ e) = y ∘ e ∧ g (x' ∘ e) = y' ∘ e) ∧
      (∀ v, v ∉ Set.range e → y v = x v ∧ y' v = x' v)
  · rw [if_pos hc, if_pos (key.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (key.2 h))]

/-- `CX^a` on `Fin 2` as a classical map. -/
def cxF (a : F) (z : Fin 2 → F) : Fin 2 → F := fun j => if j = 1 then a * z 0 + z 1 else z j

/-- `CCX^a` on `Fin 3` as a classical map. -/
def ccxF (a : F) (z : Fin 3 → F) : Fin 3 → F := fun j => if j = 2 then a * z 0 * z 1 + z 2 else z j

lemma gateCX_eq (a : F) : gateCX a = basisMapOp (cxF a) := by
  ext y x
  simp only [gateCX, Matrix.of_apply, bm_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1⟩; funext j; fin_cases j <;> simp [cxF, h0, h1]
  · rintro h; subst h; simp [cxF]

lemma gateCCX_eq (a : F) : gateCCX a = basisMapOp (ccxF a) := by
  ext y x
  simp only [gateCCX, Matrix.of_apply, bm_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> simp [ccxF, h0, h1, h2]
  · rintro h; subst h; simp [ccxF]

end Gates

section Layers
variable {N : Type} [Fintype N] [DecidableEq N]

/-- A reversible classical gate of a layer: `CX^a` or `CCX^a` placed on qudits. -/
inductive GS (F N : Type) : Type
  | cx (a : F) (e : Fin 2 ↪ N)
  | ccx (a : F) (e : Fin 3 ↪ N)

namespace GS

def toGate {M : Type} : GS F N → Gate F N M
  | GS.cx a e => Gate.cx a e
  | GS.ccx a e => Gate.ccx a e

def tgt : GS F N → N
  | GS.cx _ e => e 1
  | GS.ccx _ e => e 2

def val : GS F N → (N → F) → F
  | GS.cx a e, x => a * x (e 0)
  | GS.ccx a e, x => a * x (e 0) * x (e 1)

/-- The control qudits. -/
def ctrl : GS F N → N → Prop
  | GS.cx _ e, v => v = e 0
  | GS.ccx _ e, v => v = e 0 ∨ v = e 1

def act (g : GS F N) (x : N → F) : N → F := fun v => x v + if v = g.tgt then g.val x else 0

lemma liftMap_cx (a : F) (e : Fin 2 ↪ N) : liftMap e (cxF a) = (GS.cx a e).act := by
  funext x v
  unfold liftMap act
  by_cases h : v ∈ Set.range e
  · rw [dif_pos h]
    obtain ⟨j, rfl⟩ := h
    have hj : e.invOfMemRange ⟨e j, Set.mem_range_self j⟩ = j := inv_range_apply e j _
    rw [hj]
    by_cases h' : e j = (GS.cx a e : GS F N).tgt
    · rw [if_pos h']
      simp only [tgt, val] at h' ⊢
      have : j = 1 := e.injective h'
      subst this
      simp [cxF]; ring
    · rw [if_neg h']
      simp only [tgt] at h'
      have : j ≠ 1 := fun h => h' (by rw [h])
      simp [cxF, this]
  · rw [dif_neg h]
    have h' : ¬ v = (GS.cx a e : GS F N).tgt := by
      simp only [tgt]; intro hv; exact h ⟨1, hv.symm⟩
    rw [if_neg h']; simp

lemma liftMap_ccx (a : F) (e : Fin 3 ↪ N) : liftMap e (ccxF a) = (GS.ccx a e).act := by
  funext x v
  unfold liftMap act
  by_cases h : v ∈ Set.range e
  · rw [dif_pos h]
    obtain ⟨j, rfl⟩ := h
    have hj : e.invOfMemRange ⟨e j, Set.mem_range_self j⟩ = j := inv_range_apply e j _
    rw [hj]
    by_cases h' : e j = (GS.ccx a e : GS F N).tgt
    · rw [if_pos h']
      simp only [tgt, val] at h' ⊢
      have : j = 2 := e.injective h'
      subst this
      simp [ccxF]; ring
    · rw [if_neg h']
      simp only [tgt] at h'
      have : j ≠ 2 := fun h => h' (by rw [h])
      simp [ccxF, this]
  · rw [dif_neg h]
    have h' : ¬ v = (GS.ccx a e : GS F N).tgt := by
      simp only [tgt]; intro hv; exact h ⟨2, hv.symm⟩
    rw [if_neg h']; simp

lemma toGate_sup {M : Type} (g : GS F N) (ζ : M → ℂ) :
    (g.toGate : Gate F N M).sup ζ = sandwich (basisMapOp g.act) (basisMapOp g.act)ᴴ := by
  cases g with
  | cx a e =>
    show placeSup e (sandwich (gateCX a) (gateCX a)ᴴ) = _
    rw [gateCX_eq, placeSup_bm, liftMap_cx]
  | ccx a e =>
    show placeSup e (sandwich (gateCCX a) (gateCCX a)ᴴ) = _
    rw [gateCCX_eq, placeSup_bm, liftMap_ccx]

end GS

/-- The classical action of a layer (the gates are applied right to left, as in `layerSup`). -/
def layerAct (gs : List (GS F N)) : (N → F) → (N → F) := gs.foldr (fun g f => g.act ∘ f) id

lemma bm_id : basisMapOp (id : (N → F) → (N → F)) = 1 := by
  ext y x; simp [bm_apply, Matrix.one_apply]

lemma layerSup_map {M : Type} (gs : List (GS F N)) (ζ : M → ℂ) :
    layerSup (gs.map GS.toGate) ζ =
      sandwich (basisMapOp (layerAct gs)) (basisMapOp (layerAct gs))ᴴ := by
  induction gs with
  | nil =>
    show (LinearMap.id : SupOp F N N) = _
    simp only [layerAct, List.foldr_nil, bm_id, Matrix.conjTranspose_one]
    apply LinearMap.ext; intro ρ
    show ρ = 1 * (ρ * 1)
    simp
  | cons g gs ih =>
    show (g.toGate : Gate F N M).sup ζ ∘ₗ layerSup (gs.map GS.toGate) ζ = _
    rw [ih, GS.toGate_sup, sandwich_bm_comp]
    rfl

lemma liouville_initZ {X : Type} [Fintype X] [DecidableEq X] (zz ww : (X → F) × (X → F)) :
    liouville (initZ X : SupOp F X X) zz ww =
      if zz.1 = 0 ∧ zz.2 = 0 ∧ ww.1 = ww.2 then 1 else 0 := by
  unfold liouville initZ
  erw [ofLiouville_single]
  rfl

lemma range_unitEmb (v u : N) : u ∈ Set.range (unitEmb v) ↔ u = v := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨(), rfl⟩

lemma initSup_single (v : N) (x x' : N → F) :
    placeSup (unitEmb v) (initZ Unit) (Matrix.single x x' (1:ℂ)) =
      if x v = x' v then Matrix.single (Function.update x v 0) (Function.update x' v 0) 1
      else 0 := by
  unfold placeSup
  erw [ofLiouville_single]
  ext y y'
  simp only [Matrix.of_apply, liouville_initZ]
  rw [ite_zero_mul_ite_zero, mul_one]
  have key : ((y ∘ unitEmb v = 0 ∧ y' ∘ unitEmb v = 0 ∧ x ∘ unitEmb v = x' ∘ unitEmb v) ∧
      ∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u) ↔
      (x v = x' v ∧ (Function.update x v 0 = y ∧ Function.update x' v 0 = y')) := by
    have e1 : ∀ z : N → F, (z ∘ unitEmb v = 0 ↔ z v = 0) := by
      intro z; constructor
      · intro h; exact congr_fun h ()
      · intro h; funext u; exact h
    have e2 : (x ∘ unitEmb v = x' ∘ unitEmb v ↔ x v = x' v) := by
      constructor
      · intro h; exact congr_fun h ()
      · intro h; funext u; exact h
    rw [e1, e1, e2]
    simp only [range_unitEmb]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h3, ?_, ?_⟩
      · funext u; by_cases hu : u = v
        · subst hu; simp [h1]
        · rw [Function.update_of_ne hu]; exact ((h4 u hu).1).symm
      · funext u; by_cases hu : u = v
        · subst hu; simp [h2]
        · rw [Function.update_of_ne hu]; exact ((h4 u hu).2).symm
    · rintro ⟨h3, rfl, rfl⟩
      refine ⟨⟨by simp, by simp, h3⟩, fun u hu => ?_⟩
      simp [Function.update_of_ne hu]
  by_cases hc : (y ∘ unitEmb v = 0 ∧ y' ∘ unitEmb v = 0 ∧ x ∘ unitEmb v = x' ∘ unitEmb v) ∧
      ∀ u, u ∉ Set.range (unitEmb v) → y u = x u ∧ y' u = x' u
  · rw [if_pos hc, if_pos (key.1 hc).1, Matrix.single_apply, if_pos (key.1 hc).2]
  · rw [if_neg hc]
    by_cases h3 : x v = x' v
    · rw [if_pos h3, Matrix.single_apply, if_neg (fun h => hc (key.2 ⟨h3, h⟩))]
    · rw [if_neg h3]; rfl

/-- `Init_Z` on every qudit of a list. -/
def initLayer {M : Type} (l : List N) : List (Gate F N M) := l.map fun v => Gate.init false v

/-- Zero the qudits of a list. -/
def zeroOn (l : List N) (x : N → F) : N → F := fun w => if w ∈ l then 0 else x w

lemma zeroOn_nil (x : N → F) : zeroOn [] x = x := by funext w; simp [zeroOn]

lemma initLayer_single {M : Type} (l : List N) (ζ : M → ℂ) (x x' : N → F) :
    layerSup (initLayer l : List (Gate F N M)) ζ (Matrix.single x x' (1:ℂ)) =
      if (∀ v ∈ l, x v = x' v) then Matrix.single (zeroOn l x) (zeroOn l x') 1 else 0 := by
  induction l with
  | nil =>
    show (LinearMap.id : SupOp F N N) _ = _
    simp [zeroOn_nil]
  | cons v l ih =>
    show ((Gate.init false v : Gate F N M).sup ζ) (layerSup (initLayer l) ζ (Matrix.single x x' 1)) = _
    rw [ih]
    by_cases hl : ∀ w ∈ l, x w = x' w
    · rw [if_pos hl]
      show placeSup (unitEmb v) (initZ Unit) _ = _
      rw [initSup_single]
      have hz : ∀ z : N → F, Function.update (zeroOn l z) v 0 = zeroOn (v :: l) z := by
        intro z; funext w
        by_cases hw : w = v
        · subst hw; simp [zeroOn]
        · rw [Function.update_of_ne hw]; simp [zeroOn, hw]
      rw [hz, hz]
      by_cases hv : x v = x' v
      · have h1 : zeroOn l x v = zeroOn l x' v := by simp [zeroOn, hv]
        rw [if_pos h1, if_pos]
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact hl w hw
      · by_cases hvl : v ∈ l
        · exact absurd (hl v hvl) hv
        · have h1 : ¬ zeroOn l x v = zeroOn l x' v := by simp [zeroOn, hvl, hv]
          rw [if_neg h1, if_neg]
          intro h; exact hv (h v (List.mem_cons_self))
    · rw [if_neg hl, map_zero, if_neg]
      intro h; exact hl (fun w hw => h w (List.mem_cons_of_mem _ hw))

end Layers

section Run
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The circuit with layers `Ls` on the qudits `I ⊕ A`, inputs and outputs `I`. -/
noncomputable def mkCircuit (Ls : List (List (Gate F (I ⊕ A) Empty))) :
    Circuit F (I ⊕ A) I I Empty Ls.length where
  inE := Function.Embedding.inl
  outE := Function.Embedding.inl
  step t ζ := layerSup (Ls.get t) ζ

/-- The ancilla qudits. -/
noncomputable def ancList : List (I ⊕ A) := (Finset.univ : Finset A).toList.map Sum.inr

lemma mem_ancList (v : I ⊕ A) : v ∈ (ancList : List (I ⊕ A)) ↔ ∃ c, v = Sum.inr c := by
  simp [ancList, eq_comm]

/-- Classical run of a list of layers. -/
def cRun {N : Type} [DecidableEq N] (cls : List (List (GS F N))) (y : N → F) : N → F :=
  cls.foldl (fun y gs => layerAct gs y) y

lemma fold_finRange {N M : Type} [Fintype N] [DecidableEq N] (Ls : List (List (Gate F N M)))
    (ζ : M → ℂ) (X0 : Op F N) :
    (List.finRange Ls.length).foldl (fun X t => layerSup (Ls.get t) ζ X) X0 =
      Ls.foldl (fun X gs => layerSup gs ζ X) X0 := by
  calc (List.finRange Ls.length).foldl (fun X t => layerSup (Ls.get t) ζ X) X0
      = ((List.finRange Ls.length).map Ls.get).foldl (fun X gs => layerSup gs ζ X) X0 := by
        rw [List.foldl_map]
    _ = Ls.foldl (fun X gs => layerSup gs ζ X) X0 := by rw [List.map_get_finRange]

lemma fold_cls {N M : Type} [Fintype N] [DecidableEq N] (cls : List (List (GS F N)))
    (ζ : M → ℂ) (y y' : N → F) :
    (cls.map (fun gs => gs.map (GS.toGate (M := M)))).foldl (fun X gs => layerSup gs ζ X)
        (Matrix.single y y' (1:ℂ)) = Matrix.single (cRun cls y) (cRun cls y') 1 := by
  induction cls generalizing y y' with
  | nil => rfl
  | cons gs cls ih =>
    rw [List.map_cons, List.foldl_cons, layerSup_map, sandwich_bm_single, ih]
    simp only [cRun, List.foldl_cons]

lemma elim_zero_eq_iff (u : I → F) (y : I ⊕ A → F) :
    Sum.elim u 0 = y ↔ (u = y ∘ Sum.inl ∧ ∀ c, y (Sum.inr c) = 0) := by
  constructor
  · rintro rfl; exact ⟨rfl, fun c => rfl⟩
  · rintro ⟨h1, h2⟩; funext v
    cases v with
    | inl i => simp [h1]
    | inr c => simp [h2 c]

lemma not_mem_range_inl (v : I ⊕ A) :
    v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) ↔ ∃ c, v = Sum.inr c := by
  cases v with
  | inl i => simp
  | inr c => simp

lemma embedZero_inl_single (x x' : I → F) :
    embedZero (Function.Embedding.inl : I ↪ I ⊕ A) (Matrix.single x x' (1:ℂ)) =
      Matrix.single (Sum.elim x 0) (Sum.elim x' 0) 1 := by
  ext y y'
  simp only [embedZero, Matrix.of_apply, Matrix.single_apply]
  rw [ite_zero_mul_ite_zero, mul_one]
  have key : ((x = y ∘ Function.Embedding.inl ∧ x' = y' ∘ Function.Embedding.inl) ∧
      ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) → y v = 0 ∧ y' v = 0) ↔
      (Sum.elim x 0 = y ∧ Sum.elim x' 0 = y') := by
    rw [elim_zero_eq_iff, elim_zero_eq_iff]
    simp only [not_mem_range_inl]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun c => (h3 _ ⟨c, rfl⟩).1⟩, ⟨h2, fun c => (h3 _ ⟨c, rfl⟩).2⟩⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      exact ⟨⟨h1, h2⟩, fun v ⟨c, hc⟩ => by subst hc; exact ⟨h3 c, h4 c⟩⟩
  by_cases hc : (x = y ∘ Function.Embedding.inl ∧ x' = y' ∘ Function.Embedding.inl) ∧
      ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) → y v = 0 ∧ y' v = 0
  · rw [if_pos hc, if_pos (key.1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc (key.2 h))]

lemma ptraceTo_inl_single (u u' : I → F) :
    ptraceTo (Function.Embedding.inl : I ↪ I ⊕ A)
        (Matrix.single (Sum.elim u 0) (Sum.elim u' 0) (1:ℂ)) = Matrix.single u u' 1 := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.elim u 0), Finset.sum_eq_single (Sum.elim u' 0)]
  · simp only [Matrix.single_apply, true_and]
    by_cases h : u = a ∧ u' = a'
    · have hc : (Sum.elim u 0) ∘ (Function.Embedding.inl : I ↪ I ⊕ A) = a ∧
          (Sum.elim u' 0) ∘ (Function.Embedding.inl : I ↪ I ⊕ A) = a' ∧
          ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) →
            (Sum.elim u (0 : A → F)) v = (Sum.elim u' (0 : A → F)) v := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← h.1]; rfl
        · rw [← h.2]; rfl
        · intro v hv; obtain ⟨c, rfl⟩ := (not_mem_range_inl v).1 hv; rfl
      rw [if_pos h, if_pos hc]; simp
    · rw [if_neg h]
      split_ifs with h'
      · exfalso; exact h ⟨h'.1, h'.2.1⟩
      · rfl
  · intro y' _ hy'
    split_ifs <;> simp [Matrix.single_apply, Ne.symm hy']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero; intro y' _
    split_ifs <;> simp [Matrix.single_apply, Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma zeroOn_ancList (x : I ⊕ A → F) :
    zeroOn (ancList : List (I ⊕ A)) x = Sum.elim (x ∘ Sum.inl) 0 := by
  funext v
  cases v with
  | inl i => simp [zeroOn, mem_ancList]
  | inr c => simp [zeroOn, mem_ancList]

lemma initAnc_single {M : Type} (ζ : M → ℂ) (x x' : I ⊕ A → F) :
    layerSup (initLayer (ancList : List (I ⊕ A)) : List (Gate F (I ⊕ A) M)) ζ
        (Matrix.single x x' (1:ℂ)) =
      if x ∘ Sum.inr = x' ∘ Sum.inr then
        Matrix.single (Sum.elim (x ∘ Sum.inl) 0) (Sum.elim (x' ∘ Sum.inl) 0) 1 else 0 := by
  rw [initLayer_single, zeroOn_ancList, zeroOn_ancList]
  have : (∀ v ∈ (ancList : List (I ⊕ A)), x v = x' v) ↔ x ∘ Sum.inr = x' ∘ Sum.inr := by
    simp only [mem_ancList]
    constructor
    · intro h; funext c; exact h _ ⟨c, rfl⟩
    · rintro h v ⟨c, rfl⟩; exact congr_fun h c
  by_cases hc : x ∘ Sum.inr = x' ∘ Sum.inr
  · rw [if_pos (this.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]


lemma comp_inl (z : I ⊕ A → F) : z ∘ (Function.Embedding.inl : I ↪ I ⊕ A) = z ∘ Sum.inl := rfl

lemma sum_inl_eq (c : I → F) (g : (I ⊕ A → F) → ℂ) :
    (∑ x : I ⊕ A → F, if x ∘ Sum.inl = c then g x else 0) = ∑ b : A → F, g (Sum.elim c b) := by
  have hsym : ∀ p : (I → F) × (A → F),
      (Equiv.sumArrowEquivProdArrow I A F).symm p = Sum.elim p.1 p.2 := fun p => rfl
  rw [← (Equiv.sumArrowEquivProdArrow I A F).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hsym, Sum.elim_comp_inl]
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma initAnc_apply {M : Type} (ζ : M → ℂ) (ρ : Op F (I ⊕ A)) (y y' : I ⊕ A → F) :
    layerSup (initLayer (ancList : List (I ⊕ A)) : List (Gate F (I ⊕ A) M)) ζ ρ y y' =
      if y ∘ Sum.inr = 0 ∧ y' ∘ Sum.inr = 0 then
        ∑ b : A → F, ρ (Sum.elim (y ∘ Sum.inl) b) (Sum.elim (y' ∘ Sum.inl) b) else 0 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply]
  have hs : ∀ x x' : I ⊕ A → F, Matrix.single x x' (ρ x x') = (ρ x x') • Matrix.single x x' (1:ℂ) := by
    intro x x'; rw [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [hs, map_smul, Matrix.smul_apply, smul_eq_mul, initAnc_single]
  have hz : ∀ (z : I ⊕ A → F) (w : I ⊕ A → F),
      (Matrix.single (Sum.elim (z ∘ Sum.inl) 0) (Sum.elim (w ∘ Sum.inl) 0) (1:ℂ)) y y' =
        if (z ∘ Sum.inl = y ∘ Sum.inl ∧ y ∘ Sum.inr = 0) ∧
          (w ∘ Sum.inl = y' ∘ Sum.inl ∧ y' ∘ Sum.inr = 0) then 1 else 0 := by
    intro z w
    rw [Matrix.single_apply]
    have e1 : ∀ (u : I → F) (t : I ⊕ A → F),
        Sum.elim u 0 = t ↔ (u = t ∘ Sum.inl ∧ t ∘ Sum.inr = 0) := by
      intro u t; rw [elim_zero_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, funext h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c => congr_fun h2 c⟩
    simp only [e1]
  by_cases hy : y ∘ Sum.inr = 0 ∧ y' ∘ Sum.inr = 0
  · rw [if_pos hy]
    have step : ∀ x : I ⊕ A → F, (∑ x' : I ⊕ A → F, ρ x x' *
        (if x ∘ Sum.inr = x' ∘ Sum.inr then
          Matrix.single (Sum.elim (x ∘ Sum.inl) 0) (Sum.elim (x' ∘ Sum.inl) 0) (1:ℂ) else 0) y y') =
        if x ∘ Sum.inl = y ∘ Sum.inl then ρ x (Sum.elim (y' ∘ Sum.inl) (x ∘ Sum.inr)) else 0 := by
      intro x
      rw [Finset.sum_eq_single (Sum.elim (y' ∘ Sum.inl) (x ∘ Sum.inr))]
      · have h1 : x ∘ Sum.inr = (Sum.elim (y' ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inr := by
          rw [Sum.elim_comp_inr]
        have h2 : (Sum.elim (y' ∘ Sum.inl) (x ∘ Sum.inr)) ∘ Sum.inl = y' ∘ Sum.inl :=
          Sum.elim_comp_inl _ _
        rw [if_pos h1, hz]
        by_cases hx : x ∘ Sum.inl = y ∘ Sum.inl
        · rw [if_pos ⟨⟨hx, hy.1⟩, ⟨h2, hy.2⟩⟩, if_pos hx, mul_one]
        · rw [if_neg (fun h => hx h.1.1), if_neg hx, mul_zero]
      · intro x' _ hx'
        split_ifs with h1
        · rw [hz]
          split_ifs with h2
          · exfalso; apply hx'
            funext v; cases v with
            | inl i => exact congr_fun h2.2.1 i
            | inr c => exact (congr_fun h1 c).symm
          · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun x _ => step x), sum_inl_eq]
    simp
  · rw [if_neg hy]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro x' _
    split_ifs with h1
    · rw [hz, if_neg]; · simp
      rintro ⟨⟨_, h2⟩, ⟨_, h3⟩⟩; exact hy ⟨h2, h3⟩
    · simp

/-- The ancilla part of the qudits, as a subtype. -/
lemma restr_bij (a : I → F) :
    Function.Bijective (fun (b : A → F) (v : {v : I ⊕ A // v ∉ Set.range
      (Function.Embedding.inl : I ↪ I ⊕ A)}) => Sum.elim a b v.1) := by
  constructor
  · intro b b' h
    funext c
    have := congr_fun h ⟨Sum.inr c, by simp⟩
    simpa using this
  · intro s
    refine ⟨fun c => s ⟨Sum.inr c, by simp⟩, ?_⟩
    funext v
    obtain ⟨c, hc⟩ := (not_mem_range_inl v.1).1 v.2
    have hv : v = ⟨Sum.inr c, by simp⟩ := Subtype.ext hc
    subst hv
    rfl

lemma appliesInit_anc {M : Type} (ζ : M → ℂ) :
    AppliesInit (layerSup (initLayer (ancList : List (I ⊕ A)) : List (Gate F (I ⊕ A) M)) ζ)
      (Function.Embedding.inl : I ↪ I ⊕ A) := by
  refine ⟨fun _ => false, LinearMap.id, ?_⟩
  intro A0 B0
  ext y y'
  rw [initAnc_apply]
  simp only [joinOp, Matrix.of_apply, LinearMap.id_apply, Matrix.smul_apply, smul_eq_mul,
    initState, Bool.false_eq_true, if_false, comp_inl, Sum.elim_comp_inl]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  have hr : ∀ (a a' : I → F) (b : A → F),
      (fun v : {v : I ⊕ A // v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A)} =>
        Sum.elim a' b v.1) = (fun v => Sum.elim a b v.1) := by
    intro a a' b; funext v
    obtain ⟨c, hc⟩ := (not_mem_range_inl v.1).1 v.2
    rw [hc]; rfl
  have hiff : (∀ v : {v : I ⊕ A // v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A)},
      y v = 0 ∧ y' v = 0) ↔ (y ∘ Sum.inr = 0 ∧ y' ∘ Sum.inr = 0) := by
    constructor
    · intro h
      exact ⟨funext fun c => (h ⟨Sum.inr c, by simp⟩).1, funext fun c => (h ⟨Sum.inr c, by simp⟩).2⟩
    · rintro ⟨h1, h2⟩ v
      obtain ⟨c, hc⟩ := (not_mem_range_inl v.1).1 v.2
      rw [hc]; exact ⟨congr_fun h1 c, congr_fun h2 c⟩
  by_cases hy : y ∘ Sum.inr = 0 ∧ y' ∘ Sum.inr = 0
  · rw [if_pos hy, if_pos (hiff.2 hy), mul_one]
    have h1 : ∀ b : A → F, A0 (y ∘ Sum.inl) (y' ∘ Sum.inl) *
        B0 (fun v => Sum.elim (y ∘ Sum.inl) b v.1) (fun v => Sum.elim (y' ∘ Sum.inl) b v.1) =
        A0 (y ∘ Sum.inl) (y' ∘ Sum.inl) *
          B0 (fun v => Sum.elim (y ∘ Sum.inl) b v.1) (fun v => Sum.elim (y ∘ Sum.inl) b v.1) := by
      intro b; rw [hr (y ∘ Sum.inl) (y' ∘ Sum.inl) b]
    rw [Finset.sum_congr rfl (fun b _ => h1 b), ← Finset.mul_sum]
    congr 1
    rw [Matrix.trace]
    exact Fintype.sum_bijective _ (restr_bij (y ∘ Sum.inl)) _ _ (fun b => rfl)
  · rw [if_neg hy, if_neg (fun h => hy (hiff.1 h)), mul_zero, mul_zero]

theorem mkCircuit_wellFormed (cls : List (List (GS F (I ⊕ A)))) :
    (mkCircuit ((initLayer ancList) :: cls.map (fun gs => gs.map GS.toGate))).IsWellFormed := by
  refine ⟨Nat.succ_pos _, fun ζ => ?_⟩
  exact appliesInit_anc ζ

theorem mkCircuit_postRun (cls : List (List (GS F (I ⊕ A)))) (f : (I → F) → (I → F))
    (hf : ∀ x, cRun cls (Sum.elim x 0) = Sum.elim (f x) 0) (ζ : Empty → ℂ) :
    (mkCircuit ((initLayer ancList) :: cls.map (fun gs => gs.map GS.toGate))).postRun ζ =
      sandwich (basisMapOp f) (basisMapOp f)ᴴ := by
  apply supOp_ext; intro x x'
  rw [sandwich_bm_single]
  unfold Circuit.postRun
  erw [ofLiouville_single]
  ext a a'
  simp only [Matrix.of_apply]
  show ptraceTo Function.Embedding.inl ((List.finRange _).foldl
    (fun X t => layerSup (((initLayer ancList) :: cls.map (fun gs => gs.map GS.toGate)).get t) ζ X)
    (embedZero Function.Embedding.inl (Matrix.single x x' 1))) a a' = _
  rw [fold_finRange, embedZero_inl_single, List.foldl_cons, initAnc_single,
    if_pos (by rw [Sum.elim_comp_inr, Sum.elim_comp_inr])]
  simp only [Sum.elim_comp_inl]
  rw [fold_cls, hf, hf, ptraceTo_inl_single]

end Run

section Formula
variable {N : Type} [DecidableEq N]

namespace GS

lemma val_congr (g : GS F N) (y z : N → F) (h : ∀ c, g.ctrl c → z c = y c) :
    g.val z = g.val y := by
  cases g with
  | cx a e => simp only [val]; rw [h (e 0) rfl]
  | ccx a e => simp only [val]; rw [h (e 0) (Or.inl rfl), h (e 1) (Or.inr rfl)]

def neg : GS F N → GS F N
  | GS.cx a e => GS.cx (-a) e
  | GS.ccx a e => GS.ccx (-a) e

@[simp] lemma neg_tgt (g : GS F N) : g.neg.tgt = g.tgt := by cases g <;> rfl
@[simp] lemma neg_ctrl (g : GS F N) : g.neg.ctrl = g.ctrl := by cases g <;> rfl
lemma neg_val (g : GS F N) (y : N → F) : g.neg.val y = - g.val y := by
  cases g <;> simp [neg, val]

end GS

/-- No control qudit of a gate of the layer is the target of a gate of the layer. -/
def NoCT (gs : List (GS F N)) : Prop := ∀ g ∈ gs, ∀ g' ∈ gs, ∀ c, g.ctrl c → c ≠ g'.tgt

def delta (gs : List (GS F N)) (y : N → F) (v : N) : F :=
  (gs.map fun g => if v = g.tgt then g.val y else 0).sum

lemma delta_congr (gs : List (GS F N)) (y z : N → F)
    (h : ∀ g ∈ gs, ∀ c, g.ctrl c → z c = y c) (v : N) : delta gs z v = delta gs y v := by
  unfold delta
  congr 1
  apply List.map_congr_left
  intro g hg
  rw [GS.val_congr g y z (h g hg)]

lemma delta_eq_zero (gs : List (GS F N)) (y : N → F) (v : N) (hv : ∀ g ∈ gs, v ≠ g.tgt) :
    delta gs y v = 0 := by
  unfold delta
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
  rw [if_neg (hv g hg)]

lemma layerAct_formula (gs : List (GS F N)) (h : NoCT gs) (y : N → F) :
    layerAct gs y = fun v => y v + delta gs y v := by
  induction gs with
  | nil => funext v; simp [layerAct, delta]
  | cons g gs ih =>
    have h' : NoCT gs := fun a ha b hb c hc => h a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb) c hc
    show g.act (layerAct gs y) = _
    rw [ih h']
    have hval : g.val (fun v => y v + delta gs y v) = g.val y := by
      apply GS.val_congr
      intro c hc
      rw [delta_eq_zero gs y c (fun g' hg' => h g List.mem_cons_self g'
        (List.mem_cons_of_mem _ hg') c hc), add_zero]
    funext v
    simp only [GS.act]
    rw [hval]
    simp only [delta, List.map_cons, List.sum_cons]
    ring

lemma NoCT_neg (gs : List (GS F N)) (h : NoCT gs) : NoCT (gs.map GS.neg) := by
  intro g hg g' hg' c hc
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  obtain ⟨g1, hg1, rfl⟩ := List.mem_map.1 hg'
  rw [GS.neg_ctrl] at hc
  rw [GS.neg_tgt]
  exact h g0 hg0 g1 hg1 c hc

lemma delta_neg (gs : List (GS F N)) (y : N → F) (v : N) :
    delta (gs.map GS.neg) y v = - delta gs y v := by
  unfold delta
  rw [List.map_map]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp, GS.neg_tgt, GS.neg_val] at ih ⊢
    rw [ih, neg_add]
    congr 1
    split_ifs <;> simp

lemma layerAct_neg_cancel (gs : List (GS F N)) (h : NoCT gs) (y : N → F) :
    layerAct (gs.map GS.neg) (layerAct gs y) = y := by
  rw [layerAct_formula gs h, layerAct_formula _ (NoCT_neg gs h)]
  funext v
  have hc : ∀ g ∈ gs.map GS.neg, ∀ c, g.ctrl c → (fun v => y v + delta gs y v) c = y c := by
    intro g hg c hc
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    rw [GS.neg_ctrl] at hc
    show y c + delta gs y c = y c
    rw [delta_eq_zero gs y c (fun g' hg' => h g0 hg0 g' hg' c hc), add_zero]
  rw [delta_congr _ y _ hc, delta_neg]
  ring

/-- Override the qudits in `S` by `τ`. -/
def override (S : N → Prop) [DecidablePred S] (y τ : N → F) : N → F :=
  fun v => if S v then τ v else y v

lemma layerAct_override (gs : List (GS F N)) (h : NoCT gs) (S : N → Prop) [DecidablePred S]
    (hS : ∀ g ∈ gs, (∀ c, g.ctrl c → ¬ S c) ∧ ¬ S g.tgt) (y τ : N → F) :
    layerAct gs (override S y τ) = override S (layerAct gs y) τ := by
  rw [layerAct_formula gs h, layerAct_formula gs h]
  funext v
  simp only [override]
  by_cases hv : S v
  · rw [if_pos hv, if_pos hv, delta_eq_zero gs _ v (fun g hg ht => (hS g hg).2 (ht ▸ hv)), add_zero]
  · rw [if_neg hv, if_neg hv]
    congr 1
    apply delta_congr
    intro g hg c hc
    simp only [override]
    rw [if_neg ((hS g hg).1 c hc)]

/-- The layers are valid and avoid `S`. -/
def LayersOK (fwd : List (List (GS F N))) (S : N → Prop) : Prop :=
  ∀ L ∈ fwd, NoCT L ∧ ∀ g ∈ L, (∀ c, g.ctrl c → ¬ S c) ∧ ¬ S g.tgt

lemma cRun_override (fwd : List (List (GS F N))) (S : N → Prop) [DecidablePred S]
    (h : LayersOK fwd S) (y τ : N → F) :
    cRun fwd (override S y τ) = override S (cRun fwd y) τ := by
  induction fwd generalizing y with
  | nil => rfl
  | cons L fwd ih =>
    have h' : LayersOK fwd S := fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    show cRun fwd (layerAct L (override S y τ)) = override S (cRun fwd (layerAct L y)) τ
    rw [layerAct_override L (h L List.mem_cons_self).1 S (h L List.mem_cons_self).2, ih h']

lemma LayersOK_neg (fwd : List (List (GS F N))) (S : N → Prop) (h : LayersOK fwd S) :
    LayersOK (fwd.map (fun L => L.map GS.neg)).reverse S := by
  intro L hL
  rw [List.mem_reverse] at hL
  obtain ⟨L0, hL0, rfl⟩ := List.mem_map.1 hL
  refine ⟨NoCT_neg L0 (h L0 hL0).1, ?_⟩
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  rw [GS.neg_ctrl, GS.neg_tgt]
  exact (h L0 hL0).2 g0 hg0

lemma cRun_append (xs ys : List (List (GS F N))) (y : N → F) :
    cRun (xs ++ ys) y = cRun ys (cRun xs y) := by
  simp [cRun, List.foldl_append]

lemma cRun_inverse (fwd : List (List (GS F N))) (h : ∀ L ∈ fwd, NoCT L) (y : N → F) :
    cRun (fwd.map (fun L => L.map GS.neg)).reverse (cRun fwd y) = y := by
  induction fwd generalizing y with
  | nil => rfl
  | cons L fwd ih =>
    rw [List.map_cons, List.reverse_cons, cRun_append]
    show cRun [L.map GS.neg] (cRun (fwd.map _).reverse (cRun fwd (layerAct L y))) = y
    rw [ih (fun L' hL' => h L' (List.mem_cons_of_mem _ hL'))]
    exact layerAct_neg_cancel L (h L List.mem_cons_self) y

theorem conj_run (fwd : List (List (GS F N))) (add : List (GS F N)) (S : N → Prop)
    [DecidablePred S] (h : LayersOK fwd S) (hadd : ∀ g ∈ add, S g.tgt) (hadd' : NoCT add)
    (y : N → F) :
    cRun (fwd ++ [add] ++ (fwd.map (fun L => L.map GS.neg)).reverse) y =
      override S y (layerAct add (cRun fwd y)) := by
  rw [cRun_append, cRun_append]
  set z := cRun fwd y
  have hz : cRun [add] z = override S z (layerAct add z) := by
    show layerAct add z = _
    rw [layerAct_formula add hadd']
    funext v
    simp only [override]
    split_ifs with hv
    · rfl
    · rw [delta_eq_zero add z v (fun g hg ht => hv (ht ▸ hadd g hg)), add_zero]
  rw [hz, cRun_override _ S (LayersOK_neg fwd S h), cRun_inverse fwd (fun L hL => (h L hL).1)]

lemma cRun_frame (fwd : List (List (GS F N))) (S : N → Prop) [DecidablePred S]
    (h : LayersOK fwd S) (y : N → F) (v : N) (hv : S v) : cRun fwd y v = y v := by
  have := cRun_override fwd S h y y
  have hy : override S y y = y := by funext w; simp [override]
  rw [hy] at this
  rw [this]; simp [override, hv]

end Formula

section MLayer
variable {N : Type} [DecidableEq N]

def pairEmb (c t : N) (h : c ≠ t) : Fin 2 ↪ N :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

def tripEmb (c1 c2 t : N) (h12 : c1 ≠ c2) (h1 : c1 ≠ t) (h2 : c2 ≠ t) : Fin 3 ↪ N :=
  ⟨![c1, c2, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A layer of `CX^{coef k}` gates from `src k` to `tgt k`. -/
noncomputable def mLayer (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k) :
    List (GS F N) :=
  (Finset.univ : Finset κ).toList.map fun k => GS.cx (coef k) (pairEmb (src k) (tgt k) (h k))

/-- A layer of `CCX^{coef k}` gates with controls `src1 k`, `src2 k` and target `tgt k`. -/
noncomputable def ccLayer (src1 src2 tgt : κ → N) (coef : κ → F) (h12 : ∀ k, src1 k ≠ src2 k)
    (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k) : List (GS F N) :=
  (Finset.univ : Finset κ).toList.map fun k =>
    GS.ccx (coef k) (tripEmb (src1 k) (src2 k) (tgt k) (h12 k) (h1 k) (h2 k))

lemma mLayer_delta (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k) (y : N → F) (v : N) :
    delta (mLayer src tgt coef h) y v = ∑ k, if v = tgt k then coef k * y (src k) else 0 := by
  unfold delta mLayer
  rw [List.map_map, Finset.sum_map_toList]
  rfl

lemma ccLayer_delta (src1 src2 tgt : κ → N) (coef : κ → F) (h12 : ∀ k, src1 k ≠ src2 k)
    (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k) (y : N → F) (v : N) :
    delta (ccLayer src1 src2 tgt coef h12 h1 h2) y v =
      ∑ k, if v = tgt k then coef k * y (src1 k) * y (src2 k) else 0 := by
  unfold delta ccLayer
  rw [List.map_map, Finset.sum_map_toList]
  rfl

lemma sum_ite_inj (tgt : κ → N) (ht : Function.Injective tgt) (g : κ → F) (k0 : κ) :
    (∑ k, if tgt k0 = tgt k then g k else 0) = g k0 := by
  rw [Finset.sum_eq_single k0]
  · simp
  · intro k _ hk; rw [if_neg (fun h => hk (ht h).symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_ite_off (tgt : κ → N) (g : κ → F) (v : N) (hv : ∀ k, v ≠ tgt k) :
    (∑ k, if v = tgt k then g k else 0) = 0 := by
  apply Finset.sum_eq_zero; intro k _; rw [if_neg (hv k)]

lemma mem_mLayer (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k) (g : GS F N) :
    g ∈ mLayer src tgt coef h ↔ ∃ k, g = GS.cx (coef k) (pairEmb (src k) (tgt k) (h k)) := by
  unfold mLayer
  simp [eq_comm]

lemma mem_ccLayer (src1 src2 tgt : κ → N) (coef : κ → F) (h12 : ∀ k, src1 k ≠ src2 k)
    (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k) (g : GS F N) :
    g ∈ ccLayer src1 src2 tgt coef h12 h1 h2 ↔
      ∃ k, g = GS.ccx (coef k) (tripEmb (src1 k) (src2 k) (tgt k) (h12 k) (h1 k) (h2 k)) := by
  unfold ccLayer
  simp [eq_comm]

lemma mLayer_NoCT (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k)
    (h' : ∀ k k', src k ≠ tgt k') : NoCT (mLayer src tgt coef h) := by
  intro g hg g' hg' c hc
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  obtain ⟨k', rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg'
  simp only [GS.ctrl, GS.tgt, pairEmb] at hc ⊢
  subst hc
  exact h' k k'

lemma ccLayer_NoCT (src1 src2 tgt : κ → N) (coef : κ → F) (h12 : ∀ k, src1 k ≠ src2 k)
    (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k)
    (h1' : ∀ k k', src1 k ≠ tgt k') (h2' : ∀ k k', src2 k ≠ tgt k') :
    NoCT (ccLayer src1 src2 tgt coef h12 h1 h2) := by
  intro g hg g' hg' c hc
  obtain ⟨k, rfl⟩ := (mem_ccLayer _ _ _ _ _ _ _ _).1 hg
  obtain ⟨k', rfl⟩ := (mem_ccLayer _ _ _ _ _ _ _ _).1 hg'
  simp only [GS.ctrl, GS.tgt, tripEmb] at hc ⊢
  rcases hc with rfl | rfl
  · exact h1' k k'
  · exact h2' k k'

lemma pairwise_toList_map {α β : Type} (s : Finset α) (f : α → β) (Rel : β → β → Prop)
    (H : ∀ a b, a ≠ b → Rel (f a) (f b)) : (s.toList.map f).Pairwise Rel := by
  rw [List.pairwise_map]
  exact (Finset.nodup_toList s).imp (fun {a b} hab => H a b hab)

lemma mLayer_pairwise {M : Type} (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k)
    (hs : Function.Injective src) (ht : Function.Injective tgt) (h' : ∀ k k', src k ≠ tgt k') :
    ((mLayer src tgt coef h).map (GS.toGate (M := M))).Pairwise
      (fun g g' => Disjoint g.qudits g'.qudits) := by
  unfold mLayer
  rw [List.map_map]
  apply pairwise_toList_map
  intro a b hab
  simp only [Function.comp, GS.toGate, Gate.qudits]
  rw [Finset.disjoint_left]
  intro v hva hvb
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hva hvb
  obtain ⟨i, rfl⟩ := hva
  obtain ⟨j, hj⟩ := hvb
  fin_cases i <;> fin_cases j <;>
    simp only [pairEmb, Function.Embedding.coeFn_mk, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hj
  · exact hab (hs hj.symm)
  · exact h' a b hj.symm
  · exact h' b a hj
  · exact hab (ht hj.symm)

lemma ccLayer_pairwise {M : Type} (src1 src2 tgt : κ → N) (coef : κ → F)
    (h12 : ∀ k, src1 k ≠ src2 k) (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k)
    (hs1 : Function.Injective src1) (hs2 : Function.Injective src2) (ht : Function.Injective tgt)
    (h12' : ∀ k k', src1 k ≠ src2 k') (h1' : ∀ k k', src1 k ≠ tgt k')
    (h2' : ∀ k k', src2 k ≠ tgt k') :
    ((ccLayer src1 src2 tgt coef h12 h1 h2).map (GS.toGate (M := M))).Pairwise
      (fun g g' => Disjoint g.qudits g'.qudits) := by
  unfold ccLayer
  rw [List.map_map]
  apply pairwise_toList_map
  intro a b hab
  simp only [Function.comp, GS.toGate, Gate.qudits]
  rw [Finset.disjoint_left]
  intro v hva hvb
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at hva hvb
  obtain ⟨i, rfl⟩ := hva
  obtain ⟨j, hj⟩ := hvb
  fin_cases i <;> fin_cases j <;>
    simp only [tripEmb, Function.Embedding.coeFn_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hj
  · exact hab (hs1 hj.symm)
  · exact h12' a b hj.symm
  · exact h1' a b hj.symm
  · exact h12' b a hj
  · exact hab (hs2 hj.symm)
  · exact h2' a b hj.symm
  · exact h1' b a hj
  · exact h2' b a hj
  · exact hab (ht hj.symm)

end MLayer

section Cube
variable {N : Type} [DecidableEq N]

abbrev Cube (L : ℕ) := Fin L → Bool

def flipB {L : ℕ} (k : Fin L) (s : Cube L) : Cube L := Function.update s k (!(s k))

lemma flipB_self {L : ℕ} (k : Fin L) (s : Cube L) : flipB k s k = !(s k) := by simp [flipB]

lemma flipB_ne {L : ℕ} (k j : Fin L) (h : j ≠ k) (s : Cube L) : flipB k s j = s j := by
  simp [flipB, h]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ}

def stSrc (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (p : {p : ι × Cube L // p.2 k = b}) : N :=
  R (p.1.1, flipB k p.1.2)

def stTgt (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (p : {p : ι × Cube L // p.2 k = b}) : N :=
  R p.1

lemma st_ne (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (p p' : {p : ι × Cube L // p.2 k = b}) :
    stSrc R k b p ≠ stTgt R k b p' := by
  intro h
  have h2 := congr_arg Prod.snd (R.injective h)
  have h3 := congr_fun h2 k
  simp only [flipB_self] at h3
  rw [p.2, p'.2] at h3
  cases b <;> simp at h3

lemma stTgt_inj (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) :
    Function.Injective (stTgt R k b) := fun p p' h => Subtype.ext (R.injective h)

lemma stSrc_inj (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) :
    Function.Injective (stSrc R k b) := by
  intro p p' h
  have h1 := R.injective h
  have hf : p.1.1 = p'.1.1 := (Prod.mk.inj h1).1
  have hsn : flipB k p.1.2 = flipB k p'.1.2 := (Prod.mk.inj h1).2
  apply Subtype.ext
  refine Prod.ext_iff.2 ⟨hf, ?_⟩
  funext j
  have h2 := congr_fun hsn j
  by_cases hj : j = k
  · subst hj; rw [p.2, p'.2]
  · simpa [flipB_ne _ _ hj] using h2

/-- One stage of a hypercube fan-out (`b = true`) or fan-in (`b = false`) on the registers `R`. -/
noncomputable def hcStage (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) :
    List (GS F N) :=
  mLayer (stSrc R k b) (stTgt R k b) (fun _ => coef) (fun p => st_ne R k b p p)

lemma hcStage_NoCT (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) :
    NoCT (hcStage R k b coef) := mLayer_NoCT _ _ _ _ (st_ne R k b)

lemma hcStage_R (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) (y : N → F)
    (i : ι) (s : Cube L) :
    layerAct (hcStage R k b coef) y (R (i, s)) =
      y (R (i, s)) + if s k = b then coef * y (R (i, flipB k s)) else 0 := by
  rw [layerAct_formula _ (hcStage_NoCT R k b coef)]
  simp only [hcStage, mLayer_delta]
  congr 1
  by_cases hs : s k = b
  · rw [if_pos hs]
    exact sum_ite_inj (stTgt R k b) (stTgt_inj R k b) (fun p => coef * y (stSrc R k b p))
      ⟨(i, s), hs⟩
  · rw [if_neg hs]
    apply sum_ite_off
    intro p hp
    have h' : s = p.1.2 := congr_arg Prod.snd (R.injective hp)
    apply hs; rw [h']; exact p.2

lemma hcStage_off (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) (y : N → F) (v : N)
    (hv : v ∉ Set.range R) : layerAct (hcStage R k b coef) y v = y v := by
  rw [layerAct_formula _ (hcStage_NoCT R k b coef)]
  simp only [hcStage, mLayer_delta]
  rw [sum_ite_off, add_zero]
  intro p hp; exact hv ⟨p.1, hp.symm⟩

lemma hcStage_mem (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) (g : GS F N)
    (hg : g ∈ hcStage R k b coef) : (∀ c, g.ctrl c → c ∈ Set.range R) ∧ g.tgt ∈ Set.range R := by
  obtain ⟨p, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  refine ⟨fun c hc => ?_, ?_⟩
  · simp only [GS.ctrl, pairEmb, Function.Embedding.coeFn_mk] at hc
    exact ⟨_, hc.symm⟩
  · exact ⟨_, rfl⟩

/-- Stage `k` (as a natural number; empty if `k ≥ L`). -/
noncomputable def stageN (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (k : ℕ) : List (GS F N) :=
  if h : k < L then hcStage R ⟨k, h⟩ b coef else []

/-- The first `K` stages. -/
noncomputable def fanList (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (K : ℕ) :
    List (List (GS F N)) :=
  (List.range K).map (stageN R b coef)

lemma fanList_succ (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (K : ℕ) :
    fanList R b coef (K + 1) = fanList R b coef K ++ [stageN R b coef K] := by
  simp [fanList, List.range_succ]

lemma stageN_NoCT (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (k : ℕ) :
    NoCT (stageN R b coef k) := by
  unfold stageN; split_ifs
  · exact hcStage_NoCT _ _ _ _
  · intro g hg; simp at hg

lemma stageN_mem (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (k : ℕ) (g : GS F N)
    (hg : g ∈ stageN R b coef k) : (∀ c, g.ctrl c → c ∈ Set.range R) ∧ g.tgt ∈ Set.range R := by
  unfold stageN at hg; split_ifs at hg
  · exact hcStage_mem _ _ _ _ g hg
  · simp at hg

lemma fanList_off (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (K : ℕ) (y : N → F) (v : N)
    (hv : v ∉ Set.range R) : cRun (fanList R b coef K) y v = y v := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [fanList_succ, cRun_append]
    show layerAct (stageN R b coef K) _ v = _
    unfold stageN; split_ifs
    · rw [hcStage_off _ _ _ _ _ _ hv, ih]
    · show layerAct [] _ v = _; exact ih

/-- Fan-out invariant. -/
lemma fanOut_inv (R : ι × Cube L ↪ N) (X : ι → F) (y : N → F)
    (hy : ∀ i s, y (R (i, s)) = if (∀ j : Fin L, s j = false) then X i else 0) :
    ∀ K, K ≤ L → ∀ i s, cRun (fanList R true 1 K) y (R (i, s)) =
      if (∀ j : Fin L, K ≤ j.val → s j = false) then X i else 0 := by
  intro K
  induction K with
  | zero => intro _ i s; show y (R (i, s)) = _; rw [hy]; simp
  | succ K ih =>
    intro hK i s
    rw [fanList_succ, cRun_append]
    show layerAct (stageN R true 1 K) _ (R (i, s)) = _
    have hK' : K < L := hK
    simp only [stageN, dif_pos hK']
    rw [hcStage_R, ih (le_of_lt hK') i s, ih (le_of_lt hK') i]
    set kk : Fin L := ⟨K, hK'⟩
    by_cases hs : s kk = true
    · rw [if_pos hs, if_neg (fun h => by
        have := h kk (le_refl _); rw [hs] at this; exact Bool.noConfusion this), zero_add, one_mul]
      congr 1
      apply propext
      constructor
      · intro h j hj
        have hjk : j ≠ kk := by intro e; subst e; simp [kk] at hj
        have := h j (by omega)
        rwa [flipB_ne _ _ hjk] at this
      · intro h j hj
        by_cases hjk : j = kk
        · subst hjk; rw [flipB_self, hs]; rfl
        · rw [flipB_ne _ _ hjk]
          apply h
          have : j.val ≠ K := fun e => hjk (Fin.ext e)
          omega
    · rw [if_neg hs, add_zero]
      have hs' : s kk = false := by simpa using hs
      congr 1
      apply propext
      constructor
      · intro h j hj; exact h j (by omega)
      · intro h j hj
        by_cases hjk : j = kk
        · subst hjk; exact hs'
        · apply h
          have : j.val ≠ K := fun e => hjk (Fin.ext e)
          omega

lemma fanOut_full (R : ι × Cube L ↪ N) (X : ι → F) (y : N → F)
    (hy : ∀ i s, y (R (i, s)) = if (∀ j : Fin L, s j = false) then X i else 0) (i : ι)
    (s : Cube L) : cRun (fanList R true 1 L) y (R (i, s)) = X i := by
  rw [fanOut_inv R X y hy L le_rfl i s, if_pos]
  intro j hj; exact absurd j.2 (by omega)

lemma sum_split_cube (f : Cube L → F) (K : ℕ) (hK : K < L) (s : Cube L)
    (hs : s ⟨K, hK⟩ = false) :
    (∑ s' ∈ Finset.univ.filter (fun s' : Cube L => ∀ j : Fin L, K ≤ j.val → s' j = s j), f s') +
    (∑ s' ∈ Finset.univ.filter (fun s' : Cube L => ∀ j : Fin L, K ≤ j.val →
        s' j = flipB ⟨K, hK⟩ s j), f s') =
    ∑ s' ∈ Finset.univ.filter (fun s' : Cube L => ∀ j : Fin L, K + 1 ≤ j.val → s' j = s j), f s' := by
  set kk : Fin L := ⟨K, hK⟩
  rw [← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · intro j hj; exact h j (by omega)
      · intro j hj
        have hjk : j ≠ kk := by intro e; subst e; simp [kk] at hj
        rw [h j (by omega), flipB_ne _ _ hjk]
    · intro h
      by_cases h' : s' kk = s kk
      · left; intro j hj
        by_cases hjk : j = kk
        · subst hjk; exact h'
        · apply h
          have : j.val ≠ K := fun e => hjk (Fin.ext e)
          omega
      · right; intro j hj
        by_cases hjk : j = kk
        · subst hjk; rw [flipB_self]
          revert h'; cases s' kk <;> cases s kk <;> simp
        · rw [flipB_ne _ _ hjk]
          apply h
          have : j.val ≠ K := fun e => hjk (Fin.ext e)
          omega
  · rw [Finset.disjoint_filter]
    intro s' _ h1 h2
    have e1 := h1 kk (le_refl _)
    have e2 := h2 kk (le_refl _)
    rw [e1, flipB_self] at e2
    revert e2; cases s kk <;> simp

/-- Fan-in invariant (for the registers whose low bits are all zero). -/
lemma fanIn_inv (R : ι × Cube L ↪ N) (y : N → F) :
    ∀ K, K ≤ L → ∀ i s, (∀ j : Fin L, j.val < K → s j = false) →
      cRun (fanList R false 1 K) y (R (i, s)) =
        ∑ s' ∈ Finset.univ.filter (fun s' : Cube L => ∀ j : Fin L, K ≤ j.val → s' j = s j),
          y (R (i, s')) := by
  intro K
  induction K with
  | zero =>
    intro _ i s _
    have : Finset.univ.filter (fun s' : Cube L => ∀ j : Fin L, 0 ≤ j.val → s' j = s j) = {s} := by
      ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext j; exact h j (Nat.zero_le _)
      · rintro rfl j _; rfl
    rw [this, Finset.sum_singleton]; rfl
  | succ K ih =>
    intro hK i s hs
    have hK' : K < L := hK
    set kk : Fin L := ⟨K, hK'⟩
    rw [fanList_succ, cRun_append]
    show layerAct (stageN R false 1 K) _ (R (i, s)) = _
    simp only [stageN, dif_pos hK']
    have hsk : s kk = false := hs kk (by simp [kk])
    rw [hcStage_R, if_pos hsk, one_mul]
    rw [ih (le_of_lt hK') i s (fun j hj => hs j (by omega))]
    rw [ih (le_of_lt hK') i (flipB kk s) (fun j hj => by
      have hjk : j ≠ kk := by intro e; subst e; simp [kk] at hj
      rw [flipB_ne _ _ hjk]; exact hs j (by omega))]
    exact sum_split_cube (fun s' => y (R (i, s'))) K hK' s hsk

lemma fanIn_full (R : ι × Cube L ↪ N) (y : N → F) (i : ι) :
    cRun (fanList R false 1 L) y (R (i, fun _ => false)) = ∑ s' : Cube L, y (R (i, s')) := by
  rw [fanIn_inv R y L le_rfl i _ (fun _ _ => rfl)]
  congr 1
  ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro j hj; exact absurd j.2 (by omega)

lemma fanList_length (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (K : ℕ) :
    (fanList R b coef K).length = K := by simp [fanList]

end Cube

section Uses
variable {N : Type} [Fintype N] [DecidableEq N]

theorem mkCircuit_uses {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (Ls : List (List (Gate F (I ⊕ A) Empty))) (G : Gate F (I ⊕ A) Empty → Prop)
    (h : ∀ L ∈ Ls, (∀ g ∈ L, G g) ∧ L.Pairwise (fun g h => Disjoint g.qudits h.qudits)) :
    (mkCircuit Ls).UsesGateSet G := by
  refine ⟨fun t => Ls.get t, fun t => (h _ (List.get_mem Ls t)).1,
    fun t => (h _ (List.get_mem Ls t)).2, fun t ζ => rfl, fun x => x.elim⟩

/-- A layer whose gates satisfy `P` and act on pairwise disjoint qudits. -/
def LayerGood (P : GS F N → Prop) (L : List (GS F N)) : Prop :=
  (∀ g ∈ L, P g) ∧ (L.map (GS.toGate (M := Empty))).Pairwise (fun g h => Disjoint g.qudits h.qudits)

lemma toGate_neg_qudits (g : GS F N) :
    (g.neg.toGate : Gate F N Empty).qudits = (g.toGate : Gate F N Empty).qudits := by
  cases g <;> rfl

lemma LayerGood_neg (P : GS F N → Prop) (hP : ∀ g, P g → P g.neg) (L : List (GS F N))
    (h : LayerGood P L) : LayerGood P (L.map GS.neg) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact hP _ (h.1 g0 hg0)
  · rw [List.map_map]
    have h2 := h.2
    rw [List.pairwise_map] at h2 ⊢
    refine h2.imp (fun {a b} hab => ?_)
    simp only [Function.comp, toGate_neg_qudits]
    exact hab

lemma LayerGood_mLayer {κ : Type} [Fintype κ] [DecidableEq κ] (P : GS F N → Prop)
    (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k)
    (hs : Function.Injective src) (ht : Function.Injective tgt) (h' : ∀ k k', src k ≠ tgt k')
    (hP : ∀ k, P (GS.cx (coef k) (pairEmb (src k) (tgt k) (h k)))) :
    LayerGood P (mLayer src tgt coef h) := by
  refine ⟨fun g hg => ?_, mLayer_pairwise src tgt coef h hs ht h'⟩
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  exact hP k

lemma LayerGood_ccLayer {κ : Type} [Fintype κ] [DecidableEq κ] (P : GS F N → Prop)
    (src1 src2 tgt : κ → N) (coef : κ → F)
    (h12 : ∀ k, src1 k ≠ src2 k) (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k)
    (hs1 : Function.Injective src1) (hs2 : Function.Injective src2) (ht : Function.Injective tgt)
    (h12' : ∀ k k', src1 k ≠ src2 k') (h1' : ∀ k k', src1 k ≠ tgt k')
    (h2' : ∀ k k', src2 k ≠ tgt k')
    (hP : ∀ k, P (GS.ccx (coef k) (tripEmb (src1 k) (src2 k) (tgt k) (h12 k) (h1 k) (h2 k)))) :
    LayerGood P (ccLayer src1 src2 tgt coef h12 h1 h2) := by
  refine ⟨fun g hg => ?_, ccLayer_pairwise src1 src2 tgt coef h12 h1 h2 hs1 hs2 ht h12' h1' h2'⟩
  obtain ⟨k, rfl⟩ := (mem_ccLayer _ _ _ _ _ _ _ _).1 hg
  exact hP k

lemma LayerGood_hcStage {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} (P : GS F N → Prop)
    (hP : ∀ (a : F) (e : Fin 2 ↪ N), P (GS.cx a e))
    (R : ι × Cube L ↪ N) (k : Fin L) (b : Bool) (coef : F) :
    LayerGood P (hcStage R k b coef) :=
  LayerGood_mLayer P _ _ _ _ (stSrc_inj R k b) (stTgt_inj R k b) (st_ne R k b) (fun _ => hP _ _)

lemma LayerGood_stageN {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} (P : GS F N → Prop)
    (hP : ∀ (a : F) (e : Fin 2 ↪ N), P (GS.cx a e))
    (R : ι × Cube L ↪ N) (b : Bool) (coef : F) (k : ℕ) :
    LayerGood P (stageN R b coef k) := by
  unfold stageN; split_ifs
  · exact LayerGood_hcStage P hP R _ b coef
  · exact ⟨fun g hg => by simp at hg, by simp⟩

lemma initLayer_good {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (G : Gate F (I ⊕ A) Empty → Prop) (hG : ∀ v, G (Gate.init false v)) :
    (∀ g ∈ (initLayer (ancList : List (I ⊕ A)) : List (Gate F (I ⊕ A) Empty)), G g) ∧
      (initLayer (ancList : List (I ⊕ A)) : List (Gate F (I ⊕ A) Empty)).Pairwise
        (fun g h => Disjoint g.qudits h.qudits) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · simp only [initLayer, List.mem_map] at hg
    obtain ⟨v, _, rfl⟩ := hg
    exact hG v
  · unfold initLayer ancList
    rw [List.map_map]
    apply pairwise_toList_map
    intro a b hab
    simp only [Function.comp, Gate.qudits, Finset.disjoint_singleton]
    intro h; exact hab (Sum.inr_injective h)

end Uses

section LayerActs
variable {N : Type} [DecidableEq N] {κ : Type} [Fintype κ] [DecidableEq κ]

lemma mLayer_act (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k)
    (h' : ∀ k k', src k ≠ tgt k') (y : N → F) (v : N) :
    layerAct (mLayer src tgt coef h) y v =
      y v + ∑ k, if v = tgt k then coef k * y (src k) else 0 := by
  rw [layerAct_formula _ (mLayer_NoCT src tgt coef h h')]
  show y v + delta _ y v = _
  rw [mLayer_delta]

lemma ccLayer_act (src1 src2 tgt : κ → N) (coef : κ → F) (h12 : ∀ k, src1 k ≠ src2 k)
    (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k)
    (h1' : ∀ k k', src1 k ≠ tgt k') (h2' : ∀ k k', src2 k ≠ tgt k') (y : N → F) (v : N) :
    layerAct (ccLayer src1 src2 tgt coef h12 h1 h2) y v =
      y v + ∑ k, if v = tgt k then coef k * y (src1 k) * y (src2 k) else 0 := by
  rw [layerAct_formula _ (ccLayer_NoCT src1 src2 tgt coef h12 h1 h2 h1' h2')]
  show y v + delta _ y v = _
  rw [ccLayer_delta]

lemma mLayer_avoid (S : N → Prop) (src tgt : κ → N) (coef : κ → F) (h : ∀ k, src k ≠ tgt k)
    (hs : ∀ k, ¬ S (src k)) (ht : ∀ k, ¬ S (tgt k)) :
    ∀ g ∈ mLayer src tgt coef h, (∀ c, g.ctrl c → ¬ S c) ∧ ¬ S g.tgt := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  refine ⟨fun c hc => ?_, ht k⟩
  simp only [GS.ctrl, pairEmb, Function.Embedding.coeFn_mk] at hc
  rw [hc]; exact hs k

lemma ccLayer_avoid (S : N → Prop) (src1 src2 tgt : κ → N) (coef : κ → F)
    (h12 : ∀ k, src1 k ≠ src2 k) (h1 : ∀ k, src1 k ≠ tgt k) (h2 : ∀ k, src2 k ≠ tgt k)
    (hs1 : ∀ k, ¬ S (src1 k)) (hs2 : ∀ k, ¬ S (src2 k)) (ht : ∀ k, ¬ S (tgt k)) :
    ∀ g ∈ ccLayer src1 src2 tgt coef h12 h1 h2, (∀ c, g.ctrl c → ¬ S c) ∧ ¬ S g.tgt := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_ccLayer _ _ _ _ _ _ _ _).1 hg
  refine ⟨fun c hc => ?_, ht k⟩
  simp only [GS.ctrl, tripEmb, Function.Embedding.coeFn_mk] at hc
  rcases hc with hc | hc <;> rw [hc]
  · exact hs1 k
  · exact hs2 k

lemma fanList_LayersOK {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℕ} (S : N → Prop)
    (R : ι × Cube L ↪ N) (hR : ∀ p, ¬ S (R p)) (b : Bool) (coef : F) (K : ℕ) :
    LayersOK (fanList R b coef K) S := by
  intro Ly hLy
  simp only [fanList, List.mem_map] at hLy
  obtain ⟨k, _, rfl⟩ := hLy
  refine ⟨stageN_NoCT R b coef k, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := stageN_mem R b coef k g hg
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := h1 c hc; rw [← hp]; exact hR p
  · obtain ⟨p, hp⟩ := h2; rw [← hp]; exact hR p

lemma LayersOK_append (xs ys : List (List (GS F N))) (S : N → Prop)
    (hx : LayersOK xs S) (hy : LayersOK ys S) : LayersOK (xs ++ ys) S := by
  intro L hL
  rcases List.mem_append.1 hL with h | h
  · exact hx L h
  · exact hy L h

lemma LayersOK_single (Ly : List (GS F N)) (S : N → Prop) (h1 : NoCT Ly)
    (h2 : ∀ g ∈ Ly, (∀ c, g.ctrl c → ¬ S c) ∧ ¬ S g.tgt) : LayersOK [Ly] S := by
  intro L hL
  rw [List.mem_singleton] at hL
  subst hL; exact ⟨h1, h2⟩

end LayerActs

section TraceChar
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma exp_mod (a p : ℕ) (hp : p ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h3 : a % p + p * (a / p) = a := Nat.mod_add_div a p
  have h4 : (((a % p : ℕ) : ℂ)) + (p : ℂ) * ((a / p : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast h3
  have h5 : 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ) +
        ((a / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← h4]
    field_simp
  rw [h5, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma traceChar_add (x y : F) : traceChar F (x + y) = traceChar F x * traceChar F y := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  unfold traceChar
  rw [map_add, ZMod.val_add, exp_mod _ _ (Fact.out : (ringChar F).Prime).ne_zero,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma traceChar_zero : traceChar F 0 = 1 := by
  unfold traceChar
  simp

lemma traceChar_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    traceChar F (∑ i ∈ s, f i) = ∏ i ∈ s, traceChar F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, traceChar_add, ih]

end TraceChar

section Tower
variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']

/-- The normalized trace value, as a function of the characteristic. -/
noncomputable def trv (K : Type) [Field K] [Fintype K] (p : ℕ) (hp : CharP K p) (u : K) : ℂ :=
  letI := ZMod.algebra K p
  ((Algebra.trace (ZMod p) K u).val : ℂ) / (p : ℂ)

lemma trv_congr (K : Type) [Field K] [Fintype K] (p q : ℕ) (h : p = q) (hp : CharP K p)
    (hq : CharP K q) (u : K) : trv K p hp u = trv K q hq u := by
  subst h; rfl

lemma traceChar_eq_trv (K : Type) [Field K] [Fintype K] [DecidableEq K] (u : K) :
    traceChar K u = Complex.exp (2 * Real.pi * Complex.I * trv K (ringChar K) (ringChar.charP K) u) := by
  unfold traceChar trv
  congr 1
  ring

lemma trv_tower (p : ℕ) [hp : Fact p.Prime] (h1 : CharP F p) (h2 : CharP F' p) (u : F') :
    trv F' p h2 u = trv F p h1 (Algebra.trace F F' u) := by
  unfold trv
  letI i1 : Algebra (ZMod p) F := ZMod.algebra F p
  letI i2 : Algebra (ZMod p) F' := ZMod.algebra F' p
  have hst : IsScalarTower (ZMod p) F F' := IsScalarTower.of_algebraMap_eq (fun c => by
    have := RingHom.ext_zmod (algebraMap (ZMod p) F') ((algebraMap F F').comp (algebraMap (ZMod p) F))
    exact congr_fun (congr_arg DFunLike.coe this) c)
  have f1 : Module.Free (ZMod p) F := Module.Free.of_divisionRing (ZMod p) F
  have f2 : Module.Free F F' := Module.Free.of_divisionRing F F'
  have g1 : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have g2 : Module.Finite F F' := Module.Finite.of_finite
  have key : Algebra.trace (ZMod p) F (Algebra.trace F F' u) = Algebra.trace (ZMod p) F' u :=
    @Algebra.trace_trace (ZMod p) F F' _ _ _ i1 i2 _ hst f1 g1 f2 g2 u
  rw [key]

theorem traceChar_tower (u : F') : traceChar F' u = traceChar F (Algebra.trace F F' u) := by
  rw [traceChar_eq_trv, traceChar_eq_trv]
  have hpF : ringChar F = ringChar F' := Algebra.ringChar_eq F F'
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have h2 : CharP F' (ringChar F) := by rw [hpF]; exact ringChar.charP F'
  have h : trv F' (ringChar F') (ringChar.charP F') u =
      trv F (ringChar F) (ringChar.charP F) (Algebra.trace F F' u) := by
    rw [trv_congr F' (ringChar F') (ringChar F) hpF.symm _ h2]
    exact trv_tower (ringChar F) (ringChar.charP F) h2 u
  rw [h]

end Tower

section GPost
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

lemma fold_cls_gen {N M : Type} [Fintype N] [DecidableEq N] (cls : List (List (GS F N)))
    (ζ : M → ℂ) (X0 : Op F N) :
    (cls.map (fun gs => gs.map (GS.toGate (M := M)))).foldl (fun X gs => layerSup gs ζ X) X0 =
      basisMapOp (cRun cls) * X0 * (basisMapOp (cRun cls))ᴴ := by
  induction cls generalizing X0 with
  | nil =>
    have h0 : cRun ([] : List (List (GS F N))) = id := rfl
    rw [h0, bm_id]; simp
  | cons gs cls ih =>
    rw [List.map_cons, List.foldl_cons, layerSup_map, ih]
    have hc : cRun (gs :: cls) = cRun cls ∘ layerAct gs := by
      funext y; simp [cRun, List.foldl_cons]
    rw [hc, ← bm_mul_bm, Matrix.conjTranspose_mul]
    show basisMapOp (cRun cls) * (basisMapOp (layerAct gs) * (X0 * (basisMapOp (layerAct gs))ᴴ)) *
      (basisMapOp (cRun cls))ᴴ = _
    simp only [Matrix.mul_assoc]

lemma conj_single_apply {N : Type} [Fintype N] [DecidableEq N] (U : Matrix (N → F) (N → F) ℂ)
    (a b y y' : N → F) :
    (U * Matrix.single a b (1:ℂ) * Uᴴ) y y' = U y a * star (U y' b) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [Finset.sum_eq_zero]
    · simp
    · intro w _; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gpost (spec : List (Gate F (I ⊕ A) Empty)) (W : Matrix (I ⊕ A → F) (I ⊕ A → F) ℂ)
    (hW : ∀ ζ, layerSup spec ζ = sandwich W Wᴴ) (cls : List (List (GS F (I ⊕ A))))
    (V : Matrix (I → F) (I → F) ℂ)
    (hV : ∀ (x : I → F) (y : I ⊕ A → F), (basisMapOp (cRun cls) * W) y (Sum.elim x 0) =
      if y ∘ Sum.inr = 0 then V (y ∘ Sum.inl) x else 0) (ζ : Empty → ℂ) :
    (mkCircuit (initLayer ancList :: spec :: cls.map (fun gs => gs.map GS.toGate))).postRun ζ =
      sandwich V Vᴴ := by
  apply supOp_ext; intro x x'
  unfold Circuit.postRun
  erw [ofLiouville_single]
  ext c c'
  simp only [Matrix.of_apply]
  show ptraceTo Function.Embedding.inl ((List.finRange _).foldl
    (fun X t => layerSup ((initLayer ancList :: spec :: cls.map (fun gs => gs.map GS.toGate)).get t) ζ X)
    (embedZero Function.Embedding.inl (Matrix.single x x' 1))) c c' = _
  rw [fold_finRange, embedZero_inl_single, List.foldl_cons, initAnc_single,
    if_pos (by rw [Sum.elim_comp_inr, Sum.elim_comp_inr]), List.foldl_cons, hW, fold_cls_gen]
  simp only [Sum.elim_comp_inl]
  have hS : basisMapOp (cRun cls) * (sandwich W Wᴴ) (Matrix.single (Sum.elim x 0) (Sum.elim x' 0) 1) *
      (basisMapOp (cRun cls))ᴴ = (basisMapOp (cRun cls) * W) *
        Matrix.single (Sum.elim x 0) (Sum.elim x' 0) 1 * (basisMapOp (cRun cls) * W)ᴴ := by
    show basisMapOp (cRun cls) * (W * (Matrix.single (Sum.elim x 0) (Sum.elim x' 0) 1 * Wᴴ)) *
      (basisMapOp (cRun cls))ᴴ = _
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hS]
  simp only [ptraceTo, Matrix.of_apply, conj_single_apply, hV]
  rw [Finset.sum_eq_single (Sum.elim c 0), Finset.sum_eq_single (Sum.elim c' 0)]
  · simp only [comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, if_true, true_and]
    rw [if_pos (fun v hv => by obtain ⟨k, rfl⟩ := (not_mem_range_inl v).1 hv; rfl)]
    rw [show (sandwich V Vᴴ) (Matrix.single x x' 1) = V * Matrix.single x x' 1 * Vᴴ from by
      show V * (Matrix.single x x' 1 * Vᴴ) = _; rw [Matrix.mul_assoc]]
    rw [conj_single_apply]
  · intro y' _ hy'
    by_cases h1 : (Sum.elim c 0 : I ⊕ A → F) ∘ Function.Embedding.inl = c ∧
        y' ∘ Function.Embedding.inl = c' ∧ ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) →
          (Sum.elim c 0 : I ⊕ A → F) v = y' v
    · rw [if_pos h1]
      have hy'0 : ¬ (y' ∘ Sum.inr = 0) := by
        intro h0; apply hy'; funext v; cases v with
        | inl i => exact congr_fun h1.2.1 i
        | inr k => exact congr_fun h0 k
      rw [if_neg hy'0]; simp
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero; intro y' _
    by_cases h1 : y ∘ Function.Embedding.inl = c ∧
        y' ∘ Function.Embedding.inl = c' ∧ ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ A) →
          y v = y' v
    · rw [if_pos h1]
      have hy0 : ¬ (y ∘ Sum.inr = 0) := by
        intro h0; apply hy; funext v; cases v with
        | inl i => exact congr_fun h1.1 i
        | inr k => exact congr_fun h0 k
      rw [if_neg hy0]; simp
    · rw [if_neg h1]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gwf (spec : List (Gate F (I ⊕ A) Empty)) (cls : List (List (Gate F (I ⊕ A) Empty))) :
    (mkCircuit (initLayer ancList :: spec :: cls)).IsWellFormed :=
  ⟨Nat.succ_pos _, fun ζ => appliesInit_anc ζ⟩

end GPost

section RegLin
variable {N : Type} [Fintype N] [DecidableEq N]

def zc {L : ℕ} : Cube L := fun _ => false

lemma eq_zc_iff {L : ℕ} (s : Cube L) : s = zc ↔ ∀ j, s j = false := by
  constructor
  · rintro rfl j; rfl
  · intro h; funext j; exact h j

def coefA {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) (p : Fin m × Fin n) : F :=
  A (fun j' => if p.1 = j' then 1 else 0) p.2

/-- Registers for a linear-add program. -/
structure LinRegs (N : Type) (m n Lf Lg : ℕ) where
  src : Fin m ↪ N
  tgt : Fin n ↪ N
  Rc : Fin m × Cube Lf ↪ N
  Rd : Fin n × Cube Lg ↪ N
  binN : Fin n ↪ Cube Lf
  binM : Fin m ↪ Cube Lg
  hsc : ∀ i p, src i ≠ Rc p
  hsd : ∀ i p, src i ≠ Rd p
  hcd : ∀ p q, Rc p ≠ Rd q
  hts : ∀ j i, tgt j ≠ src i
  htc : ∀ j p, tgt j ≠ Rc p
  htd : ∀ j p, tgt j ≠ Rd p

variable {m n Lf Lg : ℕ} (R : LinRegs N m n Lf Lg) (A : (Fin m → F) →ₗ[F] (Fin n → F))

lemma LinRegs.F0_ne (i i' : Fin m) : R.src i ≠ R.Rc (i', zc) := R.hsc _ _
lemma LinRegs.P_ne (p p' : Fin m × Fin n) : R.Rc (p.1, R.binN p.2) ≠ R.Rd (p'.2, R.binM p'.1) :=
  R.hcd _ _
lemma LinRegs.Add_ne (j j' : Fin n) : R.Rd (j, zc) ≠ R.tgt j' := (R.htd _ _).symm

noncomputable def gF0 : List (GS F N) :=
  mLayer R.src (fun i => R.Rc (i, zc)) (fun _ => (1 : F)) (fun i => R.F0_ne i i)
noncomputable def gP : List (GS F N) :=
  mLayer (fun p : Fin m × Fin n => R.Rc (p.1, R.binN p.2)) (fun p => R.Rd (p.2, R.binM p.1))
    (coefA A) (fun p => R.P_ne p p)
noncomputable def gAdd : List (GS F N) :=
  mLayer (fun j : Fin n => R.Rd (j, zc)) R.tgt (fun _ => (1 : F)) (fun j => R.Add_ne j j)

noncomputable def fwdG : List (List (GS F N)) :=
  [gF0 R] ++ fanList R.Rc true 1 Lf ++ [gP R A] ++ fanList R.Rd false 1 Lg

noncomputable def progG : List (List (GS F N)) :=
  fwdG R A ++ [gAdd R] ++ ((fwdG R A).map (fun L => L.map GS.neg)).reverse

def LinRegs.S (v : N) : Prop := ∃ j, v = R.tgt j

lemma fwdG_ok : LayersOK (fwdG R A) R.S := by
  unfold fwdG
  refine LayersOK_append _ _ _ (LayersOK_append _ _ _ (LayersOK_append _ _ _ ?_ ?_) ?_) ?_
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ R.F0_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · rintro i ⟨j, hj⟩; exact R.hts j i hj.symm
    · rintro i ⟨j, hj⟩; exact R.htc j _ hj.symm
  · exact fanList_LayersOK _ _ (fun p ⟨j, hj⟩ => R.htc j p hj.symm) _ _ _
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ R.P_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · rintro p ⟨j, hj⟩; exact R.htc j _ hj.symm
    · rintro p ⟨j, hj⟩; exact R.htd j _ hj.symm
  · exact fanList_LayersOK _ _ (fun p ⟨j, hj⟩ => R.htd j p hj.symm) _ _ _

lemma gAdd_NoCT : NoCT (gAdd R : List (GS F N)) := mLayer_NoCT _ _ _ _ R.Add_ne

lemma gAdd_tgt : ∀ g ∈ (gAdd R : List (GS F N)), R.S g.tgt := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  exact ⟨k, rfl⟩

lemma fwdG_root (y : N → F) (hc : ∀ p, y (R.Rc p) = 0) (hd : ∀ p, y (R.Rd p) = 0) (j : Fin n) :
    cRun (fwdG R A) y (R.Rd (j, zc)) = A (y ∘ R.src) j := by
  unfold fwdG
  rw [cRun_append, cRun_append, cRun_append]
  have hy1c : ∀ i s, cRun [gF0 R] y (R.Rc (i, s)) =
      if (∀ j, s j = false) then y (R.src i) else 0 := by
    intro i s
    show layerAct (gF0 R) y _ = _
    unfold gF0
    rw [mLayer_act _ _ _ _ R.F0_ne, hc, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun i : Fin m => R.Rc (i, zc)) (fun a b h => by
        have := R.Rc.injective h; simpa using this) _ i]
      simp
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro i' h; apply hs
      exact (Prod.mk.inj (R.Rc.injective h)).2
  have hy1d : ∀ p, cRun [gF0 R] y (R.Rd p) = 0 := by
    intro p
    show layerAct (gF0 R) y _ = _
    unfold gF0
    rw [mLayer_act _ _ _ _ R.F0_ne]
    rw [sum_ite_off _ _ _ (fun i h => R.hcd _ _ h.symm), add_zero, hd]
  have hy2c : ∀ i s, cRun (fanList R.Rc true 1 Lf) (cRun [gF0 R] y) (R.Rc (i, s)) = y (R.src i) :=
    fun i s => fanOut_full R.Rc (fun i => y (R.src i)) _ hy1c i s
  have hy2d : ∀ p, cRun (fanList R.Rc true 1 Lf) (cRun [gF0 R] y) (R.Rd p) = 0 := by
    intro p
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => R.hcd _ _ hq), hy1d]
  have hy3 : ∀ s', cRun [gP R A] (cRun (fanList R.Rc true 1 Lf) (cRun [gF0 R] y)) (R.Rd (j, s')) =
      ∑ i : Fin m, if s' = R.binM i then coefA A (i, j) * y (R.src i) else 0 := by
    intro s'
    show layerAct (gP R A) _ _ = _
    unfold gP
    rw [mLayer_act _ _ _ _ R.P_ne, hy2d, zero_add]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single j]
    · by_cases hs : s' = R.binM i
      · rw [if_pos (by rw [hs]), if_pos hs, hy2c]
      · rw [if_neg (fun h => hs (Prod.mk.inj (R.Rd.injective h)).2), if_neg hs]
    · intro j' _ hj'
      rw [if_neg]
      intro h; exact hj' (Prod.mk.inj (R.Rd.injective h)).1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (zc : Cube Lg) = (fun _ => false) from rfl, fanIn_full]
  simp only [hy3]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [LinearMap.pi_apply_eq_sum_univ A (y ∘ R.src), Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  simp [coefA, mul_comm]

theorem progG_run (y : N → F) (hc : ∀ p, y (R.Rc p) = 0) (hd : ∀ p, y (R.Rd p) = 0) :
    cRun (progG R A) y = fun v => y v + ∑ j, if v = R.tgt j then A (y ∘ R.src) j else 0 := by
  classical
  unfold progG
  rw [conj_run _ _ _ (fwdG_ok R A) (gAdd_tgt R) (gAdd_NoCT R)]
  funext v
  simp only [override]
  by_cases hv : R.S v
  · rw [if_pos hv]
    obtain ⟨j, rfl⟩ := hv
    unfold gAdd
    rw [mLayer_act _ _ _ _ R.Add_ne]
    rw [sum_ite_inj (fun j : Fin n => R.tgt j) R.tgt.injective _ j,
      sum_ite_inj (fun j : Fin n => R.tgt j) R.tgt.injective _ j]
    rw [cRun_frame _ _ (fwdG_ok R A) _ _ ⟨j, rfl⟩, one_mul, fwdG_root R A y hc hd]
  · rw [if_neg hv, sum_ite_off _ _ _ (fun j h => hv ⟨j, h⟩), add_zero]

end RegLin

section RegBil
variable {N : Type} [Fintype N] [DecidableEq N]

def coefB {m₁ m₂ n : ℕ} (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))
    (q : Fin m₁ × Fin m₂ × Fin n) : F :=
  B (fun j' => if q.1 = j' then 1 else 0) (fun j' => if q.2.1 = j' then 1 else 0) q.2.2

lemma bilin_expand {m₁ m₂ n : ℕ} (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))
    (x1 : Fin m₁ → F) (x2 : Fin m₂ → F) (j : Fin n) :
    B x1 x2 j = ∑ i : Fin m₁, ∑ k : Fin m₂, coefB B (i, k, j) * x1 i * x2 k := by
  rw [LinearMap.pi_apply_eq_sum_univ B x1]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [LinearMap.smul_apply, LinearMap.pi_apply_eq_sum_univ (B _) x2]
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  simp [coefB]; ring

structure BilRegs (N : Type) (m₁ m₂ n L1 L2 L3 : ℕ) where
  src1 : Fin m₁ ↪ N
  src2 : Fin m₂ ↪ N
  tgt : Fin n ↪ N
  R1 : Fin m₁ × Cube L1 ↪ N
  R2 : Fin m₂ × Cube L2 ↪ N
  R3 : Fin n × Cube L3 ↪ N
  bin1 : Fin m₂ × Fin n ↪ Cube L1
  bin2 : Fin m₁ × Fin n ↪ Cube L2
  bin3 : Fin m₁ × Fin m₂ ↪ Cube L3
  hs1R1 : ∀ i p, src1 i ≠ R1 p
  hs2R2 : ∀ k p, src2 k ≠ R2 p
  hs2R1 : ∀ k p, src2 k ≠ R1 p
  h12 : ∀ p q, R1 p ≠ R2 q
  h13 : ∀ p q, R1 p ≠ R3 q
  h23 : ∀ p q, R2 p ≠ R3 q
  ht1 : ∀ j i, tgt j ≠ src1 i
  ht2 : ∀ j k, tgt j ≠ src2 k
  htR1 : ∀ j p, tgt j ≠ R1 p
  htR2 : ∀ j p, tgt j ≠ R2 p
  htR3 : ∀ j p, tgt j ≠ R3 p

variable {m₁ m₂ n L1 L2 L3 : ℕ} (R : BilRegs N m₁ m₂ n L1 L2 L3)
  (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))

lemma BilRegs.ne12 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R.R1 (q.1, R.bin1 (q.2.1, q.2.2)) ≠ R.R2 (q'.2.1, R.bin2 (q'.1, q'.2.2)) := R.h12 _ _
lemma BilRegs.ne1 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R.R1 (q.1, R.bin1 (q.2.1, q.2.2)) ≠ R.R3 (q'.2.2, R.bin3 (q'.1, q'.2.1)) := R.h13 _ _
lemma BilRegs.ne2 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R.R2 (q.2.1, R.bin2 (q.1, q.2.2)) ≠ R.R3 (q'.2.2, R.bin3 (q'.1, q'.2.1)) := R.h23 _ _

noncomputable def bF1 : List (GS F N) :=
  mLayer R.src1 (fun i => R.R1 (i, zc)) (fun _ => (1 : F)) (fun i => R.hs1R1 i _)
noncomputable def bF2 : List (GS F N) :=
  mLayer R.src2 (fun k => R.R2 (k, zc)) (fun _ => (1 : F)) (fun k => R.hs2R2 k _)
noncomputable def bP : List (GS F N) :=
  ccLayer (fun q : Fin m₁ × Fin m₂ × Fin n => R.R1 (q.1, R.bin1 (q.2.1, q.2.2)))
    (fun q => R.R2 (q.2.1, R.bin2 (q.1, q.2.2))) (fun q => R.R3 (q.2.2, R.bin3 (q.1, q.2.1)))
    (coefB B) (fun q => R.ne12 q q) (fun q => R.ne1 q q) (fun q => R.ne2 q q)
noncomputable def bAdd : List (GS F N) :=
  mLayer (fun j : Fin n => R.R3 (j, zc)) R.tgt (fun _ => (1 : F)) (fun j => (R.htR3 j _).symm)

noncomputable def fwdBG : List (List (GS F N)) :=
  [bF1 R] ++ fanList R.R1 true 1 L1 ++ [bF2 R] ++ fanList R.R2 true 1 L2 ++ [bP R B] ++
    fanList R.R3 false 1 L3

noncomputable def progB : List (List (GS F N)) :=
  fwdBG R B ++ [bAdd R] ++ ((fwdBG R B).map (fun L => L.map GS.neg)).reverse

def BilRegs.S (v : N) : Prop := ∃ j, v = R.tgt j

lemma fwdBG_ok : LayersOK (fwdBG R B) R.S := by
  unfold fwdBG
  refine LayersOK_append _ _ _ (LayersOK_append _ _ _ (LayersOK_append _ _ _
    (LayersOK_append _ _ _ (LayersOK_append _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ (fun i i' => R.hs1R1 i _))
      (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · rintro i ⟨j, hj⟩; exact R.ht1 j i hj.symm
    · rintro i ⟨j, hj⟩; exact R.htR1 j _ hj.symm
  · exact fanList_LayersOK _ _ (fun p ⟨j, hj⟩ => R.htR1 j p hj.symm) _ _ _
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ (fun k k' => R.hs2R2 k _))
      (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · rintro i ⟨j, hj⟩; exact R.ht2 j i hj.symm
    · rintro i ⟨j, hj⟩; exact R.htR2 j _ hj.symm
  · exact fanList_LayersOK _ _ (fun p ⟨j, hj⟩ => R.htR2 j p hj.symm) _ _ _
  · refine LayersOK_single _ _ (ccLayer_NoCT _ _ _ _ _ _ _ R.ne1 R.ne2)
      (ccLayer_avoid _ _ _ _ _ _ _ _ ?_ ?_ ?_)
    · rintro q ⟨j, hj⟩; exact R.htR1 j _ hj.symm
    · rintro q ⟨j, hj⟩; exact R.htR2 j _ hj.symm
    · rintro q ⟨j, hj⟩; exact R.htR3 j _ hj.symm
  · exact fanList_LayersOK _ _ (fun p ⟨j, hj⟩ => R.htR3 j p hj.symm) _ _ _

lemma bAdd_NoCT : NoCT (bAdd R : List (GS F N)) :=
  mLayer_NoCT _ _ _ _ (fun j j' => (R.htR3 _ _).symm)

lemma bAdd_tgt : ∀ g ∈ (bAdd R : List (GS F N)), R.S g.tgt := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  exact ⟨k, rfl⟩

end RegBil

section RegBil2
variable {N : Type} [Fintype N] [DecidableEq N]
variable {m₁ m₂ n L1 L2 L3 : ℕ} (R : BilRegs N m₁ m₂ n L1 L2 L3)
  (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))

lemma fwdBG_root (y : N → F) (h1 : ∀ p, y (R.R1 p) = 0) (h2 : ∀ p, y (R.R2 p) = 0)
    (h3 : ∀ p, y (R.R3 p) = 0) (j : Fin n) :
    cRun (fwdBG R B) y (R.R3 (j, zc)) = B (y ∘ R.src1) (y ∘ R.src2) j := by
  unfold fwdBG
  simp only [cRun_append]
  have hy1a : ∀ i s, cRun [bF1 R] y (R.R1 (i, s)) =
      if (∀ j, s j = false) then y (R.src1 i) else 0 := by
    intro i s
    show layerAct (bF1 R) y _ = _
    unfold bF1
    rw [mLayer_act _ _ _ _ (fun i i' => R.hs1R1 i _), h1, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun i : Fin m₁ => R.R1 (i, zc)) (fun a b h => by
        have := R.R1.injective h; simpa using this) _ i]
      simp
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro i' h; apply hs
      exact (Prod.mk.inj (R.R1.injective h)).2
  have hy1o : ∀ v, (∀ i, v ≠ R.R1 (i, zc)) → cRun [bF1 R] y v = y v := by
    intro v hv
    show layerAct (bF1 R) y _ = _
    unfold bF1
    rw [mLayer_act _ _ _ _ (fun i i' => R.hs1R1 i _), sum_ite_off _ _ _ hv, add_zero]
  have hy2a : ∀ i s, cRun (fanList R.R1 true 1 L1) (cRun [bF1 R] y) (R.R1 (i, s)) = y (R.src1 i) :=
    fun i s => fanOut_full R.R1 (fun i => y (R.src1 i)) _ hy1a i s
  have hy2o : ∀ v, v ∉ Set.range R.R1 → (∀ i, v ≠ R.R1 (i, zc)) →
      cRun (fanList R.R1 true 1 L1) (cRun [bF1 R] y) v = y v := by
    intro v hv hv'
    rw [fanList_off _ _ _ _ _ _ hv, hy1o v hv']
  generalize hY2 : cRun (fanList R.R1 true 1 L1) (cRun [bF1 R] y) = Y2 at hy2a hy2o ⊢
  have hy3b : ∀ k s, cRun [bF2 R] Y2 (R.R2 (k, s)) =
      if (∀ j, s j = false) then y (R.src2 k) else 0 := by
    intro k s
    show layerAct (bF2 R) Y2 _ = _
    unfold bF2
    rw [mLayer_act _ _ _ _ (fun k k' => R.hs2R2 k _)]
    rw [hy2o _ (fun ⟨q, hq⟩ => R.h12 _ _ hq) (fun i h => R.h12 _ _ h.symm), h2, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun k : Fin m₂ => R.R2 (k, zc)) (fun a b h => by
        have := R.R2.injective h; simpa using this) _ k]
      rw [hy2o _ (fun ⟨q, hq⟩ => R.hs2R1 _ _ hq.symm) (fun i h => R.hs2R1 _ _ h)]
      simp
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro k' h; apply hs
      exact (Prod.mk.inj (R.R2.injective h)).2
  have hy3o : ∀ v, (∀ k, v ≠ R.R2 (k, zc)) → cRun [bF2 R] Y2 v = Y2 v := by
    intro v hv
    show layerAct (bF2 R) Y2 _ = _
    unfold bF2
    rw [mLayer_act _ _ _ _ (fun k k' => R.hs2R2 k _), sum_ite_off _ _ _ hv, add_zero]
  generalize hY3 : cRun [bF2 R] Y2 = Y3 at hy3b hy3o ⊢
  have hy4b : ∀ k s, cRun (fanList R.R2 true 1 L2) Y3 (R.R2 (k, s)) = y (R.src2 k) :=
    fun k s => fanOut_full R.R2 (fun k => y (R.src2 k)) _ hy3b k s
  have hy4a : ∀ i s, cRun (fanList R.R2 true 1 L2) Y3 (R.R1 (i, s)) = y (R.src1 i) := by
    intro i s
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => R.h12 _ _ hq.symm),
      hy3o _ (fun k h => R.h12 _ _ h), hy2a]
  have hy4c : ∀ p, cRun (fanList R.R2 true 1 L2) Y3 (R.R3 p) = 0 := by
    intro p
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => R.h23 _ _ hq),
      hy3o _ (fun k h => R.h23 _ _ h.symm),
      hy2o _ (fun ⟨q, hq⟩ => R.h13 _ _ hq) (fun i h => R.h13 _ _ h.symm), h3]
  generalize hY4 : cRun (fanList R.R2 true 1 L2) Y3 = Y4 at hy4a hy4b hy4c ⊢
  have hy5 : ∀ s', cRun [bP R B] Y4 (R.R3 (j, s')) =
      ∑ i : Fin m₁, ∑ k : Fin m₂, if s' = R.bin3 (i, k) then
        coefB B (i, k, j) * y (R.src1 i) * y (R.src2 k) else 0 := by
    intro s'
    show layerAct (bP R B) Y4 _ = _
    unfold bP
    rw [ccLayer_act _ _ _ _ _ _ _ R.ne1 R.ne2, hy4c, zero_add]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single j]
    · by_cases hs : s' = R.bin3 (i, k)
      · rw [if_pos (by rw [hs]), if_pos hs, hy4a, hy4b]
      · rw [if_neg (fun h => hs (Prod.mk.inj (R.R3.injective h)).2), if_neg hs]
    · intro j' _ hj'
      rw [if_neg]
      intro h; exact hj' (Prod.mk.inj (R.R3.injective h)).1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (zc : Cube L3) = (fun _ => false) from rfl, fanIn_full]
  simp only [hy5]
  rw [Finset.sum_comm]
  apply Eq.symm
  rw [bilin_expand]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp]

theorem progB_run (y : N → F) (h1 : ∀ p, y (R.R1 p) = 0) (h2 : ∀ p, y (R.R2 p) = 0)
    (h3 : ∀ p, y (R.R3 p) = 0) :
    cRun (progB R B) y = fun v => y v +
      ∑ j, if v = R.tgt j then B (y ∘ R.src1) (y ∘ R.src2) j else 0 := by
  classical
  unfold progB
  rw [conj_run _ _ _ (fwdBG_ok R B) (bAdd_tgt R) (bAdd_NoCT R)]
  funext v
  simp only [override]
  by_cases hv : R.S v
  · rw [if_pos hv]
    obtain ⟨j, rfl⟩ := hv
    unfold bAdd
    rw [mLayer_act _ _ _ _ (fun j j' => (R.htR3 _ _).symm)]
    rw [sum_ite_inj (fun j : Fin n => R.tgt j) R.tgt.injective _ j,
      sum_ite_inj (fun j : Fin n => R.tgt j) R.tgt.injective _ j]
    rw [cRun_frame _ _ (fwdBG_ok R B) _ _ ⟨j, rfl⟩, one_mul, fwdBG_root R B y h1 h2 h3]
  · rw [if_neg hv, sum_ite_off _ _ _ (fun j h => hv ⟨j, h⟩), add_zero]

end RegBil2

section Common74
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F']

noncomputable def binEmb (n L : ℕ) (h : n ≤ 2 ^ L) : Fin n ↪ Cube L :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using h))

lemma phiOp_sandwich {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) (V : Matrix (A → F) (A → F) ℂ) (ρ : Op F A) :
    phiOp e (sandwich V Vᴴ ρ) =
      sandwich (Matrix.reindex e e V) (Matrix.reindex e e V)ᴴ (phiOp e ρ) := by
  show Matrix.reindex e e (V * (ρ * Vᴴ)) =
    Matrix.reindex e e V * (Matrix.reindex e e ρ * (Matrix.reindex e e V)ᴴ)
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix]

lemma reindex_bm {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) (f : (A → F) → (A → F)) :
    Matrix.reindex e e (basisMapOp f) = basisMapOp (e ∘ f ∘ e.symm) := by
  ext w w'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, bm_apply, Function.comp]
  congr 1
  apply propext
  rw [Equiv.symm_apply_eq]

lemma hV_perm {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (cls : List (List (GS F (I ⊕ A)))) (f : (I → F) → (I → F))
    (hf : ∀ x, cRun cls (Sum.elim x 0) = Sum.elim (f x) 0) (x : I → F) (y : I ⊕ A → F) :
    (basisMapOp (cRun cls) * (1 : Matrix (I ⊕ A → F) (I ⊕ A → F) ℂ)) y (Sum.elim x 0) =
      if y ∘ Sum.inr = 0 then basisMapOp f (y ∘ Sum.inl) x else 0 := by
  rw [Matrix.mul_one, bm_apply, hf, bm_apply]
  have : y = Sum.elim (f x) 0 ↔ (y ∘ Sum.inr = 0 ∧ y ∘ Sum.inl = f x) := by
    rw [eq_comm, elim_zero_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, fun c => congr_fun h1 c⟩
  by_cases h1 : y ∘ Sum.inr = 0
  · rw [if_pos h1]
    by_cases h2 : y ∘ Sum.inl = f x
    · rw [if_pos (this.2 ⟨h1, h2⟩), if_pos h2]
    · rw [if_neg (fun h => h2 (this.1 h).2), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (this.1 h).1)]

lemma layerSup_nil {N M : Type} [Fintype N] [DecidableEq N] (ζ : M → ℂ) :
    layerSup ([] : List (Gate F N M)) ζ = sandwich 1 (1 : Matrix (N → F) (N → F) ℂ)ᴴ := by
  apply LinearMap.ext; intro ρ
  show ρ = 1 * (ρ * (1 : Matrix (N → F) (N → F) ℂ)ᴴ)
  simp

end Common74

section CaseCX
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

/-- The statement of Lemma 7.4 for one gate. -/
def Good74 (G : SimGate F') : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
    (Q : Circuit F N (Σ _ : Fin G.arity, Fin κ) (Σ _ : Fin G.arity, Fin κ) M T),
    Q.IsWellFormed ∧ Q.UsesGateSet IsGateNoCF ∧
    (Fintype.card N : ℝ) ≤ 16 * (κ : ℝ) ^ 3 ∧ (T : ℝ) ≤ 32 * Real.logb 2 κ + 250 ∧
    ∀ (ζ : M → ℂ) (ρ : Op F (Σ _ : Fin G.arity, Fin κ)),
      phiOp (phiLabels (Fin G.arity) φ) (Q.postRun ζ ρ) =
        G.sup (phiOp (phiLabels (Fin G.arity) φ) ρ)

abbrev LA (κ : ℕ) := (Fin κ × Cube (Nat.clog 2 κ)) ⊕ (Cube (Nat.clog 2 κ) × Fin κ)

/-- Registers of the `CX` simulation. -/
noncomputable def regsCX (κ : ℕ) : LinRegs ((Σ _ : Fin 2, Fin κ) ⊕ LA κ) κ κ (Nat.clog 2 κ) (Nat.clog 2 κ) where
  src := ⟨fun k => Sum.inl ⟨0, k⟩, fun a b h => by simpa using h⟩
  tgt := ⟨fun k => Sum.inl ⟨1, k⟩, fun a b h => by simpa using h⟩
  Rc := ⟨fun p => Sum.inr (Sum.inl p), fun a b h => by simpa using h⟩
  Rd := ⟨fun p => Sum.inr (Sum.inr (p.2, p.1)), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1⟩
  binN := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  binM := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  hsc := fun i p h => Sum.inl_ne_inr h
  hsd := fun i p h => Sum.inl_ne_inr h
  hcd := fun p q h => Sum.inl_ne_inr (Sum.inr.inj h)
  hts := fun j i h => by have := congr_arg Sigma.fst (Sum.inl.inj h); simp at this
  htc := fun j p h => Sum.inl_ne_inr h
  htd := fun j p h => Sum.inl_ne_inr h

@[simp] lemma regsCX_src (κ : ℕ) (k : Fin κ) : (regsCX κ).src k = Sum.inl ⟨0, k⟩ := rfl
@[simp] lemma regsCX_tgt (κ : ℕ) (k : Fin κ) : (regsCX κ).tgt k = Sum.inl ⟨1, k⟩ := rfl

/-- `x ↦ φ⁻¹(a φ(x))`. -/
noncomputable def mulMap (a : F') : (Fin κ → F) →ₗ[F] (Fin κ → F) :=
  φ.symm.toLinearMap ∘ₗ (LinearMap.mulLeft F a) ∘ₗ φ.toLinearMap

/-- The basis map computed by the `CX` simulation. -/
noncomputable def fCX (a : F') (x : (Σ _ : Fin 2, Fin κ) → F) : (Σ _ : Fin 2, Fin κ) → F :=
  fun v => x v + ∑ j : Fin κ, if v = ⟨1, j⟩ then mulMap φ a (fun k => x ⟨0, k⟩) j else 0

lemma progCX_run (a : F') (x : (Σ _ : Fin 2, Fin κ) → F) :
    cRun (progG (regsCX κ) (mulMap φ a)) (Sum.elim x 0) = Sum.elim (fCX φ a x) 0 := by
  rw [progG_run _ _ _ (fun p => rfl) (fun p => rfl)]
  funext v
  simp only [regsCX_tgt]
  have hsrc : ((Sum.elim x 0 : (Σ _ : Fin 2, Fin κ) ⊕ LA κ → F) ∘ (regsCX κ).src) =
      fun k => x ⟨0, k⟩ := rfl
  rw [hsrc]
  rcases v with u | c
  · simp only [Sum.elim_inl, fCX]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    by_cases h : u = ⟨1, j⟩
    · subst h; simp
    · have h' : ¬ (Sum.inl u : (Σ _ : Fin 2, Fin κ) ⊕ LA κ) = Sum.inl ⟨1, j⟩ :=
        fun e => h (Sum.inl_injective e)
      simp only [h', h, if_false]
  · simp only [Sum.elim_inr, Pi.zero_apply, zero_add]
    apply Finset.sum_eq_zero; intro j _
    simp

lemma phiLabels_apply {b : ℕ} (y : (Σ _ : Fin b, Fin κ) → F) (i : Fin b) :
    phiLabels (Fin b) φ y i = φ (fun k => y ⟨i, k⟩) := rfl

lemma phiLabels_symm_apply {b : ℕ} (w : Fin b → F') (i : Fin b) (k : Fin κ) :
    (phiLabels (Fin b) φ).symm w ⟨i, k⟩ = φ.symm (w i) k := rfl

lemma conj_fCX (a : F') :
    phiLabels (Fin 2) φ ∘ fCX φ a ∘ (phiLabels (Fin 2) φ).symm = cxF a := by
  funext w i
  simp only [Function.comp, phiLabels_apply, fCX, phiLabels_symm_apply]
  fin_cases i
  · simp only [Fin.zero_eta, cxF]
    have : ∀ k : Fin κ, (∑ j : Fin κ, if (⟨0, k⟩ : Σ _ : Fin 2, Fin κ) = ⟨1, j⟩ then
        mulMap φ a (fun k => φ.symm (w 0) k) j else 0) = 0 := by
      intro k; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by simp)]
    simp only [this, add_zero]
    simp
  · simp only [Fin.mk_one, cxF, if_true]
    have : ∀ k : Fin κ, (∑ j : Fin κ, if (⟨1, k⟩ : Σ _ : Fin 2, Fin κ) = ⟨1, j⟩ then
        mulMap φ a (fun k => φ.symm (w 0) k) j else 0) = mulMap φ a (fun k => φ.symm (w 0) k) k := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; rw [if_neg (by simp [Ne.symm hj])]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [this]
    have e1 : (fun k => φ.symm (w 1) k + mulMap φ a (fun k => φ.symm (w 0) k) k) =
        φ.symm (w 1) + mulMap φ a (φ.symm (w 0)) := rfl
    rw [e1, map_add]
    simp [mulMap, add_comm]

end CaseCX

section Bounds

lemma clog_le_logb (n : ℕ) (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) h
    have h2 : ((2:ℝ) ^ (Nat.clog 2 n).pred) < (n : ℝ) := by exact_mod_cast h1
    have h3 : Real.logb 2 ((2:ℝ) ^ (Nat.clog 2 n).pred) < Real.logb 2 n :=
      Real.logb_lt_logb (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
    have h4 : ((Nat.clog 2 n).pred : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega)]; simp
    linarith
  · have : n = 1 := by omega
    subst this; simp

lemma pow_clog_lt (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hc : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have h1 : 2 ^ (Nat.clog 2 n).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) h
    have : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    omega
  · have : n = 1 := by omega
    subst this; simp

end Bounds

section CaseCX2
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

lemma progG_length {N : Type} [Fintype N] [DecidableEq N] {m n Lf Lg : ℕ}
    (R : LinRegs N m n Lf Lg) (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    (progG R A).length = 2 * (Lf + Lg + 2) + 1 := by
  simp only [progG, fwdG, List.length_append, List.length_reverse, List.length_map,
    List.length_singleton, fanList_length]
  ring

lemma progG_good {N : Type} [Fintype N] [DecidableEq N] {m n Lf Lg : ℕ}
    (R : LinRegs N m n Lf Lg) (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    ∀ L ∈ progG R A, LayerGood (fun _ => True) L := by
  have hf : ∀ L ∈ fwdG R A, LayerGood (fun _ => True) L := by
    intro L hL
    unfold fwdG at hL
    simp only [List.mem_append, List.mem_singleton] at hL
    rcases hL with ((rfl | hL) | rfl) | hL
    · exact LayerGood_mLayer _ _ _ _ _ R.src.injective
        (fun a b h => (Prod.mk.inj (R.Rc.injective h)).1) R.F0_ne (fun k => trivial)
    · simp only [fanList, List.mem_map] at hL
      obtain ⟨k, _, rfl⟩ := hL
      exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
    · refine LayerGood_mLayer _ _ _ _ _ (fun a b h => ?_) (fun a b h => ?_) R.P_ne
        (fun k => trivial)
      · have h1 := Prod.mk.inj (R.Rc.injective h)
        exact Prod.ext h1.1 (R.binN.injective h1.2)
      · have h1 := Prod.mk.inj (R.Rd.injective h)
        exact Prod.ext (R.binM.injective h1.2) h1.1
    · simp only [fanList, List.mem_map] at hL
      obtain ⟨k, _, rfl⟩ := hL
      exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
  intro L hL
  unfold progG at hL
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_map] at hL
  rcases hL with (hL | rfl) | ⟨L0, hL0, rfl⟩
  · exact hf L hL
  · exact LayerGood_mLayer _ _ _ _ _ (fun a b h => (Prod.mk.inj (R.Rd.injective h)).1)
      R.tgt.injective R.Add_ne (fun k => trivial)
  · exact LayerGood_neg _ (fun _ _ => trivial) L0 (hf L0 hL0)

lemma gs_noCF {N : Type} [Fintype N] [DecidableEq N] (g : GS F N) :
    IsGateNoCF (g.toGate : Gate F N Empty) := by
  cases g <;> trivial

lemma uses_of_good {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (spec : List (Gate F (I ⊕ A) Empty)) (hs : (∀ g ∈ spec, IsGateNoCF g) ∧
      spec.Pairwise (fun g h => Disjoint g.qudits h.qudits))
    (cls : List (List (GS F (I ⊕ A)))) (hc : ∀ L ∈ cls, LayerGood (fun _ => True) L) :
    (mkCircuit (initLayer ancList :: spec :: cls.map (fun gs => gs.map GS.toGate))).UsesGateSet
      IsGateNoCF := by
  apply mkCircuit_uses
  intro L hL
  simp only [List.mem_cons, List.mem_map] at hL
  rcases hL with rfl | rfl | ⟨L0, hL0, rfl⟩
  · exact initLayer_good _ (fun v => trivial)
  · exact hs
  · refine ⟨fun g hg => ?_, (hc L0 hL0).2⟩
    obtain ⟨g0, _, rfl⟩ := List.mem_map.1 hg
    exact gs_noCF g0

lemma card_NCX (κ : ℕ) : Fintype.card ((Σ _ : Fin 2, Fin κ) ⊕ LA κ) =
    2 * κ + (κ * 2 ^ Nat.clog 2 κ + 2 ^ Nat.clog 2 κ * κ) := by
  simp [LA, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun]

lemma bound_card (κ L : ℕ) (hκ : 1 ≤ κ) (hL : 2 ^ L < 2 * κ) (c : ℕ) (hc : c ≤ 3) :
    ((c * κ + (κ * 2 ^ L + 2 ^ L * κ) : ℕ) : ℝ) ≤ 16 * (κ : ℝ) ^ 3 := by
  have hk : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have h1' : ((2:ℝ) ^ L) ≤ 2 * κ := by exact_mod_cast hL.le
  have hc' : (c : ℝ) ≤ 3 := by exact_mod_cast hc
  push_cast
  have e1 : (κ : ℝ) * 2 ^ L ≤ κ * (2 * κ) := mul_le_mul_of_nonneg_left h1' (by positivity)
  have e0 : (κ : ℝ) ≤ κ ^ 2 := by nlinarith
  have e3 : (κ : ℝ) ^ 2 ≤ κ ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (κ : ℝ))]
  have e2 : (κ : ℝ) ≤ κ ^ 3 := le_trans e0 e3
  nlinarith

noncomputable def LsCX (a : F') : List (List (Gate F ((Σ _ : Fin 2, Fin κ) ⊕ LA κ) Empty)) :=
  initLayer ancList :: [] :: (progG (regsCX κ) (mulMap φ a)).map (fun gs => gs.map GS.toGate)

lemma cx_post (a : F') (ζ : Empty → ℂ) (ρ : Op F (Σ _ : Fin 2, Fin κ)) :
    phiOp (phiLabels (Fin 2) φ) ((mkCircuit (LsCX φ a)).postRun ζ ρ) =
      AdvFTQC.Gadgets.sandwich (gateCX a) (gateCX a)ᴴ (phiOp (phiLabels (Fin 2) φ) ρ) := by
  unfold LsCX
  rw [gpost [] 1 (fun ζ => layerSup_nil ζ) _ (basisMapOp (fCX φ a))
    (hV_perm _ _ (progCX_run φ a)) ζ]
  rw [phiOp_sandwich, reindex_bm, conj_fCX, gateCX_eq]

theorem case_cx (hκ : 1 ≤ κ) (a : F') : Good74 φ (SimGate.cx a) := by
  refine ⟨(Σ _ : Fin 2, Fin κ) ⊕ LA κ, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsCX φ a),
    gwf _ _, uses_of_good _ ⟨fun g hg => absurd hg List.not_mem_nil, List.Pairwise.nil⟩ _
      (progG_good _ _), ?_, ?_, fun ζ ρ => cx_post φ a ζ ρ⟩
  · rw [card_NCX]
    exact bound_card κ _ hκ (pow_clog_lt κ hκ) 2 (by norm_num)
  · simp only [LsCX, List.length_cons, List.length_map, progG_length]
    have h1 := clog_le_logb κ hκ
    have h0 : 0 ≤ Real.logb 2 (κ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hκ)
    push_cast
    linarith

end CaseCX2

section CaseCCX
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

abbrev BA (κ : ℕ) := ((Fin κ × Cube (Nat.clog 2 (κ * κ))) ⊕ (Fin κ × Cube (Nat.clog 2 (κ * κ)))) ⊕
  (Cube (Nat.clog 2 (κ * κ)) × Fin κ)

instance instDecEqBA (κ : ℕ) : DecidableEq (BA κ) :=
  inferInstanceAs (DecidableEq (((Fin κ × (Fin (Nat.clog 2 (κ * κ)) → Bool)) ⊕
    (Fin κ × (Fin (Nat.clog 2 (κ * κ)) → Bool))) ⊕ ((Fin (Nat.clog 2 (κ * κ)) → Bool) × Fin κ)))
instance instFintypeBA (κ : ℕ) : Fintype (BA κ) :=
  inferInstanceAs (Fintype (((Fin κ × (Fin (Nat.clog 2 (κ * κ)) → Bool)) ⊕
    (Fin κ × (Fin (Nat.clog 2 (κ * κ)) → Bool))) ⊕ ((Fin (Nat.clog 2 (κ * κ)) → Bool) × Fin κ)))
instance instDecEqNCCX (κ : ℕ) : DecidableEq ((Σ _ : Fin 3, Fin κ) ⊕ BA κ) :=
  inferInstanceAs (DecidableEq ((Σ _ : Fin 3, Fin κ) ⊕ BA κ))
instance instFintypeNCCX (κ : ℕ) : Fintype ((Σ _ : Fin 3, Fin κ) ⊕ BA κ) :=
  inferInstanceAs (Fintype ((Σ _ : Fin 3, Fin κ) ⊕ BA κ))

noncomputable def binEmb2 (κ : ℕ) : Fin κ × Fin κ ↪ Cube (Nat.clog 2 (κ * κ)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_fun] using Nat.le_pow_clog (by norm_num) (κ * κ)))

noncomputable def regsCCX (κ : ℕ) :
    BilRegs ((Σ _ : Fin 3, Fin κ) ⊕ BA κ) κ κ κ (Nat.clog 2 (κ * κ)) (Nat.clog 2 (κ * κ))
      (Nat.clog 2 (κ * κ)) where
  src1 := ⟨fun k => Sum.inl ⟨0, k⟩, fun a b h => by simpa using h⟩
  src2 := ⟨fun k => Sum.inl ⟨1, k⟩, fun a b h => by simpa using h⟩
  tgt := ⟨fun k => Sum.inl ⟨2, k⟩, fun a b h => by simpa using h⟩
  R1 := ⟨fun p => Sum.inr (Sum.inl (Sum.inl p)), fun a b h => by simpa using h⟩
  R2 := ⟨fun p => Sum.inr (Sum.inl (Sum.inr p)), fun a b h => by simpa using h⟩
  R3 := ⟨fun p => Sum.inr (Sum.inr (p.2, p.1)), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1⟩
  bin1 := binEmb2 κ
  bin2 := binEmb2 κ
  bin3 := binEmb2 κ
  hs1R1 := fun i p h => Sum.inl_ne_inr h
  hs2R2 := fun i p h => Sum.inl_ne_inr h
  hs2R1 := fun i p h => Sum.inl_ne_inr h
  h12 := fun p q h => Sum.inl_ne_inr (Sum.inl.inj (Sum.inr.inj h))
  h13 := fun p q h => Sum.inl_ne_inr (Sum.inr.inj h)
  h23 := fun p q h => Sum.inl_ne_inr (Sum.inr.inj h)
  ht1 := fun j i h => by have := congr_arg Sigma.fst (Sum.inl.inj h); simp at this
  ht2 := fun j i h => by have := congr_arg Sigma.fst (Sum.inl.inj h); simp at this
  htR1 := fun j p h => Sum.inl_ne_inr h
  htR2 := fun j p h => Sum.inl_ne_inr h
  htR3 := fun j p h => Sum.inl_ne_inr h

@[simp] lemma regsCCX_src1 (κ : ℕ) (k : Fin κ) : (regsCCX κ).src1 k = Sum.inl ⟨0, k⟩ := rfl
@[simp] lemma regsCCX_src2 (κ : ℕ) (k : Fin κ) : (regsCCX κ).src2 k = Sum.inl ⟨1, k⟩ := rfl
@[simp] lemma regsCCX_tgt (κ : ℕ) (k : Fin κ) : (regsCCX κ).tgt k = Sum.inl ⟨2, k⟩ := rfl

/-- `(x₁, x₂) ↦ φ⁻¹(a φ(x₁) φ(x₂))`. -/
noncomputable def mulMap2 (a : F') : (Fin κ → F) →ₗ[F] (Fin κ → F) →ₗ[F] (Fin κ → F) :=
  LinearMap.mk₂ F (fun x1 x2 => φ.symm (a * φ x1 * φ x2))
    (fun x1 y1 x2 => by rw [map_add, mul_add, add_mul, map_add])
    (fun c x1 x2 => by
      rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul])
    (fun x1 x2 y2 => by rw [map_add, mul_add, map_add])
    (fun c x1 x2 => by
      rw [map_smul, mul_smul_comm, map_smul])

noncomputable def fCCX (a : F') (x : (Σ _ : Fin 3, Fin κ) → F) : (Σ _ : Fin 3, Fin κ) → F :=
  fun v => x v + ∑ j : Fin κ, if v = ⟨2, j⟩ then
    mulMap2 φ a (fun k => x ⟨0, k⟩) (fun k => x ⟨1, k⟩) j else 0

lemma progCCX_run (a : F') (x : (Σ _ : Fin 3, Fin κ) → F) :
    cRun (progB (regsCCX κ) (mulMap2 φ a)) (Sum.elim x 0) = Sum.elim (fCCX φ a x) 0 := by
  rw [progB_run _ _ _ (fun p => rfl) (fun p => rfl) (fun p => rfl)]
  funext v
  simp only [regsCCX_tgt]
  have hs1 : ((Sum.elim x 0 : (Σ _ : Fin 3, Fin κ) ⊕ BA κ → F) ∘ (regsCCX κ).src1) =
      fun k => x ⟨0, k⟩ := rfl
  have hs2 : ((Sum.elim x 0 : (Σ _ : Fin 3, Fin κ) ⊕ BA κ → F) ∘ (regsCCX κ).src2) =
      fun k => x ⟨1, k⟩ := rfl
  rw [hs1, hs2]
  rcases v with u | c
  · simp only [Sum.elim_inl, fCCX]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    by_cases h : u = ⟨2, j⟩
    · subst h; simp
    · have h' : ¬ (Sum.inl u : (Σ _ : Fin 3, Fin κ) ⊕ BA κ) = Sum.inl ⟨2, j⟩ :=
        fun e => h (Sum.inl_injective e)
      simp only [h', h, if_false]
  · simp only [Sum.elim_inr, Pi.zero_apply, zero_add]
    apply Finset.sum_eq_zero; intro j _
    simp

lemma conj_fCCX (a : F') :
    phiLabels (Fin 3) φ ∘ fCCX φ a ∘ (phiLabels (Fin 3) φ).symm = ccxF a := by
  funext w i
  simp only [Function.comp, phiLabels_apply, fCCX, phiLabels_symm_apply]
  have hz : ∀ (i : Fin 3) (hi : i ≠ 2) (k : Fin κ), (∑ j : Fin κ,
      if (⟨i, k⟩ : Σ _ : Fin 3, Fin κ) = ⟨2, j⟩ then
        mulMap2 φ a (fun k => φ.symm (w 0) k) (fun k => φ.symm (w 1) k) j else 0) = 0 := by
    intro i hi k; apply Finset.sum_eq_zero; intro j _
    rw [if_neg]; intro h; exact hi (congr_arg Sigma.fst h)
  fin_cases i
  · simp only [Fin.zero_eta, ccxF]
    simp only [hz 0 (by decide), add_zero]
    simp
  · simp only [Fin.mk_one, ccxF]
    simp only [hz 1 (by decide), add_zero]
    simp
  · simp only [Fin.reduceFinMk, ccxF]
    have h2 : ∀ k : Fin κ, (∑ j : Fin κ, if (⟨2, k⟩ : Σ _ : Fin 3, Fin κ) = ⟨2, j⟩ then
        mulMap2 φ a (fun k => φ.symm (w 0) k) (fun k => φ.symm (w 1) k) j else 0) =
          mulMap2 φ a (fun k => φ.symm (w 0) k) (fun k => φ.symm (w 1) k) k := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; rw [if_neg (by simp [Ne.symm hj])]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h2]
    have e1 : (fun k => φ.symm (w 2) k +
        mulMap2 φ a (fun k => φ.symm (w 0) k) (fun k => φ.symm (w 1) k) k) =
        φ.symm (w 2) + mulMap2 φ a (φ.symm (w 0)) (φ.symm (w 1)) := rfl
    rw [e1, map_add]
    simp [mulMap2, add_comm]

end CaseCCX

section CaseCCX2
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

lemma progB_length {N : Type} [Fintype N] [DecidableEq N] {m₁ m₂ n L1 L2 L3 : ℕ}
    (R : BilRegs N m₁ m₂ n L1 L2 L3) (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F)) :
    (progB R B).length = 2 * (L1 + L2 + L3 + 3) + 1 := by
  simp only [progB, fwdBG, List.length_append, List.length_reverse, List.length_map,
    List.length_singleton, fanList_length]
  ring

lemma progB_good {N : Type} [Fintype N] [DecidableEq N] {m₁ m₂ n L1 L2 L3 : ℕ}
    (R : BilRegs N m₁ m₂ n L1 L2 L3) (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F)) :
    ∀ L ∈ progB R B, LayerGood (fun _ => True) L := by
  have hf : ∀ L ∈ fwdBG R B, LayerGood (fun _ => True) L := by
    intro L hL
    unfold fwdBG at hL
    simp only [List.mem_append, List.mem_singleton] at hL
    rcases hL with ((((rfl | hL) | rfl) | hL) | rfl) | hL
    · exact LayerGood_mLayer _ _ _ _ _ R.src1.injective
        (fun a b h => (Prod.mk.inj (R.R1.injective h)).1) (fun i i' => R.hs1R1 i _)
        (fun k => trivial)
    · simp only [fanList, List.mem_map] at hL
      obtain ⟨k, _, rfl⟩ := hL
      exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
    · exact LayerGood_mLayer _ _ _ _ _ R.src2.injective
        (fun a b h => (Prod.mk.inj (R.R2.injective h)).1) (fun i i' => R.hs2R2 i _)
        (fun k => trivial)
    · simp only [fanList, List.mem_map] at hL
      obtain ⟨k, _, rfl⟩ := hL
      exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
    · refine LayerGood_ccLayer _ _ _ _ _ _ _ _ (fun a b h => ?_) (fun a b h => ?_)
        (fun a b h => ?_) R.ne12 R.ne1 R.ne2 (fun k => trivial)
      · have h1 := Prod.mk.inj (R.R1.injective h)
        have h2 := Prod.mk.inj (R.bin1.injective h1.2)
        exact Prod.ext h1.1 (Prod.ext h2.1 h2.2)
      · have h1 := Prod.mk.inj (R.R2.injective h)
        have h2 := Prod.mk.inj (R.bin2.injective h1.2)
        exact Prod.ext h2.1 (Prod.ext h1.1 h2.2)
      · have h1 := Prod.mk.inj (R.R3.injective h)
        have h2 := Prod.mk.inj (R.bin3.injective h1.2)
        exact Prod.ext h2.1 (Prod.ext h2.2 h1.1)
    · simp only [fanList, List.mem_map] at hL
      obtain ⟨k, _, rfl⟩ := hL
      exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
  intro L hL
  unfold progB at hL
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_map] at hL
  rcases hL with (hL | rfl) | ⟨L0, hL0, rfl⟩
  · exact hf L hL
  · exact LayerGood_mLayer _ _ _ _ _ (fun a b h => (Prod.mk.inj (R.R3.injective h)).1)
      R.tgt.injective (fun j j' => (R.htR3 _ _).symm) (fun k => trivial)
  · exact LayerGood_neg _ (fun _ _ => trivial) L0 (hf L0 hL0)

noncomputable def LsCCX (a : F') : List (List (Gate F ((Σ _ : Fin 3, Fin κ) ⊕ BA κ) Empty)) :=
  initLayer ancList :: [] :: (progB (regsCCX κ) (mulMap2 φ a)).map (fun gs => gs.map GS.toGate)

lemma ccx_post (a : F') (ζ : Empty → ℂ) (ρ : Op F (Σ _ : Fin 3, Fin κ)) :
    phiOp (phiLabels (Fin 3) φ) ((mkCircuit (LsCCX φ a)).postRun ζ ρ) =
      AdvFTQC.Gadgets.sandwich (gateCCX a) (gateCCX a)ᴴ (phiOp (phiLabels (Fin 3) φ) ρ) := by
  unfold LsCCX
  rw [gpost [] 1 (fun ζ => layerSup_nil ζ) _ (basisMapOp (fCCX φ a))
    (hV_perm _ _ (progCCX_run φ a)) ζ]
  rw [phiOp_sandwich, reindex_bm, conj_fCCX, gateCCX_eq]

lemma card_NCCX (κ : ℕ) : Fintype.card ((Σ _ : Fin 3, Fin κ) ⊕ BA κ) =
    3 * κ + ((κ * 2 ^ Nat.clog 2 (κ * κ) + κ * 2 ^ Nat.clog 2 (κ * κ)) +
      2 ^ Nat.clog 2 (κ * κ) * κ) := by
  simp [BA, instFintypeNCCX, instFintypeBA, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fun]

theorem case_ccx (hκ : 1 ≤ κ) (a : F') : Good74 φ (SimGate.ccx a) := by
  refine ⟨(Σ _ : Fin 3, Fin κ) ⊕ BA κ, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsCCX φ a),
    gwf _ _, uses_of_good _ ⟨fun g hg => absurd hg List.not_mem_nil, List.Pairwise.nil⟩ _
      (progB_good _ _), ?_, ?_, fun ζ ρ => ccx_post φ a ζ ρ⟩
  · rw [card_NCCX]
    have hκ2 : 1 ≤ κ * κ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1 := pow_clog_lt (κ * κ) hκ2
    have hk : (1:ℝ) ≤ κ := by exact_mod_cast hκ
    have h1' : ((2:ℝ) ^ Nat.clog 2 (κ * κ)) ≤ 2 * (κ * κ) := by exact_mod_cast h1.le
    push_cast
    have e1 : (κ : ℝ) * 2 ^ Nat.clog 2 (κ * κ) ≤ κ * (2 * (κ * κ)) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have e0 : (κ : ℝ) ≤ κ ^ 3 := by
      have : (κ:ℝ) ≤ κ ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (κ : ℝ))]
    nlinarith
  · simp only [LsCCX, List.length_cons, List.length_map, progB_length]
    have hκ2 : 1 ≤ κ * κ := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1 := clog_le_logb (κ * κ) hκ2
    have h0 : 0 ≤ Real.logb 2 (κ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hκ)
    have hk0 : (κ : ℝ) ≠ 0 := by have : (1:ℝ) ≤ κ := by exact_mod_cast hκ
                                 linarith
    push_cast at h1
    rw [Real.logb_mul hk0 hk0] at h1
    push_cast
    linarith

end CaseCCX2

section PlaceMat
variable {N : Type} [Fintype N] [DecidableEq N]

open Classical in
/-- `U ⊗ I` as a matrix: `U` on the qudits `e`, identity elsewhere. -/
noncomputable def placeMat {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N)
    (U : Matrix (X → F) (X → F) ℂ) : Matrix (N → F) (N → F) ℂ :=
  Matrix.of fun y x => if (∀ v, v ∉ Set.range e → y v = x v) then U (y ∘ e) (x ∘ e) else 0

lemma sandwich_single_apply (U : Matrix (N → F) (N → F) ℂ) (x x' y y' : N → F) :
    sandwich U Uᴴ (Matrix.single x x' (1:ℂ)) y y' = U y x * star (U y' x') := by
  rw [show sandwich U Uᴴ (Matrix.single x x' 1) = U * Matrix.single x x' 1 * Uᴴ from by
    show U * (Matrix.single x x' 1 * Uᴴ) = _; rw [Matrix.mul_assoc], conj_single_apply]

lemma placeSup_mat {X : Type} [Fintype X] [DecidableEq X] (e : X ↪ N)
    (U : Matrix (X → F) (X → F) ℂ) :
    placeSup e (sandwich U Uᴴ) = sandwich (placeMat e U) (placeMat e U)ᴴ := by
  classical
  apply supOp_ext; intro x x'
  unfold placeSup
  erw [ofLiouville_single]
  ext y y'
  rw [sandwich_single_apply]
  simp only [Matrix.of_apply, liouville, sandwich_single_apply, placeMat]
  by_cases h1 : ∀ v, v ∉ Set.range e → y v = x v
  · by_cases h2 : ∀ v, v ∉ Set.range e → y' v = x' v
    · rw [if_pos (fun v hv => ⟨h1 v hv, h2 v hv⟩), if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 (fun v hv => (h v hv).2)), if_neg h2]; simp
  · rw [if_neg (fun h => h1 (fun v hv => (h v hv).1)), if_neg h1]; simp

lemma layerSup_mats {M : Type} (gs : List (Gate F N M)) (ζ : M → ℂ)
    (mat : Gate F N M → Matrix (N → F) (N → F) ℂ)
    (h : ∀ g ∈ gs, g.sup ζ = sandwich (mat g) (mat g)ᴴ) :
    layerSup gs ζ = sandwich ((gs.map mat).foldr (· * ·) 1) ((gs.map mat).foldr (· * ·) 1)ᴴ := by
  induction gs with
  | nil => exact layerSup_nil ζ
  | cons g gs ih =>
    show g.sup ζ ∘ₗ layerSup gs ζ = _
    rw [h g List.mem_cons_self, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    apply LinearMap.ext; intro ρ
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply]
    show mat g * ((_ * (ρ * _ᴴ)) * (mat g)ᴴ) = (mat g * _) * (ρ * (mat g * _)ᴴ)
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

end PlaceMat

section CaseX
variable {N : Type} [Fintype N] [DecidableEq N]

@[simp] lemma unitEmb_apply' (v : N) (u : Unit) : unitEmb v u = v := rfl

lemma placeMat_gateX (v : N) (c : F) :
    placeMat (unitEmb v) (gateX c) = basisMapOp (fun x w => x w + if w = v then c else 0) := by
  ext y x
  simp only [placeMat, Matrix.of_apply, gateX, bm_apply, range_unitEmb]
  by_cases h : y = fun w => x w + if w = v then c else 0
  · rw [if_pos h]
    subst h
    rw [if_pos (fun w hw => by simp [hw])]
    simp [Function.comp]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext w
      by_cases hw : w = v
      · subst hw; simp only [if_true]; exact h2
      · rw [if_neg hw, add_zero]; exact h1 w hw
    · rfl
    · rfl

def shiftL (l : List (F × N)) (x : N → F) : N → F :=
  fun w => x w + (l.map (fun p => if w = p.2 then p.1 else 0)).sum

lemma xGates_sup (l : List (F × N)) (ζ : Empty → ℂ) :
    layerSup (l.map (fun p => (Gate.pauliX p.1 p.2 : Gate F N Empty))) ζ =
      sandwich (basisMapOp (shiftL l)) (basisMapOp (shiftL l))ᴴ := by
  induction l with
  | nil =>
    have : shiftL ([] : List (F × N)) = id := by funext x w; simp [shiftL]
    rw [this, bm_id]; exact layerSup_nil ζ
  | cons p l ih =>
    show (Gate.pauliX p.1 p.2 : Gate F N Empty).sup ζ ∘ₗ layerSup _ ζ = _
    rw [ih]
    show placeSup (unitEmb p.2) (sandwich (gateX p.1) (gateX p.1)ᴴ) ∘ₗ _ = _
    rw [placeSup_mat, placeMat_gateX, sandwich_bm_comp]
    have hs : (fun x w => x w + if w = p.2 then p.1 else 0) ∘ shiftL l = shiftL (p :: l) := by
      funext x w; simp only [shiftL, Function.comp, List.map_cons, List.sum_cons]; ring
    rw [hs]

end CaseX

lemma hV_bm {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (g : (I ⊕ A → F) → (I ⊕ A → F)) (f : (I → F) → (I → F))
    (hg : ∀ x, g (Sum.elim x 0) = Sum.elim (f x) 0) (x : I → F) (y : I ⊕ A → F) :
    (basisMapOp (cRun ([] : List (List (GS F (I ⊕ A))))) * basisMapOp g) y (Sum.elim x 0) =
      if y ∘ Sum.inr = 0 then basisMapOp f (y ∘ Sum.inl) x else 0 := by
  have h0 : cRun ([] : List (List (GS F (I ⊕ A)))) = id := rfl
  rw [h0, bm_id, Matrix.one_mul, bm_apply, hg, bm_apply]
  have : y = Sum.elim (f x) 0 ↔ (y ∘ Sum.inr = 0 ∧ y ∘ Sum.inl = f x) := by
    rw [eq_comm, elim_zero_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, fun c => congr_fun h1 c⟩
  by_cases h1 : y ∘ Sum.inr = 0
  · rw [if_pos h1]
    by_cases h2 : y ∘ Sum.inl = f x
    · rw [if_pos (this.2 ⟨h1, h2⟩), if_pos h2]
    · rw [if_neg (fun h => h2 (this.1 h).2), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (this.1 h).1)]

section CaseX2
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

noncomputable def xList (a : F') : List (F × ((Σ _ : Fin 1, Fin κ) ⊕ Empty)) :=
  (Finset.univ : Finset (Fin κ)).toList.map (fun k => (φ.symm a k, Sum.inl ⟨0, k⟩))

noncomputable def fX (a : F') (x : (Σ _ : Fin 1, Fin κ) → F) : (Σ _ : Fin 1, Fin κ) → F :=
  fun v => x v + φ.symm a v.2

lemma shiftX_run (a : F') (x : (Σ _ : Fin 1, Fin κ) → F) :
    shiftL (xList φ a) (Sum.elim x 0) = Sum.elim (fX φ a x) 0 := by
  funext v
  rcases v with u | e
  · simp only [shiftL, xList, List.map_map, Finset.sum_map_toList, Sum.elim_inl, fX]
    congr 1
    rw [Finset.sum_eq_single u.2]
    · obtain ⟨i, k⟩ := u
      have : i = 0 := Subsingleton.elim _ _
      subst this; simp
    · intro k _ hk
      simp only [Function.comp]
      rw [if_neg]; intro h
      exact hk (by have := Sum.inl_injective h; rw [this])
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact e.elim

lemma conj_fX (a : F') :
    phiLabels (Fin 1) φ ∘ fX φ a ∘ (phiLabels (Fin 1) φ).symm =
      (fun w i => w i + if i = 0 then a else 0) := by
  funext w i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp only [Function.comp, phiLabels_apply, fX, phiLabels_symm_apply, if_true]
  have e1 : (fun k => φ.symm (w 0) k + φ.symm a k) = φ.symm (w 0) + φ.symm a := rfl
  rw [e1, map_add]; simp

noncomputable def LsX (a : F') : List (List (Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) :=
  initLayer ancList :: (xList φ a).map (fun p => (Gate.pauliX p.1 p.2 : Gate F _ Empty)) ::
    ([] : List (List (GS F ((Σ _ : Fin 1, Fin κ) ⊕ Empty)))).map (fun gs => gs.map GS.toGate)

lemma x_post (a : F') (ζ : Empty → ℂ) (ρ : Op F (Σ _ : Fin 1, Fin κ)) :
    phiOp (phiLabels (Fin 1) φ) ((mkCircuit (LsX φ a)).postRun ζ ρ) =
      placeSup (unitEmb (0 : Fin 1)) (sandwich (gateX a) (gateX a)ᴴ)
        (phiOp (phiLabels (Fin 1) φ) ρ) := by
  unfold LsX
  rw [gpost _ _ (fun ζ => xGates_sup _ ζ) [] (basisMapOp (fX φ a))
    (hV_bm _ _ (shiftX_run φ a)) ζ]
  rw [phiOp_sandwich, reindex_bm, conj_fX, placeSup_mat, placeMat_gateX]

end CaseX2

section CaseX3
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

lemma spec_good_single {N : Type} [Fintype N] [DecidableEq N] {α : Type} [Fintype α]
    (s : Finset α) (gate : α → Gate F N Empty) (q : α → N) (hq : Function.Injective q)
    (hg : ∀ a, IsGateNoCF (gate a)) (hqud : ∀ a, (gate a).qudits = {q a}) :
    (∀ g ∈ s.toList.map gate, IsGateNoCF g) ∧
      (s.toList.map gate).Pairwise (fun g h => Disjoint g.qudits h.qudits) := by
  refine ⟨fun g hg' => ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg'; exact hg a
  · apply pairwise_toList_map
    intro a b hab
    rw [hqud, hqud, Finset.disjoint_singleton]
    intro h; exact hab (hq h)

lemma card_N1 (κ : ℕ) : Fintype.card ((Σ _ : Fin 1, Fin κ) ⊕ Empty) = κ := by
  simp [Fintype.card_sum, Fintype.card_sigma]

lemma small_bounds (hκ : 1 ≤ κ) (T : ℕ) (hT : T ≤ 3) :
    (κ : ℝ) ≤ 16 * (κ : ℝ) ^ 3 ∧ (T : ℝ) ≤ 32 * Real.logb 2 κ + 250 := by
  have hk : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have h0 : 0 ≤ Real.logb 2 (κ : ℝ) := Real.logb_nonneg (by norm_num) hk
  have hT' : (T : ℝ) ≤ 3 := by exact_mod_cast hT
  refine ⟨?_, by linarith⟩
  have : (κ:ℝ) ≤ κ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg (κ : ℝ))]

lemma x_uses (a : F') : (mkCircuit (LsX φ a)).UsesGateSet IsGateNoCF := by
  apply uses_of_good _ _ _ (fun L hL => absurd hL List.not_mem_nil)
  have e : (xList φ a).map (fun p => (Gate.pauliX p.1 p.2 : Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) =
      (Finset.univ : Finset (Fin κ)).toList.map
        (fun k => (Gate.pauliX (φ.symm a k) (Sum.inl ⟨0, k⟩) : Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) := by
    simp only [xList, List.map_map]; rfl
  rw [e]
  exact spec_good_single (Finset.univ : Finset (Fin κ)) _
    (fun k => (Sum.inl ⟨0, k⟩ : (Σ _ : Fin 1, Fin κ) ⊕ Empty))
    (fun a b h => by simpa using h) (fun _ => trivial) (fun _ => rfl)

theorem case_x (hκ : 1 ≤ κ) (a : F') : Good74 φ (SimGate.pauliX a) := by
  refine ⟨(Σ _ : Fin 1, Fin κ) ⊕ Empty, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsX φ a), gwf _ _, x_uses φ a, ?_, ?_, fun ζ ρ => x_post φ a ζ ρ⟩
  · rw [card_N1]; exact (small_bounds hκ 2 (by norm_num)).1
  · have := (small_bounds hκ 2 (by norm_num)).2
    simp only [LsX, List.length_cons, List.length_map, List.length_nil]
    norm_num at this ⊢; linarith

end CaseX3

section CaseZ
variable {N : Type} [Fintype N] [DecidableEq N]

lemma placeMat_gateZ (v : N) (c : F) :
    placeMat (unitEmb v) (gateZ c) = Matrix.diagonal (fun x => traceChar F (c * x v)) := by
  ext y x
  simp only [placeMat, Matrix.of_apply, gateZ, Matrix.diagonal_apply, range_unitEmb]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext w
      by_cases hw : w = v
      · subst hw; exact congr_fun h2 ()
      · exact h1 w hw
    · rfl
    · rfl

noncomputable def phaseL (l : List (F × N)) (x : N → F) : ℂ := (l.map (fun p => traceChar F (p.1 * x p.2))).prod

lemma zGates_sup (l : List (F × N)) (ζ : Empty → ℂ) :
    layerSup (l.map (fun p => (Gate.pauliZ p.1 p.2 : Gate F N Empty))) ζ =
      sandwich (Matrix.diagonal (phaseL l)) (Matrix.diagonal (phaseL l))ᴴ := by
  induction l with
  | nil =>
    have : Matrix.diagonal (phaseL ([] : List (F × N))) = 1 := by
      ext y x; simp [phaseL, Matrix.diagonal_apply, Matrix.one_apply]
    rw [this]; exact layerSup_nil ζ
  | cons p l ih =>
    show (Gate.pauliZ p.1 p.2 : Gate F N Empty).sup ζ ∘ₗ layerSup _ ζ = _
    rw [ih]
    show placeSup (unitEmb p.2) (sandwich (gateZ p.1) (gateZ p.1)ᴴ) ∘ₗ _ = _
    rw [placeSup_mat, placeMat_gateZ]
    apply LinearMap.ext; intro ρ
    simp only [LinearMap.comp_apply]
    show Matrix.diagonal _ * ((Matrix.diagonal _ * (ρ * (Matrix.diagonal _)ᴴ)) *
      (Matrix.diagonal _)ᴴ) = Matrix.diagonal _ * (ρ * (Matrix.diagonal _)ᴴ)
    have hd : Matrix.diagonal (fun x => traceChar F (p.1 * x p.2)) * Matrix.diagonal (phaseL l) =
        Matrix.diagonal (phaseL (p :: l)) := by
      rw [Matrix.diagonal_mul_diagonal]; rfl
    rw [← hd, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

end CaseZ

lemma hV_diag {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (D : (I ⊕ A → F) → ℂ) (x : I → F) (y : I ⊕ A → F) :
    (basisMapOp (cRun ([] : List (List (GS F (I ⊕ A))))) * Matrix.diagonal D) y (Sum.elim x 0) =
      if y ∘ Sum.inr = 0 then Matrix.diagonal (fun x => D (Sum.elim x 0)) (y ∘ Sum.inl) x
      else 0 := by
  have h0 : cRun ([] : List (List (GS F (I ⊕ A)))) = id := rfl
  rw [h0, bm_id, Matrix.one_mul, Matrix.diagonal_apply]
  have : y = Sum.elim x 0 ↔ (y ∘ Sum.inr = 0 ∧ y ∘ Sum.inl = x) := by
    rw [eq_comm, elim_zero_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, fun c => congr_fun h1 c⟩
  by_cases h1 : y ∘ Sum.inr = 0
  · rw [if_pos h1, Matrix.diagonal_apply]
    by_cases h2 : y ∘ Sum.inl = x
    · rw [if_pos (this.2 ⟨h1, h2⟩), if_pos h2, this.2 ⟨h1, h2⟩, Sum.elim_comp_inl]
    · rw [if_neg (fun h => h2 (this.1 h).2), if_neg h2]
  · rw [if_neg h1, if_neg (fun h => h1 (this.1 h).1)]

section CaseZ2
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

/-- The coefficients `c_k = tr_{F'/F}(a φ(e_k))`. -/
noncomputable def zc' (a : F') (k : Fin κ) : F :=
  Algebra.trace F F' (a * φ (fun j => if k = j then 1 else 0))

noncomputable def zList (a : F') : List (F × ((Σ _ : Fin 1, Fin κ) ⊕ Empty)) :=
  (Finset.univ : Finset (Fin κ)).toList.map (fun k => (zc' φ a k, Sum.inl ⟨0, k⟩))

lemma trace_lin (a : F') (z : Fin κ → F) :
    Algebra.trace F F' (a * φ z) = ∑ k, zc' φ a k * z k := by
  have := LinearMap.pi_apply_eq_sum_univ
    ((Algebra.trace F F' : F' →ₗ[F] F).comp ((LinearMap.mulLeft F a : F' →ₗ[F] F').comp
      (φ.toLinearMap : (Fin κ → F) →ₗ[F] F'))) z
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
    smul_eq_mul] at this
  rw [this]
  apply Finset.sum_congr rfl; intro k _
  simp [zc', mul_comm]

lemma phaseZ_conj (a : F') (w : Fin 1 → F') :
    phaseL (zList φ a) (Sum.elim ((phiLabels (Fin 1) φ).symm w) 0) = traceChar F' (a * w 0) := by
  rw [traceChar_tower (F := F) (F' := F'), show w 0 = φ (φ.symm (w 0)) by simp, trace_lin,
    traceChar_sum]
  simp only [phaseL, zList, List.map_map, Finset.prod_map_toList]
  apply Finset.prod_congr rfl; intro k _
  simp [Function.comp, phiLabels_symm_apply]

noncomputable def LsZ (a : F') : List (List (Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) :=
  initLayer ancList :: (zList φ a).map (fun p => (Gate.pauliZ p.1 p.2 : Gate F _ Empty)) ::
    ([] : List (List (GS F ((Σ _ : Fin 1, Fin κ) ⊕ Empty)))).map (fun gs => gs.map GS.toGate)

lemma z_post (a : F') (ζ : Empty → ℂ) (ρ : Op F (Σ _ : Fin 1, Fin κ)) :
    phiOp (phiLabels (Fin 1) φ) ((mkCircuit (LsZ φ a)).postRun ζ ρ) =
      placeSup (unitEmb (0 : Fin 1)) (sandwich (gateZ a) (gateZ a)ᴴ)
        (phiOp (phiLabels (Fin 1) φ) ρ) := by
  unfold LsZ
  rw [gpost _ _ (fun ζ => zGates_sup _ ζ) [] _ (hV_diag _) ζ]
  rw [phiOp_sandwich, placeSup_mat, placeMat_gateZ]
  congr 2 <;> (ext w w'; simp only [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]) <;>
    (try simp only [Matrix.conjTranspose_apply]) <;>
    simp only [Matrix.diagonal_apply, Function.comp, phaseZ_conj, Equiv.symm_apply_eq] <;>
    split_ifs <;> simp_all

lemma z_uses (a : F') : (mkCircuit (LsZ φ a)).UsesGateSet IsGateNoCF := by
  apply uses_of_good _ _ _ (fun L hL => absurd hL List.not_mem_nil)
  have e : (zList φ a).map (fun p => (Gate.pauliZ p.1 p.2 : Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) =
      (Finset.univ : Finset (Fin κ)).toList.map
        (fun k => (Gate.pauliZ (zc' φ a k) (Sum.inl ⟨0, k⟩) : Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) := by
    simp only [zList, List.map_map]; rfl
  rw [e]
  exact spec_good_single (Finset.univ : Finset (Fin κ)) _
    (fun k => (Sum.inl ⟨0, k⟩ : (Σ _ : Fin 1, Fin κ) ⊕ Empty))
    (fun a b h => by simpa using h) (fun _ => trivial) (fun _ => rfl)

theorem case_z (hκ : 1 ≤ κ) (a : F') : Good74 φ (SimGate.pauliZ a) := by
  refine ⟨(Σ _ : Fin 1, Fin κ) ⊕ Empty, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsZ φ a), gwf _ _, z_uses φ a, ?_, ?_, fun ζ ρ => z_post φ a ζ ρ⟩
  · rw [card_N1]; exact (small_bounds hκ 2 (by norm_num)).1
  · have := (small_bounds hκ 2 (by norm_num)).2
    simp only [LsZ, List.length_cons, List.length_map, List.length_nil]
    norm_num at this ⊢; linarith

end CaseZ2

section CaseInit
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

lemma linOp_ext {X : Type} [Fintype X] [DecidableEq X] {M : Type} [AddCommGroup M] [Module ℂ M]
    (L L' : Op F X →ₗ[ℂ] M)
    (h : ∀ x x' : X → F, L (Matrix.single x x' 1) = L' (Matrix.single x x' 1)) : L = L' := by
  apply LinearMap.ext; intro ρ
  rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
  have : Matrix.single x x' (ρ x x') = (ρ x x') • Matrix.single x x' (1:ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]

lemma phiOp_single {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) (x x' : A → F) :
    phiOp e (Matrix.single x x' (1:ℂ)) = Matrix.single (e x) (e x') 1 := by
  ext w w'
  simp only [phiOp, LinearEquiv.coe_coe, Matrix.reindexLinearEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.single_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; simp, by rw [h2]; simp⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩

/-- The input qudits. -/
noncomputable def inList (κ : ℕ) : List ((Σ _ : Fin 1, Fin κ) ⊕ Empty) :=
  (Finset.univ : Finset (Fin κ)).toList.map (fun k => Sum.inl ⟨0, k⟩)

lemma mem_inList (κ : ℕ) (v : (Σ _ : Fin 1, Fin κ) ⊕ Empty) : v ∈ inList κ := by
  rcases v with ⟨i, k⟩ | e
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [inList]
  · exact e.elim

noncomputable def LsIZ (κ : ℕ) : List (List (Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) :=
  [initLayer ancList, initLayer (inList κ)]

lemma ptraceTo_inl_empty {I : Type} [Fintype I] [DecidableEq I] (Xm : Op F (I ⊕ Empty)) :
    ptraceTo (Function.Embedding.inl : I ↪ I ⊕ Empty) Xm =
      Matrix.of fun a a' => Xm (Sum.elim a 0) (Sum.elim a' 0) := by
  ext a a'
  simp only [ptraceTo, Matrix.of_apply]
  have hcond : ∀ v, v ∉ Set.range (Function.Embedding.inl : I ↪ I ⊕ Empty) →
      (Sum.elim a 0 : I ⊕ Empty → F) v = (Sum.elim a' 0 : I ⊕ Empty → F) v := by
    intro v hv
    rcases v with i | e
    · exact absurd ⟨i, rfl⟩ hv
    · exact e.elim
  rw [Finset.sum_eq_single (Sum.elim a 0), Finset.sum_eq_single (Sum.elim a' 0)]
  · rw [if_pos ⟨rfl, rfl, hcond⟩]
  · intro y' _ hy'
    rw [if_neg]; rintro ⟨_, h2, _⟩; apply hy'; funext v
    rcases v with i | e
    · exact congr_fun h2 i
    · exact e.elim
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    apply Finset.sum_eq_zero; intro y' _
    rw [if_neg]; rintro ⟨h1, _, _⟩; apply hy; funext v
    rcases v with i | e
    · exact congr_fun h1 i
    · exact e.elim
  · intro h; exact absurd (Finset.mem_univ _) h

lemma iz_post_single (ζ : Empty → ℂ) (x x' : (Σ _ : Fin 1, Fin κ) → F) :
    (mkCircuit (LsIZ (F := F) κ)).postRun ζ (Matrix.single x x' 1) =
      if x = x' then Matrix.single 0 0 1 else 0 := by
  unfold Circuit.postRun
  erw [ofLiouville_single]
  ext a a'
  simp only [Matrix.of_apply]
  show ptraceTo Function.Embedding.inl ((List.finRange _).foldl
    (fun X t => layerSup ((LsIZ (F := F) κ).get t) ζ X)
    (embedZero Function.Embedding.inl (Matrix.single x x' 1))) a a' = _
  rw [fold_finRange, embedZero_inl_single]
  simp only [LsIZ, List.foldl_cons, List.foldl_nil]
  rw [initAnc_single, if_pos (by funext e; exact e.elim)]
  simp only [Sum.elim_comp_inl]
  rw [initLayer_single]
  have hz : ∀ u : (Σ _ : Fin 1, Fin κ) → F,
      zeroOn (inList κ) (Sum.elim u (0 : Empty → F)) =
        Sum.elim (0 : (Σ _ : Fin 1, Fin κ) → F) (0 : Empty → F) := by
    intro u; funext v
    rcases v with w | e
    · simp [zeroOn, mem_inList]
    · exact e.elim
  by_cases hx : x = x'
  · subst hx
    rw [if_pos (fun v _ => rfl), hz, ptraceTo_inl_single, if_pos rfl]
  · rw [if_neg, if_neg hx]
    · simp [ptraceTo]
    · intro h; apply hx; funext u
      exact h (Sum.inl u) (mem_inList κ _)

lemma iz_post (ζ : Empty → ℂ) (ρ : Op F (Σ _ : Fin 1, Fin κ)) :
    phiOp (phiLabels (Fin 1) φ) ((mkCircuit (LsIZ (F := F) κ)).postRun ζ ρ) =
      placeSup (unitEmb (0 : Fin 1)) (initZ Unit) (phiOp (phiLabels (Fin 1) φ) ρ) := by
  have := linOp_ext ((phiOp (phiLabels (Fin 1) φ)).comp ((mkCircuit (LsIZ (F := F) κ)).postRun ζ))
    ((placeSup (unitEmb (0 : Fin 1)) (initZ Unit)).comp (phiOp (phiLabels (Fin 1) φ)))
    (fun x x' => by
      simp only [LinearMap.comp_apply, iz_post_single, phiOp_single, initSup_single]
      have he : ∀ y : (Σ _ : Fin 1, Fin κ) → F, phiLabels (Fin 1) φ y 0 =
          φ (fun k => y ⟨0, k⟩) := fun y => rfl
      have h1 : phiLabels (Fin 1) φ (0 : (Σ _ : Fin 1, Fin κ) → F) = 0 := by
        funext i
        show φ (fun k => (0 : (Σ _ : Fin 1, Fin κ) → F) ⟨i, k⟩) = 0
        exact map_zero φ
      have h2 : ∀ w : Fin 1 → F', Function.update w 0 0 = 0 := by
        intro w; funext i
        have : i = 0 := Subsingleton.elim _ _
        subst this; simp
      by_cases hx : x = x'
      · subst hx
        rw [if_pos rfl, if_pos rfl, phiOp_single, h1, h2]
      · rw [if_neg hx, map_zero, if_neg]
        intro h; apply hx
        apply (phiLabels (Fin 1) φ).injective
        funext i; have : i = 0 := Subsingleton.elim _ _
        subst this; exact h)
  exact congr_fun (congr_arg DFunLike.coe this) ρ

lemma iz_uses : (mkCircuit (LsIZ (F := F) κ)).UsesGateSet IsGateNoCF := by
  apply mkCircuit_uses
  intro L hL
  rcases List.mem_cons.1 hL with rfl | hL
  · exact initLayer_good _ (fun v => trivial)
  · rw [List.mem_singleton] at hL; subst hL
    refine ⟨fun g hg => ?_, ?_⟩
    · simp only [initLayer, List.mem_map] at hg
      obtain ⟨v, _, rfl⟩ := hg; trivial
    · unfold initLayer inList
      rw [List.map_map]
      apply pairwise_toList_map
      intro a b hab
      simp only [Function.comp, Gate.qudits, Finset.disjoint_singleton]
      intro h; exact hab (by simpa using h)

theorem case_iz (hκ : 1 ≤ κ) : Good74 φ (SimGate.init false) := by
  refine ⟨(Σ _ : Fin 1, Fin κ) ⊕ Empty, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsIZ (F := F) κ), ⟨Nat.succ_pos _, fun ζ => appliesInit_anc ζ⟩, iz_uses, ?_, ?_,
    fun ζ ρ => iz_post φ ζ ρ⟩
  · rw [card_N1]; exact (small_bounds hκ 2 (by norm_num)).1
  · have := (small_bounds hκ 2 (by norm_num)).2
    simp only [LsIZ, List.length_cons, List.length_nil]
    norm_num at this ⊢; linarith

end CaseInit

section InitX
variable {N : Type} [Fintype N] [DecidableEq N]

lemma liouville_initX (zz ww : (Unit → F) × (Unit → F)) :
    liouville (initX Unit : SupOp F Unit Unit) zz ww =
      if ww.1 = ww.2 then ((Fintype.card F : ℂ))⁻¹ else 0 := by
  unfold liouville initX
  erw [ofLiouville_single]
  simp

lemma initXSup_apply (v : N) (M : Op F N) (y y' : N → F) :
    placeSup (unitEmb v) (initX Unit) M y y' = ∑ z : N → F, ∑ z' : N → F,
      (if z v = z' v ∧ (∀ w, w ≠ v → y w = z w ∧ y' w = z' w) then
        ((Fintype.card F : ℂ))⁻¹ else 0) * M z z' := by
  unfold placeSup
  show (∑ z, ∑ z', _ * M z z') = _
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun z' _ => ?_))
  congr 1
  beta_reduce
  rw [liouville_initX]
  simp only [range_unitEmb]
  have e1 : (z ∘ unitEmb v = z' ∘ unitEmb v) ↔ z v = z' v := by
    constructor
    · intro h; exact congr_fun h ()
    · intro h; funext u; exact h
  by_cases h1 : z v = z' v
  · rw [if_pos (e1.2 h1)]
    by_cases h2 : ∀ w, w ≠ v → y w = z w ∧ y' w = z' w
    · rw [if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
  · rw [if_neg (fun h => h1 (e1.1 h)), zero_mul,
      if_neg (fun (h : z v = z' v ∧ ∀ w, w ≠ v → y w = z w ∧ y' w = z' w) => h1 h.1)]

/-- The state after `Init_X` on the qudits of `l`. -/
noncomputable def IX (l : List N) (x x' : N → F) : Op F N :=
  Matrix.of fun y y' => if (∀ v ∈ l, x v = x' v) ∧ (∀ w, w ∉ l → y w = x w ∧ y' w = x' w) then
    ((Fintype.card F : ℂ)⁻¹) ^ l.length else 0

lemma initXLayer_single {M : Type} (l : List N) (hl : l.Nodup) (ζ : M → ℂ) (x x' : N → F) :
    layerSup (l.map (fun v => (Gate.init true v : Gate F N M))) ζ (Matrix.single x x' (1:ℂ)) =
      IX l x x' := by
  induction l with
  | nil =>
    show (LinearMap.id : SupOp F N N) _ = _
    ext y y'
    simp only [LinearMap.id_apply, IX, Matrix.of_apply, Matrix.single_apply, List.not_mem_nil,
      not_false_eq_true, true_implies, IsEmpty.forall_iff, implies_true, true_and,
      List.length_nil, pow_zero]
    by_cases h : x = y ∧ x' = y'
    · rw [if_pos h, if_pos (fun w => ⟨(congr_fun h.1 w).symm, (congr_fun h.2 w).symm⟩)]
    · rw [if_neg h, if_neg]
      intro h'; exact h ⟨funext fun w => (h' w).1.symm, funext fun w => (h' w).2.symm⟩
  | cons v l ih =>
    have hv : v ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    show ((Gate.init true v : Gate F N M).sup ζ) (layerSup _ ζ (Matrix.single x x' 1)) = _
    rw [ih hl']
    show placeSup (unitEmb v) (initX Unit) (IX l x x') = _
    ext y y'
    rw [initXSup_apply]
    set z0 := Function.update y v (x v)
    set z0' := Function.update y' v (x' v)
    have key : ∀ z : N → F, (∀ w, w ≠ v → y w = z w) → (∀ w, w ∉ l → z w = x w) → z = z0 := by
      intro z h1 h2; funext w
      by_cases hw : w = v
      · subst hw; simp [z0, h2 _ hv]
      · simp [z0, hw, h1 w hw]
    rw [Finset.sum_eq_single z0, Finset.sum_eq_single z0']
    · simp only [IX, Matrix.of_apply, List.mem_cons, List.length_cons]
      have hz0v : z0 v = x v := by simp [z0]
      have hz0v' : z0' v = x' v := by simp [z0']
      have hyz : ∀ w, w ≠ v → y w = z0 w ∧ y' w = z0' w := by
        intro w hw; simp [z0, z0', hw]
      by_cases hc : (∀ u, u = v ∨ u ∈ l → x u = x' u) ∧
          (∀ w, ¬(w = v ∨ w ∈ l) → y w = x w ∧ y' w = x' w)
      · rw [if_pos hc, if_pos ⟨by rw [hz0v, hz0v']; exact hc.1 v (Or.inl rfl), hyz⟩, if_pos]
        · rw [pow_succ]; ring
        · refine ⟨fun u hu => hc.1 u (Or.inr hu), fun w hw => ?_⟩
          by_cases hwv : w = v
          · subst hwv; exact ⟨hz0v, hz0v'⟩
          · rw [← (hyz w hwv).1, ← (hyz w hwv).2]
            exact hc.2 w (fun h => h.elim hwv hw)
      · rw [if_neg hc]
        by_cases hzz : z0 v = z0' v
        · rw [if_pos ⟨hzz, hyz⟩]
          rw [if_neg]; · simp
          rintro ⟨h1, h2⟩
          apply hc
          refine ⟨fun u hu => ?_, fun w hw => ?_⟩
          · rcases hu with rfl | hu
            · rw [← hz0v, ← hz0v']; exact hzz
            · exact h1 u hu
          · push_neg at hw
            rw [(hyz w hw.1).1, (hyz w hw.1).2]; exact h2 w hw.2
        · rw [if_neg (fun h => hzz h.1), zero_mul]
    · intro z' _ hz'
      simp only [IX, Matrix.of_apply]
      split_ifs with h1 h2 <;> try simp
      exfalso; apply hz'
      funext w
      by_cases hw : w = v
      · subst hw; simp [z0']; exact (h2.2 _ hv).2
      · simp [z0', hw, (h1.2 w hw).2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      apply Finset.sum_eq_zero; intro z' _
      simp only [IX, Matrix.of_apply]
      split_ifs with h1 h2 <;> try simp
      exfalso; apply hz
      exact key z (fun w hw => (h1.2 w hw).1) (fun w hw => (h2.2 w hw).1)
    · intro h; exact absurd (Finset.mem_univ _) h

end InitX

section CaseIX
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

noncomputable def LsIX (κ : ℕ) : List (List (Gate F ((Σ _ : Fin 1, Fin κ) ⊕ Empty) Empty)) :=
  [initLayer ancList, (inList κ).map (fun v => Gate.init true v)]

lemma inList_nodup (κ : ℕ) : (inList κ).Nodup := by
  unfold inList
  exact (Finset.nodup_toList _).map (fun a b h => by simpa using h)

lemma inList_length (κ : ℕ) : (inList κ).length = κ := by
  simp [inList]

lemma ix_post_single (ζ : Empty → ℂ) (x x' : (Σ _ : Fin 1, Fin κ) → F) :
    (mkCircuit (LsIX (F := F) κ)).postRun ζ (Matrix.single x x' 1) =
      Matrix.of fun _ _ => if x = x' then ((Fintype.card F : ℂ)⁻¹) ^ κ else 0 := by
  unfold Circuit.postRun
  erw [ofLiouville_single]
  ext a a'
  simp only [Matrix.of_apply]
  show ptraceTo Function.Embedding.inl ((List.finRange _).foldl
    (fun X t => layerSup ((LsIX (F := F) κ).get t) ζ X)
    (embedZero Function.Embedding.inl (Matrix.single x x' 1))) a a' = _
  rw [fold_finRange, embedZero_inl_single]
  simp only [LsIX, List.foldl_cons, List.foldl_nil]
  rw [initAnc_single, if_pos (by funext e; exact e.elim)]
  simp only [Sum.elim_comp_inl]
  rw [initXLayer_single _ (inList_nodup κ), ptraceTo_inl_empty]
  simp only [IX, Matrix.of_apply, inList_length]
  by_cases hx : x = x'
  · subst hx
    rw [if_pos ⟨fun v _ => rfl, fun w hw => absurd (mem_inList κ w) hw⟩, if_pos rfl]
  · rw [if_neg, if_neg hx]
    rintro ⟨h1, _⟩; apply hx; funext u
    exact h1 (Sum.inl u) (mem_inList κ _)

lemma initX1_single (w w' : Fin 1 → F') :
    placeSup (unitEmb (0 : Fin 1)) (initX Unit) (Matrix.single w w' (1:ℂ)) =
      Matrix.of fun _ _ => if w = w' then ((Fintype.card F' : ℂ))⁻¹ else 0 := by
  ext y y'
  rw [initXSup_apply]
  rw [Finset.sum_eq_single w, Finset.sum_eq_single w']
  · simp only [Matrix.single_apply, true_and, if_true, mul_one, Matrix.of_apply]
    have hw : ∀ (u : Fin 1), u ≠ 0 → False := fun u hu => hu (Subsingleton.elim _ _)
    by_cases h : w = w'
    · rw [if_pos ⟨by rw [h], fun u hu => (hw u hu).elim⟩, if_pos h]
    · rw [if_neg, if_neg h]
      rintro ⟨h1, _⟩; apply h; funext u
      have : u = 0 := Subsingleton.elim _ _
      subst this; exact h1
  · intro z' _ hz'; simp [Matrix.single_apply, Ne.symm hz']
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    apply Finset.sum_eq_zero; intro z' _
    simp [Matrix.single_apply, Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ix_post (hq : Fintype.card F' = Fintype.card F ^ κ) (ζ : Empty → ℂ)
    (ρ : Op F (Σ _ : Fin 1, Fin κ)) :
    phiOp (phiLabels (Fin 1) φ) ((mkCircuit (LsIX (F := F) κ)).postRun ζ ρ) =
      placeSup (unitEmb (0 : Fin 1)) (initX Unit) (phiOp (phiLabels (Fin 1) φ) ρ) := by
  have := linOp_ext ((phiOp (phiLabels (Fin 1) φ)).comp ((mkCircuit (LsIX (F := F) κ)).postRun ζ))
    ((placeSup (unitEmb (0 : Fin 1)) (initX Unit)).comp (phiOp (phiLabels (Fin 1) φ)))
    (fun x x' => by
      simp only [LinearMap.comp_apply, ix_post_single, phiOp_single, initX1_single]
      ext w w'
      simp only [phiOp, LinearEquiv.coe_coe, Matrix.reindexLinearEquiv_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply]
      have hiff : (phiLabels (Fin 1) φ x = phiLabels (Fin 1) φ x') ↔ x = x' :=
        (phiLabels (Fin 1) φ).injective.eq_iff
      by_cases h : x = x'
      · have h' : phiLabels (Fin 1) φ x = phiLabels (Fin 1) φ x' := by rw [h]
        simp only [h, h', if_true, hq]
        push_cast
        rw [inv_pow]
      · have h' : ¬ phiLabels (Fin 1) φ x = phiLabels (Fin 1) φ x' := fun e => h (hiff.1 e)
        simp only [h, h', if_false])
  exact congr_fun (congr_arg DFunLike.coe this) ρ

lemma ix_uses : (mkCircuit (LsIX (F := F) κ)).UsesGateSet IsGateNoCF := by
  apply mkCircuit_uses
  intro L hL
  rcases List.mem_cons.1 hL with rfl | hL
  · exact initLayer_good _ (fun v => trivial)
  · rw [List.mem_singleton] at hL; subst hL
    refine ⟨fun g hg => ?_, ?_⟩
    · simp only [List.mem_map] at hg
      obtain ⟨v, _, rfl⟩ := hg; trivial
    · unfold inList
      rw [List.map_map]
      apply pairwise_toList_map
      intro a b hab
      simp only [Function.comp, Gate.qudits, Finset.disjoint_singleton]
      intro h; exact hab (by simpa using h)

theorem case_ix (hκ : 1 ≤ κ) (hq : Fintype.card F' = Fintype.card F ^ κ) :
    Good74 φ (SimGate.init true) := by
  refine ⟨(Σ _ : Fin 1, Fin κ) ⊕ Empty, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsIX (F := F) κ), ⟨Nat.succ_pos _, fun ζ => appliesInit_anc ζ⟩, ix_uses, ?_, ?_,
    fun ζ ρ => ix_post φ hq ζ ρ⟩
  · rw [card_N1]; exact (small_bounds hκ 2 (by norm_num)).1
  · have := (small_bounds hκ 2 (by norm_num)).2
    simp only [LsIX, List.length_cons, List.length_nil]
    norm_num at this ⊢; linarith

end CaseIX

section HadLayer
variable {N : Type} [Fintype N] [DecidableEq N]

lemma norm_traceChar (x : F) : ‖traceChar F x‖ = 1 := by
  letI := ZMod.algebra F (ringChar F)
  unfold traceChar
  set v := (Algebra.trace (ZMod (ringChar F)) F x).val
  have heq : 2 * ↑Real.pi * Complex.I * (v : ℂ) / (ringChar F : ℂ) =
      (((2 * Real.pi * v / ringChar F : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma star_traceChar (x : F) : star (traceChar F x) = traceChar F (-x) := by
  have h1 : traceChar F x * star (traceChar F x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_traceChar]
    simp
  have h2 : traceChar F x * traceChar F (-x) = 1 := by
    rw [← traceChar_add, add_neg_cancel, traceChar_zero]
  have hne : traceChar F x ≠ 0 := by
    intro h
    have := norm_traceChar x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Single-qudit Hadamard with sign `σ`: `|x⟩ ↦ q^{-1/2} Σ_z χ(σ x z)|z⟩`. -/
noncomputable def hmat (σ : F) : Matrix (Unit → F) (Unit → F) ℂ :=
  Matrix.of fun z x => traceChar F (σ * (x () * z ())) / (Real.sqrt (Fintype.card F) : ℂ)

lemma hadamard_eq : (hadamard : Op F Unit) = hmat 1 := by
  ext z x
  simp [hadamard, hadamardPow, hmat, dotProduct]

lemma hadamardH_eq : (hadamard : Op F Unit)ᴴ = hmat (-1) := by
  ext z x
  simp only [Matrix.conjTranspose_apply, hadamard, hadamardPow, hmat, Matrix.of_apply,
    dotProduct, Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, pow_one]
  rw [star_div₀, star_traceChar, Complex.star_def, Complex.conj_ofReal]
  congr 2
  ring

/-- `H^{⊗l}` (with sign `σ`) on the qudits of `l`. -/
noncomputable def HL (σ : F) (l : List N) : Matrix (N → F) (N → F) ℂ :=
  Matrix.of fun y x => if (∀ w, w ∉ l → y w = x w) then
    (l.map (fun v => traceChar F (σ * (x v * y v)))).prod /
      (Real.sqrt (Fintype.card F) : ℂ) ^ l.length else 0

lemma placeMat_hmat (σ : F) (v : N) :
    placeMat (unitEmb v) (hmat σ) = HL σ [v] := by
  ext y x
  simp only [placeMat, HL, Matrix.of_apply, hmat, range_unitEmb, List.mem_singleton,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_singleton,
    pow_one, Function.comp, unitEmb_apply']

lemma HL_cons (σ : F) (v : N) (l : List N) (hv : v ∉ l) :
    HL σ [v] * HL σ l = HL σ (v :: l) := by
  ext y x
  rw [Matrix.mul_apply]
  set z0 := Function.update y v (x v)
  have hz0v : z0 v = x v := by simp [z0]
  have hyz : ∀ w, w ≠ v → y w = z0 w := by intro w hw; simp [z0, hw]
  rw [Finset.sum_eq_single z0]
  · simp only [HL, Matrix.of_apply]
    have c1 : ∀ w, w ∉ [v] → y w = z0 w := fun w hw => hyz w (by simpa using hw)
    rw [if_pos c1]
    by_cases hc : ∀ w, w ∉ v :: l → y w = x w
    · have c2 : ∀ w, w ∉ l → z0 w = x w := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv; exact hz0v
        · rw [← hyz w hwv]; exact hc w (by simp [hwv, hw])
      rw [if_pos c2, if_pos hc]
      have hprod : (l.map (fun u => traceChar F (σ * (x u * z0 u)))) =
          (l.map (fun u => traceChar F (σ * (x u * y u)))) := by
        apply List.map_congr_left; intro u hu
        rw [← hyz u (fun h => hv (h ▸ hu))]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.length_singleton, pow_one, List.length_cons]
      rw [hprod, pow_succ, hz0v]
      have e2 : x v * y v = y v * x v := mul_comm _ _
      rw [e2]
      simp only [List.length_nil, pow_zero, one_mul]
      field_simp
      ring
    · rw [if_neg hc]
      by_cases h2 : ∀ w, w ∉ l → z0 w = x w
      · exfalso; apply hc; intro w hw
        have hw' : w ≠ v ∧ w ∉ l := by simpa using hw
        rw [hyz w hw'.1]; exact h2 w hw'.2
      · rw [if_neg h2, mul_zero]
  · intro z _ hz
    simp only [HL, Matrix.of_apply]
    split_ifs with h1 h2 <;> try simp
    exfalso; apply hz; funext w
    by_cases hw : w = v
    · subst hw; simp [z0, h2 _ hv]
    · simp [z0, hw, h1 w (by simpa using hw)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma HL_nil (σ : F) : HL σ ([] : List N) = 1 := by
  ext y x
  simp only [HL, Matrix.of_apply, List.not_mem_nil, not_false_eq_true, true_implies,
    List.map_nil, List.prod_nil, List.length_nil, pow_zero, div_one, Matrix.one_apply]
  by_cases h : y = x
  · rw [if_pos (fun w => congr_fun h w), if_pos h]
  · rw [if_neg (fun h' => h (funext h')), if_neg h]

lemma hadLayer_sup {M : Type} (d : Bool) (l : List N) (hl : l.Nodup) (ζ : M → ℂ) :
    layerSup (l.map (fun v => (Gate.had d v : Gate F N M))) ζ =
      sandwich (HL (if d then -1 else 1) l) (HL (if d then -1 else 1) l)ᴴ := by
  induction l with
  | nil => rw [HL_nil]; exact layerSup_nil ζ
  | cons v l ih =>
    have hv : v ∉ l := (List.nodup_cons.1 hl).1
    show (Gate.had d v : Gate F N M).sup ζ ∘ₗ layerSup _ ζ = _
    rw [ih (List.nodup_cons.1 hl).2]
    have hg : (Gate.had d v : Gate F N M).sup ζ =
        sandwich (HL (if d then -1 else 1) [v]) (HL (if d then -1 else 1) [v])ᴴ := by
      cases d
      · show placeSup (unitEmb v) (sandwich hadamard (hadamard)ᴴ) = _
        rw [hadamard_eq, placeSup_mat, placeMat_hmat]; rfl
      · show placeSup (unitEmb v) (sandwich (hadamard)ᴴ hadamard) = _
        have e : sandwich ((hadamard : Op F Unit)ᴴ) hadamard =
            sandwich ((hadamard : Op F Unit)ᴴ) ((hadamard : Op F Unit)ᴴ)ᴴ := by
          rw [Matrix.conjTranspose_conjTranspose]
        rw [e, placeSup_mat, hadamardH_eq, placeMat_hmat]; rfl
    rw [hg, ← HL_cons _ v l hv]
    apply LinearMap.ext; intro ρ
    simp only [LinearMap.comp_apply]
    show HL _ [v] * ((HL _ l * (ρ * (HL _ l)ᴴ)) * (HL _ [v])ᴴ) =
      (HL _ [v] * HL _ l) * (ρ * (HL _ [v] * HL _ l)ᴴ)
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

end HadLayer

section HRegs

abbrev HA (κ : ℕ) := Fin κ ⊕ LA κ

instance instDecEqHA (κ : ℕ) : DecidableEq (HA κ) :=
  inferInstanceAs (DecidableEq (Fin κ ⊕ ((Fin κ × (Fin (Nat.clog 2 κ) → Bool)) ⊕
    ((Fin (Nat.clog 2 κ) → Bool) × Fin κ))))
instance instFintypeHA (κ : ℕ) : Fintype (HA κ) :=
  inferInstanceAs (Fintype (Fin κ ⊕ ((Fin κ × (Fin (Nat.clog 2 κ) → Bool)) ⊕
    ((Fin (Nat.clog 2 κ) → Bool) × Fin κ))))
instance instDecEqNH (κ : ℕ) : DecidableEq ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) :=
  inferInstanceAs (DecidableEq ((Σ _ : Fin 1, Fin κ) ⊕ HA κ))
instance instFintypeNH (κ : ℕ) : Fintype ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) :=
  inferInstanceAs (Fintype ((Σ _ : Fin 1, Fin κ) ⊕ HA κ))

/-- `R1 → R2` registers. -/
noncomputable def regs12 (κ : ℕ) :
    LinRegs ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) κ κ (Nat.clog 2 κ) (Nat.clog 2 κ) where
  src := ⟨fun k => Sum.inl ⟨0, k⟩, fun a b h => by simpa using h⟩
  tgt := ⟨fun k => Sum.inr (Sum.inl k), fun a b h => by simpa using h⟩
  Rc := ⟨fun p => Sum.inr (Sum.inr (Sum.inl p)), fun a b h => by simpa using h⟩
  Rd := ⟨fun p => Sum.inr (Sum.inr (Sum.inr (p.2, p.1))), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1⟩
  binN := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  binM := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  hsc := fun i p h => Sum.inl_ne_inr h
  hsd := fun i p h => Sum.inl_ne_inr h
  hcd := fun p q h => Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h))
  hts := fun j i h => Sum.inl_ne_inr h.symm
  htc := fun j p h => Sum.inl_ne_inr (Sum.inr.inj h)
  htd := fun j p h => Sum.inl_ne_inr (Sum.inr.inj h)

/-- `R2 → R1` registers. -/
noncomputable def regs21 (κ : ℕ) :
    LinRegs ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) κ κ (Nat.clog 2 κ) (Nat.clog 2 κ) where
  src := ⟨fun k => Sum.inr (Sum.inl k), fun a b h => by simpa using h⟩
  tgt := ⟨fun k => Sum.inl ⟨0, k⟩, fun a b h => by simpa using h⟩
  Rc := ⟨fun p => Sum.inr (Sum.inr (Sum.inl p)), fun a b h => by simpa using h⟩
  Rd := ⟨fun p => Sum.inr (Sum.inr (Sum.inr (p.2, p.1))), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1⟩
  binN := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  binM := binEmb κ _ (Nat.le_pow_clog (by norm_num) κ)
  hsc := fun i p h => Sum.inl_ne_inr (Sum.inr.inj h)
  hsd := fun i p h => Sum.inl_ne_inr (Sum.inr.inj h)
  hcd := fun p q h => Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h))
  hts := fun j i h => Sum.inl_ne_inr h
  htc := fun j p h => Sum.inl_ne_inr h
  htd := fun j p h => Sum.inl_ne_inr h

@[simp] lemma regs12_src (κ : ℕ) (k : Fin κ) : (regs12 κ).src k = Sum.inl ⟨0, k⟩ := rfl
@[simp] lemma regs12_tgt (κ : ℕ) (k : Fin κ) : (regs12 κ).tgt k = Sum.inr (Sum.inl k) := rfl
@[simp] lemma regs21_src (κ : ℕ) (k : Fin κ) : (regs21 κ).src k = Sum.inr (Sum.inl k) := rfl
@[simp] lemma regs21_tgt (κ : ℕ) (k : Fin κ) : (regs21 κ).tgt k = Sum.inl ⟨0, k⟩ := rfl

/-- The state with input register `u`, scratch register `r`, ancillas `0`. -/
def st {κ : ℕ} (u r : Fin κ → F) : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F :=
  Sum.elim (fun p => u p.2) (Sum.elim r 0)

lemma prog12_run {κ : ℕ} (A : (Fin κ → F) →ₗ[F] (Fin κ → F)) (u r : Fin κ → F) :
    cRun (progG (regs12 κ) A) (st u r) = st u (r + A u) := by
  rw [progG_run _ _ _ (fun p => rfl) (fun p => rfl)]
  have hs : (st u r) ∘ (regs12 κ).src = u := rfl
  rw [hs]
  funext v
  simp only [regs12_tgt]
  rcases v with ⟨i, k⟩ | k | c
  · simp [st]
  · simp only [st, Sum.elim_inr, Sum.elim_inl, Pi.add_apply]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [st]

lemma prog21_run {κ : ℕ} (A : (Fin κ → F) →ₗ[F] (Fin κ → F)) (u r : Fin κ → F) :
    cRun (progG (regs21 κ) A) (st u r) = st (u + A r) r := by
  rw [progG_run _ _ _ (fun p => rfl) (fun p => rfl)]
  have hs : (st u r) ∘ (regs21 κ).src = r := rfl
  rw [hs]
  funext v
  simp only [regs21_tgt]
  rcases v with ⟨i, k⟩ | k | c
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    simp only [st, Sum.elim_inl, Pi.add_apply]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [st]
  · simp [st]

/-- The in-place basis change `u ↦ P u` (with `Q ∘ P = id`). -/
noncomputable def permProg {κ : ℕ} (P Q : (Fin κ → F) →ₗ[F] (Fin κ → F)) :
    List (List (GS F ((Σ _ : Fin 1, Fin κ) ⊕ HA κ))) :=
  progG (regs12 κ) P ++ progG (regs21 κ) (-Q) ++ progG (regs21 κ) LinearMap.id ++
    progG (regs12 κ) (-LinearMap.id)

lemma permProg_run {κ : ℕ} (P Q : (Fin κ → F) →ₗ[F] (Fin κ → F)) (hQP : ∀ u, Q (P u) = u)
    (u : Fin κ → F) : cRun (permProg P Q) (st u 0) = st (P u) 0 := by
  unfold permProg
  rw [cRun_append, cRun_append, cRun_append, prog12_run, prog21_run, prog21_run, prog12_run]
  congr 1
  · funext k; simp [hQP]
  · funext k; simp [hQP]

end HRegs

section Gram
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

/-- The Gram matrix of the trace form in the basis `φ(e_i)`. -/
noncomputable def Mg : Matrix (Fin κ) (Fin κ) F :=
  fun i j => Algebra.trace F F' (φ (Pi.single i 1) * φ (Pi.single j 1))

lemma Mg_bilin (x c : Fin κ → F) :
    ∑ k, x k * (Mg φ *ᵥ c) k = Algebra.trace F F' (φ x * φ c) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : Fin κ → F) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    apply Finset.sum_congr rfl; intro i _
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have hc : c = ∑ j, c j • (Pi.single j 1 : Fin κ → F) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    apply Finset.sum_congr rfl; intro i _
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have rhs : Algebra.trace F F' (φ x * φ c) = ∑ i, ∑ j, x i * c j * Mg φ i j := by
    conv_lhs => rw [hx, hc]
    rw [map_sum, map_sum, Finset.sum_mul_sum, map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [map_smul, map_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
    rfl
  rw [rhs]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma Mg_det : (Mg φ).det ≠ 0 := by
  let b := (Pi.basisFun F (Fin κ)).map φ
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    (traceForm_nondegenerate F F')
  have e : LinearMap.BilinForm.toMatrix b (Algebra.traceForm F F') = Mg φ := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b, Mg, Algebra.traceForm_apply]
  rwa [e] at h

lemma Mg_mul_inv : Mg φ * (Mg φ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Mg_det φ))

lemma Mg_inv_mul : (Mg φ)⁻¹ * Mg φ = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Mg_det φ))

end Gram

lemma sum_inr0 {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (g : (I ⊕ A → F) → ℂ) :
    (∑ z : I ⊕ A → F, if z ∘ Sum.inr = 0 then g z else 0) = ∑ u : I → F, g (Sum.elim u 0) := by
  have hsym : ∀ p : (I → F) × (A → F),
      (Equiv.sumArrowEquivProdArrow I A F).symm p = Sum.elim p.1 p.2 := fun p => rfl
  rw [← (Equiv.sumArrowEquivProdArrow I A F).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hsym, Sum.elim_comp_inr]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

section CaseH
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

noncomputable def lInH (κ : ℕ) : List ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) :=
  (Finset.univ : Finset (Fin κ)).toList.map (fun k => Sum.inl ⟨0, k⟩)

lemma mem_lInH (v : (Σ _ : Fin 1, Fin κ) ⊕ HA κ) : v ∈ lInH κ ↔ ∃ p, v = Sum.inl p := by
  constructor
  · intro h; simp only [lInH, List.mem_map] at h
    obtain ⟨k, _, rfl⟩ := h; exact ⟨_, rfl⟩
  · rintro ⟨⟨i, k⟩, rfl⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this; simp [lInH]

lemma lInH_nodup (κ : ℕ) : (lInH κ).Nodup := by
  unfold lInH
  exact (Finset.nodup_toList _).map (fun a b h => by simpa using h)

lemma lInH_length (κ : ℕ) : (lInH κ).length = κ := by simp [lInH]

noncomputable def PH : (Fin κ → F) →ₗ[F] (Fin κ → F) := Matrix.mulVecLin (Mg φ)⁻¹
noncomputable def QH : (Fin κ → F) →ₗ[F] (Fin κ → F) := Matrix.mulVecLin (Mg φ)

lemma QH_PH (u : Fin κ → F) : QH φ (PH φ u) = u := by
  simp [PH, QH, Matrix.mulVec_mulVec, Mg_mul_inv]

lemma PH_QH (c : Fin κ → F) : PH φ (QH φ c) = c := by
  simp [PH, QH, Matrix.mulVec_mulVec, Mg_inv_mul]

noncomputable def VH (σ : F) : Matrix ((Σ _ : Fin 1, Fin κ) → F) ((Σ _ : Fin 1, Fin κ) → F) ℂ :=
  Matrix.of fun c x => (∏ k : Fin κ, traceChar F (σ * (x ⟨0, k⟩ * (QH φ (fun k => c ⟨0, k⟩)) k))) /
    (Real.sqrt (Fintype.card F) : ℂ) ^ κ

lemma elim_st (u : (Σ _ : Fin 1, Fin κ) → F) :
    (Sum.elim u 0 : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F) = st (fun k => u ⟨0, k⟩) 0 := by
  funext v
  rcases v with ⟨i, k⟩ | k | c
  · have : i = 0 := Subsingleton.elim _ _
    subst this; rfl
  · rfl
  · rfl

lemma st_eq_iff (y : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F) (u : Fin κ → F) :
    y = st u 0 ↔ (y ∘ Sum.inr = 0 ∧ (fun k => y (Sum.inl ⟨0, k⟩)) = u) := by
  constructor
  · rintro rfl
    refine ⟨?_, rfl⟩
    funext c; rcases c with k | c <;> rfl
  · rintro ⟨h1, h2⟩
    funext v
    rcases v with ⟨i, k⟩ | c
    · have : i = 0 := Subsingleton.elim _ _
      subst this; exact congr_fun h2 k
    · rcases c with k | c
      · exact congr_fun h1 (Sum.inl k)
      · exact congr_fun h1 (Sum.inr c)

lemma hV_H (σ : F) (x : (Σ _ : Fin 1, Fin κ) → F) (y : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F) :
    (basisMapOp (cRun (permProg (PH φ) (QH φ))) * HL σ (lInH κ)) y (Sum.elim x 0) =
      if y ∘ Sum.inr = 0 then VH φ σ (y ∘ Sum.inl) x else 0 := by
  rw [Matrix.mul_apply]
  have hcond : ∀ z : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F,
      (∀ w, w ∉ lInH κ → z w = (Sum.elim x 0 : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F) w) ↔
        z ∘ Sum.inr = 0 := by
    intro z
    constructor
    · intro h; funext c
      exact h (Sum.inr c) (fun hc => by obtain ⟨p, hp⟩ := (mem_lInH _).1 hc; cases hp)
    · intro h w hw
      rcases w with p | c
      · exact absurd ((mem_lInH _).2 ⟨p, rfl⟩) hw
      · exact congr_fun h c
  have hterm : ∀ z : (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F,
      basisMapOp (cRun (permProg (PH φ) (QH φ))) y z * HL σ (lInH κ) z (Sum.elim x 0) =
        if z ∘ Sum.inr = 0 then (if y = cRun (permProg (PH φ) (QH φ)) z then
          (∏ k : Fin κ, traceChar F (σ * (x ⟨0, k⟩ * z (Sum.inl ⟨0, k⟩)))) /
            (Real.sqrt (Fintype.card F) : ℂ) ^ κ else 0) else 0 := by
    intro z
    simp only [bm_apply, HL, Matrix.of_apply]
    by_cases hz : z ∘ Sum.inr = 0
    · rw [if_pos ((hcond z).2 hz), if_pos hz, lInH_length]
      have hp : ((lInH κ).map (fun v => traceChar F (σ * ((Sum.elim x 0 :
          (Σ _ : Fin 1, Fin κ) ⊕ HA κ → F) v * z v)))).prod =
          ∏ k : Fin κ, traceChar F (σ * (x ⟨0, k⟩ * z (Sum.inl ⟨0, k⟩))) := by
        simp only [lInH, List.map_map, Finset.prod_map_toList]
        rfl
      rw [hp]
      split_ifs <;> simp
    · rw [if_neg (fun h => hz ((hcond z).1 h)), if_neg hz, mul_zero]
  rw [Finset.sum_congr rfl (fun z _ => hterm z), sum_inr0]
  simp only [elim_st, permProg_run (PH φ) (QH φ) (QH_PH φ)]
  by_cases hy : y ∘ Sum.inr = 0
  · rw [if_pos hy]
    set c : Fin κ → F := fun k => y (Sum.inl ⟨0, k⟩)
    have hy' : ∀ u : Fin κ → F, (y = st (PH φ u) 0) ↔ u = QH φ c := by
      intro u
      rw [st_eq_iff]
      constructor
      · rintro ⟨_, h2⟩
        have h2' : c = PH φ u := h2
        rw [h2', QH_PH]
      · rintro rfl; exact ⟨hy, (PH_QH φ c).symm⟩
    let ustar : (Σ _ : Fin 1, Fin κ) → F := fun p => QH φ c p.2
    rw [Finset.sum_eq_single ustar]
    · rw [if_pos ((hy' _).2 rfl)]
      unfold VH
      rfl
    · intro u _ hu
      rw [if_neg]
      intro h
      apply hu
      have := (hy' _).1 h
      funext p
      rcases p with ⟨i, k⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact congr_fun this k
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hy]
    apply Finset.sum_eq_zero; intro u _
    rw [if_neg]
    intro h; apply hy
    exact ((st_eq_iff _ _).1 h).1

end CaseH

section CaseH2
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} (φ : (Fin κ → F) ≃ₗ[F] F')

lemma sqrt_pow_card (hq : Fintype.card F' = Fintype.card F ^ κ) :
    (Real.sqrt (Fintype.card F) : ℂ) ^ κ = (Real.sqrt (Fintype.card F') : ℂ) := by
  rw [hq]
  have h : Real.sqrt ((Fintype.card F : ℝ) ^ κ) = Real.sqrt (Fintype.card F) ^ κ := by
    rw [show ((Fintype.card F : ℝ)) ^ κ = (Real.sqrt (Fintype.card F) ^ κ) ^ 2 from by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (by positivity)
  push_cast
  rw [h, Complex.ofReal_pow]

lemma reindex_VH (hq : Fintype.card F' = Fintype.card F ^ κ) (σ : F) (σ' : F')
    (hσ : ∀ u : F', σ * Algebra.trace F F' u = Algebra.trace F F' (σ' * u)) :
    Matrix.reindex (phiLabels (Fin 1) φ) (phiLabels (Fin 1) φ) (VH φ σ) =
      HL σ' [(0 : Fin 1)] := by
  ext w w'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, VH, HL, Matrix.of_apply,
    phiLabels_symm_apply]
  rw [if_pos (fun u hu => absurd (Subsingleton.elim u 0) (by simpa using hu))]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_singleton, pow_one]
  rw [sqrt_pow_card hq]
  congr 1
  rw [← traceChar_sum]
  have h1 : (fun k => φ.symm (w 0) k) = φ.symm (w 0) := rfl
  rw [h1]
  have h2 : ∑ k : Fin κ, σ * (φ.symm (w' 0) k * (QH φ (φ.symm (w 0))) k) =
      σ * ∑ k : Fin κ, φ.symm (w' 0) k * (Mg φ *ᵥ φ.symm (w 0)) k := by
    rw [Finset.mul_sum]; rfl
  rw [h2, Mg_bilin, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hσ,
    ← traceChar_tower (F := F) (F' := F')]

noncomputable def LsH (d : Bool) : List (List (Gate F ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) Empty)) :=
  initLayer ancList :: (lInH κ).map (fun v => (Gate.had d v : Gate F _ Empty)) ::
    (permProg (PH φ) (QH φ)).map (fun gs => gs.map GS.toGate)

lemma had_sup_eq (d : Bool) :
    (SimGate.had d : SimGate F').sup =
      sandwich (HL (if d then -1 else 1) [(0 : Fin 1)]) (HL (if d then -1 else 1) [(0 : Fin 1)])ᴴ := by
  cases d
  · show placeSup (unitEmb (0 : Fin 1)) (sandwich hadamard (hadamard)ᴴ) = _
    rw [hadamard_eq, placeSup_mat, placeMat_hmat]; rfl
  · show placeSup (unitEmb (0 : Fin 1)) (sandwich (hadamard)ᴴ hadamard) = _
    have e : sandwich ((hadamard : Op F' Unit)ᴴ) hadamard =
        sandwich ((hadamard : Op F' Unit)ᴴ) ((hadamard : Op F' Unit)ᴴ)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [e, placeSup_mat, hadamardH_eq, placeMat_hmat]; rfl

lemma h_post (hq : Fintype.card F' = Fintype.card F ^ κ) (d : Bool) (ζ : Empty → ℂ)
    (ρ : Op F (Σ _ : Fin 1, Fin κ)) :
    phiOp (phiLabels (Fin 1) φ) ((mkCircuit (LsH φ d)).postRun ζ ρ) =
      (SimGate.had d : SimGate F').sup (phiOp (phiLabels (Fin 1) φ) ρ) := by
  unfold LsH
  rw [gpost _ (HL (if d then -1 else 1) (lInH κ))
    (fun ζ => hadLayer_sup d (lInH κ) (lInH_nodup κ) ζ) _ (VH φ (if d then -1 else 1))
    (hV_H φ _) ζ]
  rw [phiOp_sandwich, reindex_VH φ hq _ (if d then -1 else 1) (fun u => by
    cases d <;> simp [map_neg]), had_sup_eq]
  cases d <;> rfl

lemma h_uses (d : Bool) : (mkCircuit (LsH φ d)).UsesGateSet IsGateNoCF := by
  apply uses_of_good
  · refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hg; trivial
    · unfold lInH
      rw [List.map_map]
      apply pairwise_toList_map
      intro a b hab
      simp only [Function.comp, Gate.qudits, Finset.disjoint_singleton]
      intro h; exact hab (by simpa using h)
  · intro L hL
    unfold permProg at hL
    simp only [List.mem_append] at hL
    rcases hL with ((h | h) | h) | h <;> exact progG_good _ _ L h

lemma card_NH (κ : ℕ) : Fintype.card ((Σ _ : Fin 1, Fin κ) ⊕ HA κ) =
    2 * κ + (κ * 2 ^ Nat.clog 2 κ + 2 ^ Nat.clog 2 κ * κ) := by
  simp [HA, LA, instFintypeNH, instFintypeHA, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fun]
  ring

lemma permProg_length (P Q : (Fin κ → F) →ₗ[F] (Fin κ → F)) :
    (permProg P Q).length = 4 * (2 * (Nat.clog 2 κ + Nat.clog 2 κ + 2) + 1) := by
  simp only [permProg, List.length_append, progG_length]
  ring

theorem case_h (hκ : 1 ≤ κ) (hq : Fintype.card F' = Fintype.card F ^ κ) (d : Bool) :
    Good74 φ (SimGate.had d) := by
  refine ⟨(Σ _ : Fin 1, Fin κ) ⊕ HA κ, inferInstance, inferInstance, Empty, _,
    mkCircuit (LsH φ d), gwf _ _, h_uses φ d, ?_, ?_, fun ζ ρ => h_post φ hq d ζ ρ⟩
  · rw [card_NH]
    exact bound_card κ _ hκ (pow_clog_lt κ hκ) 2 (by norm_num)
  · simp only [LsH, List.length_cons, List.length_map, permProg_length]
    have h1 := clog_le_logb κ hκ
    have h0 : 0 ≤ Real.logb 2 (κ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hκ)
    push_cast
    linarith

end CaseH2

section Final
variable {F' : Type} [Field F'] [Fintype F'] [DecidableEq F'] [Algebra F F']

theorem lemma74 (κ : ℕ) (hq : Fintype.card F' = Fintype.card F ^ κ)
    (φ : (Fin κ → F) ≃ₗ[F] F') (G : SimGate F') : Good74 φ G := by
  have hκ : 1 ≤ κ := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · exfalso
      subst h
      have h1 : 1 < Fintype.card F' := Fintype.one_lt_card
      rw [hq, pow_zero] at h1
      exact lt_irrefl _ h1
    · exact h
  cases G with
  | had d => exact case_h φ hκ hq d
  | pauliX a => exact case_x φ hκ a
  | pauliZ a => exact case_z φ hκ a
  | cx a => exact case_cx φ hκ a
  | ccx a => exact case_ccx φ hκ a
  | init α =>
    cases α
    · exact case_iz φ hκ
    · exact case_ix φ hκ hq

end Final
end C75

theorem solution {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] (κ : ℕ) (hq : Fintype.card F' = Fintype.card F ^ κ)
    (φ : (Fin κ → F) ≃ₗ[F] F') (G : SimGate F') :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
      (Q : Circuit F N (Σ _ : Fin G.arity, Fin κ) (Σ _ : Fin G.arity, Fin κ) M T),
      Q.IsWellFormed ∧ Q.UsesGateSet IsGateNoCF ∧
      (Fintype.card N : ℝ) ≤ 16 * (κ : ℝ) ^ 3 ∧ (T : ℝ) ≤ 32 * Real.logb 2 κ + 250 ∧
      ∀ (ζ : M → ℂ) (ρ : AdvFTQC.Gadgets.Op F (Σ _ : Fin G.arity, Fin κ)),
        phiOp (phiLabels (Fin G.arity) φ) (Q.postRun ζ ρ) =
          G.sup (phiOp (phiLabels (Fin G.arity) φ) ρ) :=
  C75.lemma74 κ hq φ G
