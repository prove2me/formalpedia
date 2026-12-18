-- Prove2me | solution 1 for AdvFTQC.AlphabetReduction.claim_7_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:13:07.800417+00:00
-- url     : https://prove2.me/submissions/49c68c11-fc04-4c60-8414-70e855fb9044

import Mathlib
import Definitions.hex_d6.hex_29.Def_AdvFTQC_AlphabetReduction_FieldExt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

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

lemma inv_range_apply {k : ℕ} (e : Fin k ↪ N) (j : Fin k) (h : e j ∈ Set.range e) :
    e.invOfMemRange ⟨e j, h⟩ = j :=
  e.right_inv_of_invOfMemRange j

/-- The classical map obtained by placing `g` on the qudits `e`. -/
noncomputable def liftMap {k : ℕ} (e : Fin k ↪ N) (g : (Fin k → F) → (Fin k → F)) (x : N → F) :
    N → F :=
  fun v => if h : v ∈ Set.range e then g (x ∘ e) (e.invOfMemRange ⟨v, h⟩) else x v

lemma liftMap_iff {k : ℕ} (e : Fin k ↪ N) (g : (Fin k → F) → (Fin k → F)) (x y : N → F) :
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

lemma placeSup_bm {k : ℕ} (e : Fin k ↪ N) (g : (Fin k → F) → (Fin k → F)) :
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

section Linear

noncomputable def binEmb (n L : ℕ) (h : n ≤ 2 ^ L) : Fin n ↪ Cube L :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using h))

def zc {L : ℕ} : Cube L := fun _ => false

lemma eq_zc_iff {L : ℕ} (s : Cube L) : s = zc ↔ ∀ j, s j = false := by
  constructor
  · rintro rfl j; rfl
  · intro h; funext j; exact h j

variable (m n : ℕ)

abbrev LAnc := (Fin m × Cube (Nat.clog 2 n)) ⊕ (Cube (Nat.clog 2 m) × Fin n)
abbrev LN := (Fin m ⊕ Fin n) ⊕ LAnc m n

def Rc : Fin m × Cube (Nat.clog 2 n) ↪ LN m n :=
  ⟨fun p => Sum.inr (Sum.inl p), fun a b h => by simpa using h⟩

def Rd : Fin n × Cube (Nat.clog 2 m) ↪ LN m n :=
  ⟨fun p => Sum.inr (Sum.inr (p.2, p.1)), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1⟩

def inpQ (i : Fin m) : LN m n := Sum.inl (Sum.inl i)
def tgtQ (j : Fin n) : LN m n := Sum.inl (Sum.inr j)

@[simp] lemma Rc_apply (p : Fin m × Cube (Nat.clog 2 n)) : Rc m n p = Sum.inr (Sum.inl p) := rfl
@[simp] lemma Rd_apply (p : Fin n × Cube (Nat.clog 2 m)) :
    Rd m n p = Sum.inr (Sum.inr (p.2, p.1)) := rfl

noncomputable def binN : Fin n ↪ Cube (Nat.clog 2 n) :=
  binEmb n _ (Nat.le_pow_clog (by norm_num) n)
noncomputable def binM : Fin m ↪ Cube (Nat.clog 2 m) :=
  binEmb m _ (Nat.le_pow_clog (by norm_num) m)

/-- The target qudits. -/
def tgtB : LN m n → Bool
  | Sum.inl (Sum.inr _) => true
  | _ => false

variable {m n}
variable (A : (Fin m → F) →ₗ[F] (Fin n → F))

def coefA (p : Fin m × Fin n) : F := A (fun j' => if p.1 = j' then 1 else 0) p.2

lemma F0_ne (i i' : Fin m) : inpQ m n i ≠ Rc m n (i', zc) := by simp [inpQ]
lemma P_ne (p p' : Fin m × Fin n) : Rc m n (p.1, binN n p.2) ≠ Rd m n (p'.2, binM m p'.1) := by
  simp
lemma Add_ne (j j' : Fin n) : Rd m n (j, zc) ≠ tgtQ m n j' := by simp [tgtQ]

noncomputable def layF0 : List (GS F (LN m n)) :=
  mLayer (fun i : Fin m => inpQ m n i) (fun i => Rc m n (i, zc)) (fun _ => (1 : F))
    (fun i => F0_ne i i)

noncomputable def layP : List (GS F (LN m n)) :=
  mLayer (fun p : Fin m × Fin n => Rc m n (p.1, binN n p.2)) (fun p => Rd m n (p.2, binM m p.1))
    (coefA A) (fun p => P_ne p p)

noncomputable def layAdd : List (GS F (LN m n)) :=
  mLayer (fun j : Fin n => Rd m n (j, zc)) (fun j => tgtQ m n j) (fun _ => (1 : F))
    (fun j => Add_ne j j)

noncomputable def fwdL : List (List (GS F (LN m n))) :=
  [layF0] ++ fanList (Rc m n) true 1 (Nat.clog 2 n) ++ [layP A] ++
    fanList (Rd m n) false 1 (Nat.clog 2 m)

noncomputable def clsL : List (List (GS F (LN m n))) :=
  fwdL A ++ [layAdd] ++ ((fwdL A).map (fun L => L.map GS.neg)).reverse

lemma fwdL_ok : LayersOK (fwdL A) (fun v : LN m n => tgtB m n v = true) := by
  unfold fwdL
  refine LayersOK_append _ _ _ (LayersOK_append _ _ _ (LayersOK_append _ _ _ ?_ ?_) ?_) ?_
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ F0_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · intro i; simp [inpQ, tgtB]
    · intro i; simp [tgtB]
  · exact fanList_LayersOK _ _ (fun p => by simp [tgtB]) _ _ _
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ P_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · intro p; simp [tgtB]
    · intro p; simp [tgtB]
  · exact fanList_LayersOK _ _ (fun p => by simp [tgtB]) _ _ _

lemma layAdd_NoCT : NoCT (layAdd : List (GS F (LN m n))) :=
  mLayer_NoCT _ _ _ _ Add_ne

lemma layAdd_tgt : ∀ g ∈ (layAdd : List (GS F (LN m n))), tgtB m n g.tgt = true := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  simp [GS.tgt, pairEmb, tgtQ, tgtB]

/-- The value of the root register `d(j, 0)` after the forward layers. -/
lemma fwdL_root (x : Fin m ⊕ Fin n → F) (j : Fin n) :
    cRun (fwdL A) (Sum.elim x 0) (Rd m n (j, zc)) = A (x ∘ Sum.inl) j := by
  unfold fwdL
  rw [cRun_append, cRun_append, cRun_append]
  have hy1c : ∀ i s, cRun [layF0] (Sum.elim x 0) (Rc m n (i, s)) =
      if (∀ j, s j = false) then x (Sum.inl i) else 0 := by
    intro i s
    show layerAct layF0 (Sum.elim x 0) _ = _
    unfold layF0
    rw [mLayer_act _ _ _ _ F0_ne]
    have h0 : (Sum.elim x 0 : LN m n → F) (Rc m n (i, s)) = 0 := rfl
    rw [h0, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun i : Fin m => Rc m n (i, zc)) (fun a b h => by simpa using h) _ i]
      simp [inpQ]
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro i' h; apply hs
      simp only [Rc_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2
  have hy1d : ∀ p, cRun [layF0] (Sum.elim x 0) (Rd m n p) = 0 := by
    intro p
    show layerAct layF0 (Sum.elim x 0) _ = _
    unfold layF0
    rw [mLayer_act _ _ _ _ F0_ne]
    rw [sum_ite_off _ _ _ (fun i h => by simp at h), add_zero]
    rfl
  have hy2c : ∀ i s, cRun (fanList (Rc m n) true 1 (Nat.clog 2 n)) (cRun [layF0] (Sum.elim x 0))
      (Rc m n (i, s)) = x (Sum.inl i) :=
    fun i s => fanOut_full (Rc m n) (fun i => x (Sum.inl i)) _ hy1c i s
  have hy2d : ∀ p, cRun (fanList (Rc m n) true 1 (Nat.clog 2 n)) (cRun [layF0] (Sum.elim x 0))
      (Rd m n p) = 0 := by
    intro p
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => by simp at hq), hy1d]
  have hy3 : ∀ s', cRun [layP A] (cRun (fanList (Rc m n) true 1 (Nat.clog 2 n))
      (cRun [layF0] (Sum.elim x 0))) (Rd m n (j, s')) =
      ∑ i : Fin m, if s' = binM m i then coefA A (i, j) * x (Sum.inl i) else 0 := by
    intro s'
    show layerAct (layP A) _ _ = _
    unfold layP
    rw [mLayer_act _ _ _ _ P_ne, hy2d, zero_add]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single j]
    · simp only [Rd_apply, Sum.inr.injEq, Prod.mk.injEq, and_true, hy2c]
    · intro j' _ hj'
      rw [if_neg]
      simp only [Rd_apply, Sum.inr.injEq, Prod.mk.injEq]
      intro h; exact hj' h.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (zc : Cube (Nat.clog 2 m)) = (fun _ => false) from rfl, fanIn_full]
  simp only [hy3]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [LinearMap.pi_apply_eq_sum_univ A (x ∘ Sum.inl), Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  simp [coefA, mul_comm]

lemma clsL_run (x : Fin m ⊕ Fin n → F) :
    cRun (clsL A) (Sum.elim x 0) = Sum.elim (addLinMap A x) 0 := by
  unfold clsL
  rw [conj_run _ _ _ (fwdL_ok A) layAdd_tgt layAdd_NoCT]
  funext v
  simp only [override]
  rcases v with (i | j) | c
  · simp [tgtB, addLinMap]
  · simp only [tgtB, if_true]
    rw [show (Sum.inl (Sum.inr j) : LN m n) = tgtQ m n j from rfl]
    unfold layAdd
    rw [mLayer_act _ _ _ _ Add_ne]
    rw [sum_ite_inj (fun j : Fin n => tgtQ m n j) (fun a b h => by simpa [tgtQ] using h) _ j]
    rw [cRun_frame _ _ (fwdL_ok A) _ _ (by simp [tgtB, tgtQ]), one_mul, fwdL_root]
    simp [addLinMap, tgtQ]
  · simp [tgtB]


def isCX {N : Type} (g : GS F N) : Prop := ∃ a e, g = GS.cx a e

lemma isCX_neg {N : Type} (g : GS F N) (h : isCX g) : isCX g.neg := by
  obtain ⟨a, e, rfl⟩ := h; exact ⟨-a, e, rfl⟩

lemma fwdL_good : ∀ L ∈ fwdL A, LayerGood isCX L := by
  intro L hL
  unfold fwdL at hL
  simp only [List.mem_append, List.mem_singleton] at hL
  rcases hL with ((rfl | hL) | rfl) | hL
  · refine LayerGood_mLayer _ _ _ _ _ (fun a b h => by simpa [inpQ] using h)
      (fun a b h => by simpa using h) F0_ne (fun k => ⟨_, _, rfl⟩)
  · simp only [fanList, List.mem_map] at hL
    obtain ⟨k, _, rfl⟩ := hL
    exact LayerGood_stageN _ (fun a e => ⟨a, e, rfl⟩) _ _ _ _
  · refine LayerGood_mLayer _ _ _ _ _ (fun a b h => ?_) (fun a b h => ?_) P_ne
      (fun k => ⟨_, _, rfl⟩)
    · simp only [Rc_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact Prod.ext h.1 ((binN n).injective h.2)
    · simp only [Rd_apply, Sum.inr.injEq, Prod.mk.injEq] at h
      exact Prod.ext ((binM m).injective h.1) h.2
  · simp only [fanList, List.mem_map] at hL
    obtain ⟨k, _, rfl⟩ := hL
    exact LayerGood_stageN _ (fun a e => ⟨a, e, rfl⟩) _ _ _ _

lemma clsL_good : ∀ L ∈ clsL A, LayerGood isCX L := by
  intro L hL
  unfold clsL at hL
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_map] at hL
  rcases hL with (hL | rfl) | ⟨L0, hL0, rfl⟩
  · exact fwdL_good A L hL
  · refine LayerGood_mLayer _ _ _ _ _ (fun a b h => by simpa using h)
      (fun a b h => by simpa [tgtQ] using h) Add_ne (fun k => ⟨_, _, rfl⟩)
  · exact LayerGood_neg _ isCX_neg L0 (fwdL_good A L0 hL0)

lemma clsL_length : (clsL A).length = 2 * (Nat.clog 2 n + Nat.clog 2 m + 2) + 1 := by
  simp [clsL, fwdL, fanList_length]
  ring

end Linear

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

lemma addLinMap_degen {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) (h : m = 0 ∨ n = 0)
    (x : Fin m ⊕ Fin n → F) : addLinMap A x = x := by
  funext v
  rcases v with i | j
  · rfl
  · rcases h with rfl | rfl
    · have : x ∘ Sum.inl = 0 := funext fun i => i.elim0
      show x (Sum.inr j) + A (x ∘ Sum.inl) j = x (Sum.inr j)
      rw [this, map_zero]; simp
    · exact j.elim0

/-- The linear circuit. -/
noncomputable def LsL {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    List (List (Gate F (LN m n) Empty)) :=
  (initLayer ancList) :: (clsL A).map (fun gs => gs.map GS.toGate)

lemma LsL_postRun {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) (ζ : Empty → ℂ) :
    (mkCircuit (LsL A)).postRun ζ =
      AdvFTQC.Gadgets.sandwich (basisMapOp (addLinMap A)) (basisMapOp (addLinMap A))ᴴ :=
  mkCircuit_postRun (clsL A) (addLinMap A) (clsL_run A) ζ

lemma LsL_wf {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) : (mkCircuit (LsL A)).IsWellFormed :=
  mkCircuit_wellFormed (clsL A)

lemma LsL_uses {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    (mkCircuit (LsL A)).UsesGateSet IsCXInit := by
  apply mkCircuit_uses
  intro L hL
  rcases List.mem_cons.1 hL with rfl | hL
  · exact initLayer_good _ (fun v => trivial)
  · obtain ⟨L0, hL0, rfl⟩ := List.mem_map.1 hL
    obtain ⟨h1, h2⟩ := clsL_good A L0 hL0
    refine ⟨fun g hg => ?_, h2⟩
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    obtain ⟨a, e, rfl⟩ := h1 g0 hg0
    trivial

lemma LsL_length {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    (LsL A).length = 2 * (Nat.clog 2 n + Nat.clog 2 m + 2) + 2 := by
  simp only [LsL, List.length_cons, List.length_map, clsL_length]

theorem part1 (m n : ℕ) (A : (Fin m → F) →ₗ[F] (Fin n → F)) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
      (Q : Circuit F N (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) M T),
      Q.IsWellFormed ∧ Q.UsesGateSet IsCXInit ∧
      Fintype.card N ≤ max (8 * m * n) (m + n) ∧
      (T : ℝ) ≤ 4 * Real.logb 2 (n * m) + 32 ∧
      ∀ ζ : M → ℂ, Q.postRun ζ =
        AdvFTQC.Gadgets.sandwich (basisMapOp (addLinMap A)) (basisMapOp (addLinMap A))ᴴ := by
  by_cases hmn : m = 0 ∨ n = 0
  · refine ⟨(Fin m ⊕ Fin n) ⊕ Empty, inferInstance, inferInstance, Empty, _,
      mkCircuit ((initLayer ancList) ::
        (([] : List (List (GS F ((Fin m ⊕ Fin n) ⊕ Empty)))).map (fun gs => gs.map GS.toGate))),
      mkCircuit_wellFormed [], ?_, ?_, ?_, ?_⟩
    · apply mkCircuit_uses
      intro L hL
      simp only [List.map_nil, List.mem_singleton] at hL
      subst hL
      exact initLayer_good _ (fun v => trivial)
    · simp [Fintype.card_sum]
    · have h0 : ((n : ℝ) * (m : ℝ)) = 0 := by
        rcases hmn with rfl | rfl <;> simp
      simp only [List.map_nil, List.length_cons, List.length_nil]
      rw [h0, Real.logb_zero]; norm_num
    · intro ζ
      apply mkCircuit_postRun [] (addLinMap A)
      intro x
      rw [addLinMap_degen A hmn x]; rfl
  · push_neg at hmn
    obtain ⟨hm, hn⟩ := hmn
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
    refine ⟨LN m n, inferInstance, inferInstance, Empty, (LsL A).length, mkCircuit (LsL A),
      LsL_wf A, LsL_uses A, ?_, ?_, fun ζ => LsL_postRun A ζ⟩
    · have h1 := pow_clog_lt n hn1
      have h2 := pow_clog_lt m hm1
      simp only [LN, LAnc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      apply le_max_of_le_left
      nlinarith
    · rw [LsL_length]
      have h1 := clog_le_logb n hn1
      have h2 := clog_le_logb m hm1
      have hlog : Real.logb 2 ((n : ℝ) * (m : ℝ)) = Real.logb 2 n + Real.logb 2 m :=
        Real.logb_mul (by positivity) (by positivity)
      have hn0 : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      have hm0 : 0 ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)
      rw [hlog]
      push_cast
      linarith


section Bilinear

variable (m₁ m₂ n : ℕ)

abbrev BAnc := ((Fin m₁ × Cube (Nat.clog 2 (m₂ * n))) ⊕ (Fin m₂ × Cube (Nat.clog 2 (m₁ * n)))) ⊕
  (Cube (Nat.clog 2 (m₁ * m₂)) × Fin n)
abbrev BN := (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) ⊕ BAnc m₁ m₂ n

instance instDecEqBAnc : DecidableEq (BAnc m₁ m₂ n) :=
  inferInstanceAs (DecidableEq (((Fin m₁ × (Fin (Nat.clog 2 (m₂ * n)) → Bool)) ⊕
    (Fin m₂ × (Fin (Nat.clog 2 (m₁ * n)) → Bool))) ⊕ ((Fin (Nat.clog 2 (m₁ * m₂)) → Bool) × Fin n)))
instance instFintypeBAnc : Fintype (BAnc m₁ m₂ n) :=
  inferInstanceAs (Fintype (((Fin m₁ × (Fin (Nat.clog 2 (m₂ * n)) → Bool)) ⊕
    (Fin m₂ × (Fin (Nat.clog 2 (m₁ * n)) → Bool))) ⊕ ((Fin (Nat.clog 2 (m₁ * m₂)) → Bool) × Fin n)))
instance instDecEqBN : DecidableEq (BN m₁ m₂ n) :=
  inferInstanceAs (DecidableEq ((Fin m₁ ⊕ Fin m₂ ⊕ Fin n) ⊕ BAnc m₁ m₂ n))
instance instFintypeBN : Fintype (BN m₁ m₂ n) :=
  inferInstanceAs (Fintype ((Fin m₁ ⊕ Fin m₂ ⊕ Fin n) ⊕ BAnc m₁ m₂ n))

def R1 : Fin m₁ × Cube (Nat.clog 2 (m₂ * n)) ↪ BN m₁ m₂ n :=
  ⟨fun p => Sum.inr (Sum.inl (Sum.inl p)), fun a b h => by simpa using h⟩
def R2 : Fin m₂ × Cube (Nat.clog 2 (m₁ * n)) ↪ BN m₁ m₂ n :=
  ⟨fun p => Sum.inr (Sum.inl (Sum.inr p)), fun a b h => by simpa using h⟩
def R3 : Fin n × Cube (Nat.clog 2 (m₁ * m₂)) ↪ BN m₁ m₂ n :=
  ⟨fun p => Sum.inr (Sum.inr (p.2, p.1)), fun a b h => by
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1⟩

@[simp] lemma R1_apply (p : Fin m₁ × Cube (Nat.clog 2 (m₂ * n))) :
    R1 m₁ m₂ n p = Sum.inr (Sum.inl (Sum.inl p)) := rfl
@[simp] lemma R2_apply (p : Fin m₂ × Cube (Nat.clog 2 (m₁ * n))) :
    R2 m₁ m₂ n p = Sum.inr (Sum.inl (Sum.inr p)) := rfl
@[simp] lemma R3_apply (p : Fin n × Cube (Nat.clog 2 (m₁ * m₂))) :
    R3 m₁ m₂ n p = Sum.inr (Sum.inr (p.2, p.1)) := rfl

def in1 (i : Fin m₁) : BN m₁ m₂ n := Sum.inl (Sum.inl i)
def in2 (k : Fin m₂) : BN m₁ m₂ n := Sum.inl (Sum.inr (Sum.inl k))
def tg (j : Fin n) : BN m₁ m₂ n := Sum.inl (Sum.inr (Sum.inr j))

noncomputable def bin1 : Fin m₂ × Fin n ↪ Cube (Nat.clog 2 (m₂ * n)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_fun] using Nat.le_pow_clog (by norm_num) (m₂ * n)))
noncomputable def bin2 : Fin m₁ × Fin n ↪ Cube (Nat.clog 2 (m₁ * n)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_fun] using Nat.le_pow_clog (by norm_num) (m₁ * n)))
noncomputable def bin3 : Fin m₁ × Fin m₂ ↪ Cube (Nat.clog 2 (m₁ * m₂)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_fun] using Nat.le_pow_clog (by norm_num) (m₁ * m₂)))

def tgtB2 : BN m₁ m₂ n → Bool
  | Sum.inl (Sum.inr (Sum.inr _)) => true
  | _ => false

variable {m₁ m₂ n}
variable (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))

def coefB (q : Fin m₁ × Fin m₂ × Fin n) : F :=
  B (fun j' => if q.1 = j' then 1 else 0) (fun j' => if q.2.1 = j' then 1 else 0) q.2.2

lemma F1_ne (i i' : Fin m₁) : in1 m₁ m₂ n i ≠ R1 m₁ m₂ n (i', zc) := by simp [in1]
lemma F2_ne (k k' : Fin m₂) : in2 m₁ m₂ n k ≠ R2 m₁ m₂ n (k', zc) := by simp [in2]
lemma PB_ne12 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R1 m₁ m₂ n (q.1, bin1 m₂ n (q.2.1, q.2.2)) ≠ R2 m₁ m₂ n (q'.2.1, bin2 m₁ n (q'.1, q'.2.2)) := by
  simp
lemma PB_ne1 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R1 m₁ m₂ n (q.1, bin1 m₂ n (q.2.1, q.2.2)) ≠ R3 m₁ m₂ n (q'.2.2, bin3 m₁ m₂ (q'.1, q'.2.1)) := by
  simp
lemma PB_ne2 (q q' : Fin m₁ × Fin m₂ × Fin n) :
    R2 m₁ m₂ n (q.2.1, bin2 m₁ n (q.1, q.2.2)) ≠ R3 m₁ m₂ n (q'.2.2, bin3 m₁ m₂ (q'.1, q'.2.1)) := by
  simp
lemma AddB_ne (j j' : Fin n) : R3 m₁ m₂ n (j, zc) ≠ tg m₁ m₂ n j' := by simp [tg]

noncomputable def layF1 : List (GS F (BN m₁ m₂ n)) :=
  mLayer (fun i : Fin m₁ => in1 m₁ m₂ n i) (fun i => R1 m₁ m₂ n (i, zc)) (fun _ => (1 : F))
    (fun i => F1_ne i i)
noncomputable def layF2 : List (GS F (BN m₁ m₂ n)) :=
  mLayer (fun k : Fin m₂ => in2 m₁ m₂ n k) (fun k => R2 m₁ m₂ n (k, zc)) (fun _ => (1 : F))
    (fun k => F2_ne k k)
noncomputable def layPB : List (GS F (BN m₁ m₂ n)) :=
  ccLayer (fun q : Fin m₁ × Fin m₂ × Fin n => R1 m₁ m₂ n (q.1, bin1 m₂ n (q.2.1, q.2.2)))
    (fun q => R2 m₁ m₂ n (q.2.1, bin2 m₁ n (q.1, q.2.2)))
    (fun q => R3 m₁ m₂ n (q.2.2, bin3 m₁ m₂ (q.1, q.2.1))) (coefB B)
    (fun q => PB_ne12 q q) (fun q => PB_ne1 q q) (fun q => PB_ne2 q q)
noncomputable def layAddB : List (GS F (BN m₁ m₂ n)) :=
  mLayer (fun j : Fin n => R3 m₁ m₂ n (j, zc)) (fun j => tg m₁ m₂ n j) (fun _ => (1 : F))
    (fun j => AddB_ne j j)

noncomputable def fwdB : List (List (GS F (BN m₁ m₂ n))) :=
  [layF1] ++ fanList (R1 m₁ m₂ n) true 1 (Nat.clog 2 (m₂ * n)) ++ [layF2] ++
    fanList (R2 m₁ m₂ n) true 1 (Nat.clog 2 (m₁ * n)) ++ [layPB B] ++
    fanList (R3 m₁ m₂ n) false 1 (Nat.clog 2 (m₁ * m₂))

noncomputable def clsB : List (List (GS F (BN m₁ m₂ n))) :=
  fwdB B ++ [layAddB] ++ ((fwdB B).map (fun L => L.map GS.neg)).reverse

lemma fwdB_ok : LayersOK (fwdB B) (fun v : BN m₁ m₂ n => tgtB2 m₁ m₂ n v = true) := by
  unfold fwdB
  refine LayersOK_append _ _ _ (LayersOK_append _ _ _ (LayersOK_append _ _ _
    (LayersOK_append _ _ _ (LayersOK_append _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ F1_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · intro i; simp [in1, tgtB2]
    · intro i; simp [tgtB2]
  · exact fanList_LayersOK _ _ (fun p => by simp [tgtB2]) _ _ _
  · refine LayersOK_single _ _ (mLayer_NoCT _ _ _ _ F2_ne) (mLayer_avoid _ _ _ _ _ ?_ ?_)
    · intro i; simp [in2, tgtB2]
    · intro i; simp [tgtB2]
  · exact fanList_LayersOK _ _ (fun p => by simp [tgtB2]) _ _ _
  · refine LayersOK_single _ _ (ccLayer_NoCT _ _ _ _ _ _ _ PB_ne1 PB_ne2)
      (ccLayer_avoid _ _ _ _ _ _ _ _ ?_ ?_ ?_)
    · intro q; simp [tgtB2]
    · intro q; simp [tgtB2]
    · intro q; simp [tgtB2]
  · exact fanList_LayersOK _ _ (fun p => by simp [tgtB2]) _ _ _

lemma layAddB_NoCT : NoCT (layAddB : List (GS F (BN m₁ m₂ n))) :=
  mLayer_NoCT _ _ _ _ AddB_ne

lemma layAddB_tgt : ∀ g ∈ (layAddB : List (GS F (BN m₁ m₂ n))), tgtB2 m₁ m₂ n g.tgt = true := by
  intro g hg
  obtain ⟨k, rfl⟩ := (mem_mLayer _ _ _ _ _).1 hg
  simp [GS.tgt, pairEmb, tg, tgtB2]

lemma bilin_expand (x1 : Fin m₁ → F) (x2 : Fin m₂ → F) (j : Fin n) :
    B x1 x2 j = ∑ i : Fin m₁, ∑ k : Fin m₂, coefB B (i, k, j) * x1 i * x2 k := by
  rw [LinearMap.pi_apply_eq_sum_univ B x1]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [LinearMap.smul_apply, LinearMap.pi_apply_eq_sum_univ (B _) x2]
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  simp [coefB]; ring

end Bilinear

section Bilinear2
variable {m₁ m₂ n : ℕ}
variable (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))

lemma fwdB_root (x : Fin m₁ ⊕ Fin m₂ ⊕ Fin n → F) (j : Fin n) :
    cRun (fwdB B) (Sum.elim x 0) (R3 m₁ m₂ n (j, zc)) =
      B (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) j := by
  unfold fwdB
  simp only [cRun_append]
  -- stage 1
  have hy1a : ∀ i s, cRun [layF1] (Sum.elim x 0) (R1 m₁ m₂ n (i, s)) =
      if (∀ j, s j = false) then x (Sum.inl i) else 0 := by
    intro i s
    show layerAct layF1 (Sum.elim x 0) _ = _
    unfold layF1
    rw [mLayer_act _ _ _ _ F1_ne]
    have h0 : (Sum.elim x 0 : BN m₁ m₂ n → F) (R1 m₁ m₂ n (i, s)) = 0 := rfl
    rw [h0, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun i : Fin m₁ => R1 m₁ m₂ n (i, zc)) (fun a b h => by simpa using h) _ i]
      simp [in1]
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro i' h; apply hs
      simp only [R1_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2
  have hy1o : ∀ v, (∀ i, v ≠ R1 m₁ m₂ n (i, zc)) →
      cRun [layF1] (Sum.elim x 0) v = (Sum.elim x 0 : BN m₁ m₂ n → F) v := by
    intro v hv
    show layerAct layF1 (Sum.elim x 0) _ = _
    unfold layF1
    rw [mLayer_act _ _ _ _ F1_ne, sum_ite_off _ _ _ hv, add_zero]
  -- stage 2 (fan-out of x₁)
  have hy2a : ∀ i s, cRun (fanList (R1 m₁ m₂ n) true 1 (Nat.clog 2 (m₂ * n)))
      (cRun [layF1] (Sum.elim x 0)) (R1 m₁ m₂ n (i, s)) = x (Sum.inl i) :=
    fun i s => fanOut_full (R1 m₁ m₂ n) (fun i => x (Sum.inl i)) _ hy1a i s
  have hy2o : ∀ v, v ∉ Set.range (R1 m₁ m₂ n) →
      cRun (fanList (R1 m₁ m₂ n) true 1 (Nat.clog 2 (m₂ * n))) (cRun [layF1] (Sum.elim x 0)) v =
        (Sum.elim x 0 : BN m₁ m₂ n → F) v := by
    intro v hv
    rw [fanList_off _ _ _ _ _ _ hv, hy1o v (fun i h => hv ⟨_, h.symm⟩)]
  -- stage 3 (copy x₂)
  generalize hY2 : cRun (fanList (R1 m₁ m₂ n) true 1 (Nat.clog 2 (m₂ * n)))
    (cRun [layF1] (Sum.elim x 0)) = Y2 at hy2a hy2o ⊢
  have hy3b : ∀ k s, cRun [layF2] Y2 (R2 m₁ m₂ n (k, s)) =
      if (∀ j, s j = false) then x (Sum.inr (Sum.inl k)) else 0 := by
    intro k s
    show layerAct layF2 Y2 _ = _
    unfold layF2
    rw [mLayer_act _ _ _ _ F2_ne]
    rw [hy2o _ (fun ⟨q, hq⟩ => by simp at hq)]
    have h0 : (Sum.elim x 0 : BN m₁ m₂ n → F) (R2 m₁ m₂ n (k, s)) = 0 := rfl
    rw [h0, zero_add]
    by_cases hs : s = zc
    · rw [if_pos ((eq_zc_iff s).1 hs)]
      subst hs
      rw [sum_ite_inj (fun k : Fin m₂ => R2 m₁ m₂ n (k, zc)) (fun a b h => by simpa using h) _ k]
      rw [hy2o _ (fun ⟨q, hq⟩ => by simp [in2] at hq)]
      simp [in2]
    · rw [if_neg (fun h => hs ((eq_zc_iff s).2 h))]
      apply sum_ite_off
      intro k' h; apply hs
      simp only [R2_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.2
  have hy3o : ∀ v, (∀ k, v ≠ R2 m₁ m₂ n (k, zc)) → cRun [layF2] Y2 v = Y2 v := by
    intro v hv
    show layerAct layF2 Y2 _ = _
    unfold layF2
    rw [mLayer_act _ _ _ _ F2_ne, sum_ite_off _ _ _ hv, add_zero]
  -- stage 4 (fan-out of x₂)
  generalize hY3 : cRun [layF2] Y2 = Y3 at hy3b hy3o ⊢
  have hy4b : ∀ k s, cRun (fanList (R2 m₁ m₂ n) true 1 (Nat.clog 2 (m₁ * n))) Y3
      (R2 m₁ m₂ n (k, s)) = x (Sum.inr (Sum.inl k)) :=
    fun k s => fanOut_full (R2 m₁ m₂ n) (fun k => x (Sum.inr (Sum.inl k))) _ hy3b k s
  have hy4a : ∀ i s, cRun (fanList (R2 m₁ m₂ n) true 1 (Nat.clog 2 (m₁ * n))) Y3
      (R1 m₁ m₂ n (i, s)) = x (Sum.inl i) := by
    intro i s
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => by simp at hq),
      hy3o _ (fun k h => by simp at h), hy2a]
  have hy4c : ∀ p, cRun (fanList (R2 m₁ m₂ n) true 1 (Nat.clog 2 (m₁ * n))) Y3
      (R3 m₁ m₂ n p) = 0 := by
    intro p
    rw [fanList_off _ _ _ _ _ _ (fun ⟨q, hq⟩ => by simp at hq),
      hy3o _ (fun k h => by simp at h), hy2o _ (fun ⟨q, hq⟩ => by simp at hq)]
    rfl
  -- stage 5 (products)
  generalize hY4 : cRun (fanList (R2 m₁ m₂ n) true 1 (Nat.clog 2 (m₁ * n))) Y3 = Y4
    at hy4a hy4b hy4c ⊢
  have hy5 : ∀ s', cRun [layPB B] Y4 (R3 m₁ m₂ n (j, s')) =
      ∑ i : Fin m₁, ∑ k : Fin m₂, if s' = bin3 m₁ m₂ (i, k) then
        coefB B (i, k, j) * x (Sum.inl i) * x (Sum.inr (Sum.inl k)) else 0 := by
    intro s'
    show layerAct (layPB B) Y4 _ = _
    unfold layPB
    rw [ccLayer_act _ _ _ _ _ _ _ PB_ne1 PB_ne2, hy4c, zero_add]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_eq_single j]
    · simp only [R3_apply, Sum.inr.injEq, Prod.mk.injEq, and_true, hy4a, hy4b]
    · intro j' _ hj'
      rw [if_neg]
      simp only [R3_apply, Sum.inr.injEq, Prod.mk.injEq]
      intro h; exact hj' h.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (zc : Cube (Nat.clog 2 (m₁ * m₂))) = (fun _ => false) from rfl, fanIn_full]
  simp only [hy5]
  rw [Finset.sum_comm]
  apply Eq.symm
  rw [bilin_expand]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp]

lemma clsB_run (x : Fin m₁ ⊕ Fin m₂ ⊕ Fin n → F) :
    cRun (clsB B) (Sum.elim x 0) = Sum.elim (addBilinMap B x) 0 := by
  unfold clsB
  rw [conj_run _ _ _ (fwdB_ok B) layAddB_tgt layAddB_NoCT]
  funext v
  simp only [override]
  rcases v with (i | k | j) | c
  · simp [tgtB2, addBilinMap]
  · simp [tgtB2, addBilinMap]
  · simp only [tgtB2, if_true]
    rw [show (Sum.inl (Sum.inr (Sum.inr j)) : BN m₁ m₂ n) = tg m₁ m₂ n j from rfl]
    unfold layAddB
    rw [mLayer_act _ _ _ _ AddB_ne]
    rw [sum_ite_inj (fun j : Fin n => tg m₁ m₂ n j) (fun a b h => by simpa [tg] using h) _ j]
    rw [cRun_frame _ _ (fwdB_ok B) _ _ (by simp [tgtB2, tg]), one_mul, fwdB_root]
    simp [addBilinMap, tg]
  · simp [tgtB2]

lemma fwdB_good : ∀ L ∈ fwdB B, LayerGood (fun _ => True) L := by
  intro L hL
  unfold fwdB at hL
  simp only [List.mem_append, List.mem_singleton] at hL
  rcases hL with ((((rfl | hL) | rfl) | hL) | rfl) | hL
  · exact LayerGood_mLayer _ _ _ _ _ (fun a b h => by simpa [in1] using h)
      (fun a b h => by simpa using h) F1_ne (fun k => trivial)
  · simp only [fanList, List.mem_map] at hL
    obtain ⟨k, _, rfl⟩ := hL
    exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
  · exact LayerGood_mLayer _ _ _ _ _ (fun a b h => by simpa [in2] using h)
      (fun a b h => by simpa using h) F2_ne (fun k => trivial)
  · simp only [fanList, List.mem_map] at hL
    obtain ⟨k, _, rfl⟩ := hL
    exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _
  · refine LayerGood_ccLayer _ _ _ _ _ _ _ _ (fun a b h => ?_) (fun a b h => ?_)
      (fun a b h => ?_) PB_ne12 PB_ne1 PB_ne2 (fun k => trivial)
    · simp only [R1_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have h2 := (bin1 m₂ n).injective h.2
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext h.1 (Prod.ext h2.1 h2.2)
    · simp only [R2_apply, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have h2 := (bin2 m₁ n).injective h.2
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext h2.1 (Prod.ext h.1 h2.2)
    · simp only [R3_apply, Sum.inr.injEq, Prod.mk.injEq] at h
      have h2 := (bin3 m₁ m₂).injective h.1
      simp only [Prod.mk.injEq] at h2
      exact Prod.ext h2.1 (Prod.ext h2.2 h.2)
  · simp only [fanList, List.mem_map] at hL
    obtain ⟨k, _, rfl⟩ := hL
    exact LayerGood_stageN _ (fun a e => trivial) _ _ _ _

lemma clsB_good : ∀ L ∈ clsB B, LayerGood (fun _ => True) L := by
  intro L hL
  unfold clsB at hL
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse, List.mem_map] at hL
  rcases hL with (hL | rfl) | ⟨L0, hL0, rfl⟩
  · exact fwdB_good B L hL
  · exact LayerGood_mLayer _ _ _ _ _ (fun a b h => by simpa using h)
      (fun a b h => by simpa [tg] using h) AddB_ne (fun k => trivial)
  · exact LayerGood_neg _ (fun _ _ => trivial) L0 (fwdB_good B L0 hL0)

noncomputable def LsB : List (List (Gate F (BN m₁ m₂ n) Empty)) :=
  (initLayer ancList) :: (clsB B).map (fun gs => gs.map GS.toGate)

lemma LsB_postRun (ζ : Empty → ℂ) :
    (mkCircuit (LsB B)).postRun ζ =
      AdvFTQC.Gadgets.sandwich (basisMapOp (addBilinMap B)) (basisMapOp (addBilinMap B))ᴴ :=
  mkCircuit_postRun (clsB B) (addBilinMap B) (clsB_run B) ζ

lemma LsB_wf : (mkCircuit (LsB B)).IsWellFormed := mkCircuit_wellFormed (clsB B)

lemma LsB_uses : (mkCircuit (LsB B)).UsesGateSet IsCXCCXInit := by
  apply mkCircuit_uses
  intro L hL
  rcases List.mem_cons.1 hL with rfl | hL
  · exact initLayer_good _ (fun v => trivial)
  · obtain ⟨L0, hL0, rfl⟩ := List.mem_map.1 hL
    obtain ⟨_, h2⟩ := clsB_good B L0 hL0
    refine ⟨fun g hg => ?_, h2⟩
    obtain ⟨g0, _, rfl⟩ := List.mem_map.1 hg
    cases g0 <;> trivial

lemma LsB_length : (LsB B).length =
    2 * (Nat.clog 2 (m₂ * n) + Nat.clog 2 (m₁ * n) + Nat.clog 2 (m₁ * m₂) + 3) + 2 := by
  simp only [LsB, List.length_cons, List.length_map, clsB, fwdB, List.length_append,
    List.length_reverse, List.length_singleton, fanList_length, List.length_nil]
  ring

end Bilinear2

lemma addBilinMap_degen {m₁ m₂ n : ℕ} (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))
    (h : m₁ = 0 ∨ m₂ = 0 ∨ n = 0) (x : Fin m₁ ⊕ Fin m₂ ⊕ Fin n → F) : addBilinMap B x = x := by
  funext v
  rcases v with i | k | j
  · rfl
  · rfl
  · show x (Sum.inr (Sum.inr j)) + B (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl) j = x (Sum.inr (Sum.inr j))
    rcases h with rfl | rfl | rfl
    · have : x ∘ Sum.inl = 0 := funext fun i => i.elim0
      rw [this, map_zero]; simp
    · have : x ∘ Sum.inr ∘ Sum.inl = 0 := funext fun i => i.elim0
      rw [this, map_zero]; simp
    · exact j.elim0

theorem part2 (m₁ m₂ n : ℕ) (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F)) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
      (Q : Circuit F N (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) M T),
      Q.IsWellFormed ∧ Q.UsesGateSet IsCXCCXInit ∧
      Fintype.card N ≤ max (16 * m₁ * m₂ * n) (m₁ + m₂ + n) ∧
      (T : ℝ) ≤ 8 * Real.logb 2 (m₁ * m₂ * n) + 64 ∧
      ∀ ζ : M → ℂ, Q.postRun ζ =
        AdvFTQC.Gadgets.sandwich (basisMapOp (addBilinMap B)) (basisMapOp (addBilinMap B))ᴴ := by
  by_cases hmn : m₁ = 0 ∨ m₂ = 0 ∨ n = 0
  · refine ⟨(Fin m₁ ⊕ Fin m₂ ⊕ Fin n) ⊕ Empty, inferInstance, inferInstance, Empty, _,
      mkCircuit ((initLayer ancList) ::
        (([] : List (List (GS F ((Fin m₁ ⊕ Fin m₂ ⊕ Fin n) ⊕ Empty)))).map
          (fun gs => gs.map GS.toGate))),
      mkCircuit_wellFormed [], ?_, ?_, ?_, ?_⟩
    · apply mkCircuit_uses
      intro L hL
      simp only [List.map_nil, List.mem_singleton] at hL
      subst hL
      exact initLayer_good _ (fun v => trivial)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, add_zero]
      exact le_max_of_le_right (by omega)
    · have h0 : ((m₁ : ℝ) * (m₂ : ℝ) * (n : ℝ)) = 0 := by
        rcases hmn with rfl | rfl | rfl <;> simp
      simp only [List.map_nil, List.length_cons, List.length_nil]
      rw [h0, Real.logb_zero]; norm_num
    · intro ζ
      apply mkCircuit_postRun [] (addBilinMap B)
      intro x
      rw [addBilinMap_degen B hmn x]; rfl
  · push_neg at hmn
    obtain ⟨h1, h2, h3⟩ := hmn
    have hm1 : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.2 h1
    have hm2 : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.2 h2
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 h3
    refine ⟨BN m₁ m₂ n, inferInstance, inferInstance, Empty, (LsB B).length, mkCircuit (LsB B),
      LsB_wf B, LsB_uses B, ?_, ?_, fun ζ => LsB_postRun B ζ⟩
    · have a1 := pow_clog_lt (m₂ * n) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have a2 := pow_clog_lt (m₁ * n) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have a3 := pow_clog_lt (m₁ * m₂) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have hc : Fintype.card (BN m₁ m₂ n) = (m₁ + (m₂ + n)) +
          ((m₁ * 2 ^ Nat.clog 2 (m₂ * n) + m₂ * 2 ^ Nat.clog 2 (m₁ * n)) +
            2 ^ Nat.clog 2 (m₁ * m₂) * n) := by
        simp [BN, BAnc, instFintypeBN, instFintypeBAnc, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_fun]
      rw [hc]
      apply le_max_of_le_left
      have b1 : m₁ * 2 ^ Nat.clog 2 (m₂ * n) ≤ m₁ * (2 * (m₂ * n)) :=
        Nat.mul_le_mul_left _ a1.le
      have b2 : m₂ * 2 ^ Nat.clog 2 (m₁ * n) ≤ m₂ * (2 * (m₁ * n)) :=
        Nat.mul_le_mul_left _ a2.le
      have b3 : 2 ^ Nat.clog 2 (m₁ * m₂) * n ≤ (2 * (m₁ * m₂)) * n :=
        Nat.mul_le_mul_right _ a3.le
      have c1 : m₁ ≤ m₁ * m₂ * n := by
        calc m₁ = m₁ * 1 * 1 := by ring
          _ ≤ m₁ * m₂ * n := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hm2) hn1
      have c2 : m₂ ≤ m₁ * m₂ * n := by
        calc m₂ = 1 * m₂ * 1 := by ring
          _ ≤ m₁ * m₂ * n := Nat.mul_le_mul (Nat.mul_le_mul hm1 le_rfl) hn1
      have c3 : n ≤ m₁ * m₂ * n := by
        calc n = 1 * 1 * n := by ring
          _ ≤ m₁ * m₂ * n := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm2) le_rfl
      nlinarith
    · rw [LsB_length]
      have e1 := clog_le_logb (m₂ * n) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have e2 := clog_le_logb (m₁ * n) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have e3 := clog_le_logb (m₁ * m₂) (Nat.one_le_iff_ne_zero.2 (by positivity))
      push_cast at e1 e2 e3
      have hm1' : (0:ℝ) < m₁ := by exact_mod_cast hm1
      have hm2' : (0:ℝ) < m₂ := by exact_mod_cast hm2
      have hn' : (0:ℝ) < n := by exact_mod_cast hn1
      rw [Real.logb_mul hm2'.ne' hn'.ne'] at e1
      rw [Real.logb_mul hm1'.ne' hn'.ne'] at e2
      rw [Real.logb_mul hm1'.ne' hm2'.ne'] at e3
      rw [Real.logb_mul (by positivity) hn'.ne', Real.logb_mul hm1'.ne' hm2'.ne']
      have f1 : 0 ≤ Real.logb 2 (m₁ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)
      have f2 : 0 ≤ Real.logb 2 (m₂ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm2)
      have f3 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      push_cast
      linarith

end C75

open AdvFTQC.AlphabetReduction in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (∀ (m n : ℕ) (A : (Fin m → F) →ₗ[F] (Fin n → F)),
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
        (Q : Circuit F N (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) M T),
        Q.IsWellFormed ∧ Q.UsesGateSet IsCXInit ∧
        Fintype.card N ≤ max (8 * m * n) (m + n) ∧
        (T : ℝ) ≤ 4 * Real.logb 2 (n * m) + 32 ∧
        ∀ ζ : M → ℂ, Q.postRun ζ =
          AdvFTQC.Gadgets.sandwich (basisMapOp (addLinMap A)) (basisMapOp (addLinMap A))ᴴ) ∧
    (∀ (m₁ m₂ n : ℕ) (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F)),
      ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (M : Type) (T : ℕ)
        (Q : Circuit F N (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) M T),
        Q.IsWellFormed ∧ Q.UsesGateSet IsCXCCXInit ∧
        Fintype.card N ≤ max (16 * m₁ * m₂ * n) (m₁ + m₂ + n) ∧
        (T : ℝ) ≤ 8 * Real.logb 2 (m₁ * m₂ * n) + 64 ∧
        ∀ ζ : M → ℂ, Q.postRun ζ =
          AdvFTQC.Gadgets.sandwich (basisMapOp (addBilinMap B)) (basisMapOp (addBilinMap B))ᴴ) :=
  ⟨fun m n A => C75.part1 m n A, fun m₁ m₂ n B => C75.part2 m₁ m₂ n B⟩
