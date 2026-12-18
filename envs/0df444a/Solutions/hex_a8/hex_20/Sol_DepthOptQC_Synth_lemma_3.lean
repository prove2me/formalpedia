-- Prove2me | solution 1 for DepthOptQC.Synth.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:58:03.877194+00:00
-- url     : https://prove2.me/submissions/16e7ad0b-97aa-4707-87f9-ecdf54a65de3

import Definitions.hex_9e.hex_06.Def_DepthOptQC_Synth_CleanlyComputes
import Definitions.hex_51.hex_10.Def_DepthOptQC_Synth_thresh
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open DepthOptQC.Synth
open QAlgorithms

namespace L3

/-! ## Classical (permutation) semantics -/

/-- the permutation matrix of a function on basis states -/
noncomputable def permMat {n : ℕ} (F : Qubits n → Qubits n) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if y = F z then 1 else 0

lemma permMat_mul {n : ℕ} (F G : Qubits n → Qubits n) :
    permMat F * permMat G = permMat (F ∘ G) := by
  ext y z
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (G z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma permMat_id {n : ℕ} : permMat (id : Qubits n → Qubits n) = 1 := by
  ext y z
  simp [permMat, Matrix.one_apply]

lemma act_permMat_ket {n : ℕ} (F : Qubits n → Qubits n) (z : Qubits n) :
    act (permMat F) (ket z) = ket (F z) := by
  unfold act ket
  ext y
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.single_apply,
    PiLp.toLp_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ## Reversible gates -/

/-- a reversible gate: NOT on `t`, CNOT `c → t`, or Toffoli `c₁ c₂ → t` -/
inductive RG (n : ℕ) where
  | x (t : Fin n)
  | cx (c t : Fin n)
  | ccx (c₁ c₂ t : Fin n)

namespace RG

variable {n : ℕ}

def targ : RG n → Fin n
  | x t => t
  | cx _ t => t
  | ccx _ _ t => t

/-- the control value -/
def ctrl : RG n → Qubits n → Bool
  | x _ => fun _ => true
  | cx c _ => fun z => z c
  | ccx c₁ c₂ _ => fun z => z c₁ && z c₂

/-- the wires of the gate -/
def wires : RG n → Set (Fin n)
  | x t => {t}
  | cx c t => {c, t}
  | ccx c₁ c₂ t => {c₁, c₂, t}

/-- the control wires -/
def cwires : RG n → Set (Fin n)
  | x _ => ∅
  | cx c _ => {c}
  | ccx c₁ c₂ _ => {c₁, c₂}

def Valid : RG n → Prop
  | x _ => True
  | cx c t => c ≠ t
  | ccx c₁ c₂ t => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t

/-- the classical action -/
def fn (g : RG n) (z : Qubits n) : Qubits n :=
  Function.update z g.targ (xor (z g.targ) (g.ctrl z))

lemma targ_mem (g : RG n) : g.targ ∈ g.wires := by
  cases g <;> simp [targ, wires]

lemma cwires_sub (g : RG n) : g.cwires ⊆ g.wires := by
  cases g <;> intro w hw <;>
    simp only [cwires, wires, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hw ⊢ <;>
    tauto

lemma targ_not_cwires (g : RG n) (hg : g.Valid) : g.targ ∉ g.cwires := by
  cases g with
  | x t => simp [cwires]
  | cx c t => simp only [targ, cwires, Set.mem_singleton_iff]; exact fun h => hg h.symm
  | ccx c₁ c₂ t =>
    simp only [targ, cwires, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hg.2.1 h.symm, fun h => hg.2.2 h.symm⟩

/-- the control value depends only on the control wires -/
lemma ctrl_congr (g : RG n) (z z' : Qubits n) (h : ∀ w ∈ g.cwires, z w = z' w) :
    g.ctrl z = g.ctrl z' := by
  cases g with
  | x t => rfl
  | cx c t => exact h c (by simp [cwires])
  | ccx c₁ c₂ t =>
    simp only [ctrl]
    rw [h c₁ (by simp [cwires]), h c₂ (by simp [cwires])]

noncomputable def toffMat : Matrix (Qubits 3) (Qubits 3) ℂ :=
  Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0

lemma mem_x : Gate.ofMatrix1 pauliX ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_cx : Gate.ofMatrix2 cnot ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_ccx : (⟨3, toffMat⟩ : Gate) ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev, toffMat]

def mkX (t : Fin n) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix1 pauliX, mem_x, ⟨![t], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

def mkCX (c t : Fin n) (h : c ≠ t) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix2 cnot, mem_cx, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

noncomputable def mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨⟨3, toffMat⟩, mem_ccx, ⟨![c₁, c₂, t], by
    intro a b hab
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      first | rfl | exact absurd hab h1 | exact absurd hab.symm h1 | exact absurd hab h2 |
        exact absurd hab.symm h2 | exact absurd hab h3 | exact absurd hab.symm h3⟩⟩

/-- the gate application (a NOT on the target for invalid data) -/
noncomputable def toApp : RG n → GateApp QuantumLTF.Membership.gatesRev n
  | x t => mkX t
  | cx c t => if h : c ≠ t then mkCX c t h else mkX t
  | ccx c₁ c₂ t => if h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then mkCCX c₁ c₂ t h else mkX t

lemma range_mkX (t : Fin n) : Set.range (mkX t).wires = {t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![t] : Fin 1 → Fin n) b = t := fun b => Matrix.cons_val_fin_one t ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma range_mkCX (c t : Fin n) (h : c ≠ t) : Set.range (mkCX c t h).wires = {c, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma range_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    Set.range (mkCCX c₁ c₂ t h).wires = {c₁, c₂, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n))
    have : ∀ a : Fin 3, (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

lemma toApp_cx (c t : Fin n) (h : c ≠ t) : toApp (cx c t) = mkCX c t h := dif_pos h

lemma toApp_ccx (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    toApp (ccx c₁ c₂ t) = mkCCX c₁ c₂ t h := dif_pos h

lemma range_toApp (g : RG n) (hg : g.Valid) : Set.range (toApp g).wires = g.wires := by
  cases g with
  | x t => exact range_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact range_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact range_mkCCX c₁ c₂ t hg

lemma embed_mkX (t : Fin n) : embedOp (mkX t).gate.mat (mkX t).wires = permMat (x t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkX t).wires → y a = z a then
      (if y t = z t then (0 : ℂ) else 1) else 0) =
    (if y = Function.update z t (xor (z t) true) then 1 else 0)
  simp only [range_mkX, Set.mem_singleton_iff, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = t → y a = z a
  · rw [if_pos h1]
    simp only [eq_true h1, and_true]
    cases hy : y t <;> cases hz : z t <;> simp
  · rw [if_neg h1]
    simp [h1]

lemma embed_mkCX (c t : Fin n) (h : c ≠ t) :
    embedOp (mkCX c t h).gate.mat (mkCX c t h).wires = permMat (cx c t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCX c t h).wires → y a = z a then
      (if y c = z c ∧ y t = xor (z t) (z c) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c)) then 1 else 0)
  simp only [range_mkCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c = z c
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c
        · rw [hac]; exact h2
        · exact h1 a ⟨hac, ha⟩
      simp only [h2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 (h3 c h)
      simp [h2, this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2)
    simp [this]

lemma embed_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    embedOp (mkCCX c₁ c₂ t h).gate.mat (mkCCX c₁ c₂ t h).wires = permMat (ccx c₁ c₂ t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCCX c₁ c₂ t h).wires → y a = z a then
      (if y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c₁ && z c₂)) then 1 else 0)
  simp only [range_mkCCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c₁ ∧ ¬a = c₂ ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c₁ = z c₁ ∧ y c₂ = z c₂
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c₁
        · rw [hac]; exact h2.1
        · by_cases hac2 : a = c₂
          · rw [hac2]; exact h2.2
          · exact h1 a ⟨hac, hac2, ha⟩
      simp only [h2.1, h2.2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 ⟨h3 c₁ h.2.1, h3 c₂ h.2.2⟩
      have h2' : ¬ (y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂)) :=
        fun hh => h2 ⟨hh.1, hh.2.1⟩
      rw [if_neg h2']
      simp [this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2.2)
    simp [this]

lemma embed_toApp (g : RG n) (hg : g.Valid) :
    embedOp (toApp g).gate.mat (toApp g).wires = permMat g.fn := by
  cases g with
  | x t => exact embed_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact embed_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact embed_mkCCX c₁ c₂ t hg

end RG

open RG

lemma unitary_map {n : ℕ} (gs : List (RG n)) (hv : ∀ g ∈ gs, g.Valid) :
    Circuit.unitary (gs.map toApp) = permMat (fun z => gs.foldl (fun z g => g.fn z) z) := by
  unfold Circuit.unitary
  induction gs with
  | nil => exact permMat_id.symm
  | cons g gs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.map_map]
    have ih' := ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_map] at ih'
    rw [ih', embed_toApp g (hv g List.mem_cons_self), permMat_mul]
    rfl

/-! ## Layers of disjoint reversible gates -/

section layers

variable {n : ℕ}

lemma any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma pw_mem {α : Type} (R : α → α → Prop) (hsymm : ∀ a b, R a b → R b a) :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons c l ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsymm _ _ (hp.1 a ha')
      · exact ih hp.2 a ha' b hb' hab

def LayerOK (gs : List (RG n)) : Prop :=
  (∀ g ∈ gs, g.Valid) ∧ gs.Pairwise (fun g h => Disjoint g.wires h.wires)

open Classical in
noncomputable def mkLayer (gs : List (RG n)) : Layer QuantumLTF.Membership.gatesRev n :=
  if h : LayerOK gs then
    ⟨gs.map toApp, by
      rw [List.pairwise_map]
      refine h.2.imp_of_mem ?_
      intro a b ha hb hab
      rw [range_toApp a (h.1 a ha), range_toApp b (h.1 b hb)]
      exact hab⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayer_gates (gs : List (RG n)) (h : LayerOK gs) : (mkLayer gs).gates = gs.map toApp := by
  unfold mkLayer; rw [dif_pos h]

lemma mkLayer_len (gs : List (RG n)) : (mkLayer gs).gates.length ≤ gs.length := by
  unfold mkLayer
  split_ifs
  · simp
  · simp

noncomputable def mkLC (ls : List (List (RG n))) : LayeredCircuit QuantumLTF.Membership.gatesRev n :=
  ls.map mkLayer

lemma mkLC_depth (ls : List (List (RG n))) : (mkLC ls).depth = ls.length := by
  simp [mkLC, LayeredCircuit.depth]

lemma mkLC_size (ls : List (List (RG n))) : (mkLC ls).size ≤ (ls.map List.length).sum := by
  unfold mkLC LayeredCircuit.size
  rw [List.map_map]
  apply List.sum_le_sum
  intro gs _
  exact mkLayer_len gs

/-- the classical action of a list of layers -/
def evalL (ls : List (List (RG n))) (z : Qubits n) : Qubits n :=
  ls.foldl (fun z gs => gs.foldl (fun z g => g.fn z) z) z

lemma mkLC_unitary (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) :
    (mkLC ls).unitary = permMat (evalL ls) := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit mkLC
  have hflat : ((ls.map mkLayer).map Layer.gates).flatten = (ls.flatten).map toApp := by
    rw [List.map_map, List.map_flatten]
    congr 1
    apply List.map_congr_left
    intro gs hgs
    exact mkLayer_gates gs (h gs hgs)
  rw [hflat, unitary_map]
  · congr 1
    funext z
    unfold evalL
    rw [List.foldl_flatten]
  · intro g hg
    obtain ⟨gs, hgs, hg'⟩ := List.mem_flatten.mp hg
    exact (h gs hgs).1 g hg'

lemma evalL_append (l₁ l₂ : List (List (RG n))) (z : Qubits n) :
    evalL (l₁ ++ l₂) z = evalL l₂ (evalL l₁ z) := by
  unfold evalL; rw [List.foldl_append]

/-- one layer acts by independent xor-updates of its targets -/
lemma fold_layer (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (w : Fin n) :
    gs.foldl (fun z g => g.fn z) z w = xor (z w) (gs.any (fun g => decide (g.targ = w) && g.ctrl z)) := by
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hv, hp⟩ := h
    rw [List.pairwise_cons] at hp
    have h' : LayerOK gs := ⟨fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'), hp.2⟩
    rw [List.foldl_cons, ih h' (g.fn z)]
    have hctrl : ∀ g' ∈ gs, g'.ctrl (g.fn z) = g'.ctrl z := by
      intro g' hg'
      apply ctrl_congr
      intro w' hw'
      have hne : w' ≠ g.targ := by
        intro he
        have hd := hp.1 g' hg'
        exact Set.disjoint_left.mp hd (he ▸ targ_mem g) (cwires_sub g' hw')
      simp [fn, Function.update_of_ne hne]
    have hany : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl (g.fn z)) =
        (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) := by
      apply any_congr_mem
      intro g' hg'
      rw [hctrl g' hg']
    rw [hany, List.any_cons]
    by_cases hw : g.targ = w
    · have hnone : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
        rw [List.any_eq_false]
        intro g' hg'
        have hd := hp.1 g' hg'
        have : g'.targ ≠ w := by
          intro he
          exact Set.disjoint_left.mp hd (hw ▸ targ_mem g) (he ▸ targ_mem g')
        simp [this]
      rw [hnone]
      subst hw
      simp [fn]
    · simp [fn, Function.update_of_ne (Ne.symm hw), hw]

/-- the controls of a layer are not changed by it -/
lemma layer_ctrl_fixed (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (g : RG n) (hg : g ∈ gs) :
    g.ctrl (gs.foldl (fun z g => g.fn z) z) = g.ctrl z := by
  apply ctrl_congr
  intro w hw
  rw [fold_layer gs h]
  have : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
    rw [List.any_eq_false]
    intro g' hg'
    have : g'.targ ≠ w := by
      intro he
      by_cases hgg : g' = g
      · subst hgg
        exact targ_not_cwires g' (h.1 g' hg') (he ▸ hw)
      · obtain ⟨_, hp⟩ := h
        have hd : Disjoint g'.wires g.wires :=
          pw_mem _ (fun (a b : RG n) (hab : Disjoint a.wires b.wires) => hab.symm) gs hp g' hg' g hg hgg
        exact Set.disjoint_left.mp hd (targ_mem g') (he ▸ cwires_sub g hw)
    simp [this]
  rw [this, Bool.xor_false]

/-- a layer is an involution -/
lemma layer_invol (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) :
    gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z) = z := by
  funext w
  rw [fold_layer gs h, fold_layer gs h]
  have : (gs.any fun g => decide (g.targ = w) && g.ctrl (gs.foldl (fun z g => g.fn z) z)) =
      (gs.any fun g => decide (g.targ = w) && g.ctrl z) := by
    apply any_congr_mem
    intro g hg
    rw [layer_ctrl_fixed gs h z g hg]
  rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma evalL_reverse (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) (z : Qubits n) :
    evalL ls.reverse (evalL ls z) = z := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    rw [List.reverse_cons, evalL_append]
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => h gs' (List.mem_cons_of_mem _ hgs'))]
    show (gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z)) = z
    exact layer_invol gs (h gs List.mem_cons_self) z

lemma fold_untouched (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) z w = z w := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    simp [fn, Function.update_of_ne hne]

lemma fold_update (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) (Function.update z w v) =
      Function.update (gs.foldl (fun z g => g.fn z) z) w v := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, List.foldl_cons]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    have hc : g.ctrl (Function.update z w v) = g.ctrl z := by
      apply ctrl_congr
      intro w' hw'
      have : w' ≠ w := fun he => hw g List.mem_cons_self (he ▸ cwires_sub g hw')
      rw [Function.update_of_ne this]
    have : g.fn (Function.update z w v) = Function.update (g.fn z) w v := by
      unfold fn
      rw [hc, Function.update_of_ne (Ne.symm hne), Function.update_comm (Ne.symm hne)]
    rw [this, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]

/-- wires untouched by every gate keep their values -/
lemma evalL_untouched (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) : ∀ z : Qubits n, evalL ls z w = z w := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]
    exact fold_untouched gs w (hw gs List.mem_cons_self) z

/-- updating an untouched wire commutes with the layers -/
lemma evalL_update (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, evalL ls (Function.update z w v) = Function.update (evalL ls z) w v := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : ∀ z', evalL (gs :: ls) z' = evalL ls (gs.foldl (fun z g => g.fn z) z') := fun _ => rfl
    rw [h1, h1, fold_update gs w (hw gs List.mem_cons_self) v z,
      ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]

end layers

end L3

namespace L3

/-! ## Block comparison arithmetic -/

def bv (b : Bool) : ℕ := if b then 1 else 0

lemma bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- the value of the bits `j·2^r, …, (j+1)·2^r − 1` -/
def blk (bits : ℕ → Bool) (r j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2 ^ r), 2 ^ t * bv (bits (j * 2 ^ r + t))

lemma blk_zero (bits : ℕ → Bool) (j : ℕ) : blk bits 0 j = bv (bits j) := by
  simp [blk]

lemma blk_succ (bits : ℕ → Bool) (r j : ℕ) :
    blk bits (r + 1) j = blk bits r (2 * j) + 2 ^ (2 ^ r) * blk bits r (2 * j + 1) := by
  unfold blk
  rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    congr 3
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [pow_add]
    have : j * (2 ^ r + 2 ^ r) + (2 ^ r + t) = (2 * j + 1) * 2 ^ r + t := by ring
    rw [this]
    ring

lemma geom_lt (bits : ℕ → ℕ) (hb : ∀ t, bits t ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, 2 ^ t * bits t < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hb k
    have h2 : 2 ^ k * bits k ≤ 2 ^ k := by nlinarith [Nat.two_pow_pos k]
    omega

lemma blk_lt (bits : ℕ → Bool) (r j : ℕ) : blk bits r j < 2 ^ (2 ^ r) :=
  geom_lt (fun t => bv (bits (j * 2 ^ r + t))) (fun t => bv_le _) _

lemma lex_lt (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b < a' + B * b' ↔ b < b' ∨ (b = b' ∧ a < a') := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact Or.inl hb
    · subst hb; right; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro (hb | ⟨rfl, hab⟩)
    · have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · omega

lemma lex_eq (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b = a' + B * b' ↔ b = b' ∧ a = a' := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exfalso
      have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · subst hb; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- equality summary of a block -/
def EV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j = blk bm r j)

/-- less-than summary of a block -/
def LV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j < blk bm r j)

lemma EV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    EV bx bm (r + 1) j = (EV bx bm r (2 * j + 1) && EV bx bm r (2 * j)) := by
  unfold EV
  rw [blk_succ, blk_succ]
  simp only [lex_eq _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _), Bool.decide_and]

lemma LV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    LV bx bm (r + 1) j = xor (LV bx bm r (2 * j + 1)) (EV bx bm r (2 * j + 1) && LV bx bm r (2 * j)) := by
  unfold LV EV
  rw [blk_succ, blk_succ]
  simp only [lex_lt _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _)]
  by_cases h1 : blk bx r (2 * j + 1) < blk bm r (2 * j + 1)
  · have h2 : ¬ blk bx r (2 * j + 1) = blk bm r (2 * j + 1) := by omega
    simp [h1, h2]
  · by_cases h2 : blk bx r (2 * j + 1) = blk bm r (2 * j + 1)
    · simp [h1, h2]
    · simp [h1, h2]

lemma EV_zero (bx bm : ℕ → Bool) (j : ℕ) : EV bx bm 0 j = (bx j == bm j) := by
  unfold EV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma LV_zero (bx bm : ℕ → Bool) (j : ℕ) : LV bx bm 0 j = (!bx j && bm j) := by
  unfold LV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma blk_root (bits : ℕ → Bool) (l : ℕ) :
    blk bits l 0 = ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bits t) := by
  simp [blk]

lemma sum_testBit (M K : ℕ) (hM : M < 2 ^ K) :
    ∑ t ∈ Finset.range K, 2 ^ t * bv (M.testBit t) = M := by
  induction K generalizing M with
  | zero => simp at hM; subst hM; simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have h2 : M / 2 < 2 ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hM; exact hM
    have : ∑ t ∈ Finset.range K, 2 ^ (t + 1) * bv (M.testBit (t + 1)) =
        2 * ∑ t ∈ Finset.range K, 2 ^ t * bv ((M / 2).testBit t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [this, ih (M / 2) h2]
    have h0 : bv (M.testBit 0) = M % 2 := by
      unfold bv
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]
    simp only [pow_zero, one_mul, h0]
    omega

lemma sum_bits (m l : ℕ) (hml : m ≤ 2 ^ l) (x : Fin m → Bool) :
    ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) =
      intVal x := by
  unfold intVal
  rw [← Finset.sum_range_add_sum_Ico _ hml]
  have h0 : ∑ t ∈ Finset.Ico m (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have : ¬ t < m := by simp at ht; omega
    simp [this, bv]
  rw [h0, add_zero, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.is_lt, dif_pos, Fin.eta, bv]
  split_ifs <;> simp

end L3

namespace L3

/-! ## Wires of the comparison tree -/

section wires

variable (m l : ℕ)

/-- tree nodes `(r, j)` with `r ≤ l` and `j < 2^(l-r)` -/
abbrev Node := {p : Fin (l + 1) × Fin (2 ^ l) // p.2.val < 2 ^ (l - p.1.val)}

/-- ancilla labels: `false` = equality bit, `true` = less-than bit -/
abbrev Anc := Bool × Node l

noncomputable def eA : Anc l ≃ Fin (Fintype.card (Anc l)) := Fintype.equivFin (Anc l)

abbrev NW := m + 1 + Fintype.card (Anc l)

def inW (j : Fin m) : Fin (NW m l) := Fin.castAdd _ (Fin.castAdd 1 j)

def outW : Fin (NW m l) := Fin.castAdd _ (Fin.natAdd m (0 : Fin 1))

noncomputable def ancW (q : Anc l) : Fin (NW m l) := Fin.natAdd (m + 1) (eA l q)

variable {m l}

lemma inW_val (j : Fin m) : (inW m l j).val = j.val := rfl
lemma outW_val : (outW m l).val = m := rfl
lemma ancW_val (q : Anc l) : (ancW m l q).val = m + 1 + (eA l q).val := rfl

lemma inW_inj {j j' : Fin m} (h : inW m l j = inW m l j') : j = j' := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [inW_val] using this

lemma ancW_inj {q q' : Anc l} (h : ancW m l q = ancW m l q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancW_val] at this
  exact (eA l).injective (Fin.ext (by omega))

lemma inW_ne_out (j : Fin m) : inW m l j ≠ outW m l := by
  intro h; have := congrArg Fin.val h; simp [inW_val, outW_val] at this; omega

lemma inW_ne_anc (j : Fin m) (q : Anc l) : inW m l j ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [inW_val, ancW_val] at this; omega

lemma out_ne_anc (q : Anc l) : outW m l ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [outW_val, ancW_val] at this; omega

/-- the assembled basis state: input `x`, output bit `b`, ancillas `v` -/
noncomputable def asm (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : Qubits (NW m l) :=
  Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun k => v ((eA l).symm k))

lemma asm_in (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (j : Fin m) :
    asm x b v (inW m l j) = x j := by
  simp [asm, inW, Fin.append_left]

lemma asm_out (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : asm x b v (outW m l) = b := by
  simp [asm, outW, Fin.append_left, Fin.append_right]

lemma asm_anc (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (q : Anc l) :
    asm x b v (ancW m l q) = v q := by
  simp [asm, ancW, Fin.append_right]

/-- every wire is an input, the output or an ancilla -/
lemma wire_cases (w : Fin (NW m l)) :
    (∃ j, w = inW m l j) ∨ w = outW m l ∨ ∃ q, w = ancW m l q := by
  refine Fin.addCases (fun w1 => ?_) (fun k => ?_) w
  · refine Fin.addCases (fun j => ?_) (fun o => ?_) w1
    · exact Or.inl ⟨j, rfl⟩
    · right; left
      have : o = 0 := Subsingleton.elim _ _
      subst this; rfl
  · right; right
    refine ⟨(eA l).symm k, ?_⟩
    simp [ancW]

lemma asm_ext (x x' : Fin m → Bool) (b b' : Bool) (v v' : Anc l → Bool) (hx : x = x') (hb : b = b')
    (hv : v = v') : asm (l := l) x b v = asm x' b' v' := by
  subst hx hb hv; rfl

lemma state_eq (z : Qubits (NW m l)) (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool)
    (hx : ∀ j, z (inW m l j) = x j) (hb : z (outW m l) = b) (hv : ∀ q, z (ancW m l q) = v q) :
    z = asm x b v := by
  funext w
  rcases wire_cases w with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
  · rw [asm_in, hx]
  · rw [asm_out, hb]
  · rw [asm_anc, hv]

/-- the number of tree nodes -/
lemma card_node : Fintype.card (Node l) ≤ 2 * 2 ^ l := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hr : ∀ r : Fin (l + 1), (∑ j : Fin (2 ^ l), if j.val < 2 ^ (l - r.val) then 1 else 0) =
      2 ^ (l - r.val) := by
    intro r
    have hle : 2 ^ (l - r.val) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    rw [← Finset.card_filter, Fin.card_filter_val_lt]
    exact min_eq_right hle
  simp only [hr]
  -- `∑_{r ≤ l} 2^{l-r} ≤ 2·2^l`
  have key : ∀ L : ℕ, ∑ r : Fin (L + 1), 2 ^ (L - r.val) = 2 * 2 ^ L - 1 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, pow_zero]
      have : ∀ r : Fin (L + 1), 2 ^ (L + 1 - r.val) = 2 * 2 ^ (L - r.val) := by
        intro r
        rw [show L + 1 - r.val = (L - r.val) + 1 by have := r.isLt; omega, pow_succ]; ring
      simp only [this, ← Finset.mul_sum, ih]
      have : 1 ≤ 2 * 2 ^ L := by have := Nat.two_pow_pos L; omega
      rw [pow_succ]
      omega
  rw [key]
  omega

end wires

end L3

namespace L3

section tree

variable {m l : ℕ}

lemma pow_sub_le (l r : ℕ) : 2 ^ (l - r) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- the node `(r, j)` -/
def nd (r j : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) : Node l :=
  ⟨(⟨r, by omega⟩, ⟨j, lt_of_lt_of_le hj (pow_sub_le l r)⟩), hj⟩

@[simp] lemma nd_eq_iff (r j r' j' : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) (hr' : r' ≤ l)
    (hj' : j' < 2 ^ (l - r')) : nd r j hr hj = nd r' j' hr' hj' ↔ r = r' ∧ j = j' := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

@[simp] lemma inW_eq_iff (j j' : Fin m) : inW m l j = inW m l j' ↔ j = j' :=
  ⟨inW_inj, fun h => h ▸ rfl⟩

@[simp] lemma ancW_eq_iff (q q' : Anc l) : ancW m l q = ancW m l q' ↔ q = q' :=
  ⟨ancW_inj, fun h => h ▸ rfl⟩

@[simp] lemma inW_eq_anc (j : Fin m) (q : Anc l) : inW m l j = ancW m l q ↔ False :=
  ⟨inW_ne_anc j q, False.elim⟩

@[simp] lemma anc_eq_inW (j : Fin m) (q : Anc l) : ancW m l q = inW m l j ↔ False :=
  ⟨fun h => inW_ne_anc j q h.symm, False.elim⟩

@[simp] lemma out_eq_anc (q : Anc l) : outW m l = ancW m l q ↔ False :=
  ⟨out_ne_anc q, False.elim⟩

@[simp] lemma anc_eq_out (q : Anc l) : ancW m l q = outW m l ↔ False :=
  ⟨fun h => out_ne_anc q h.symm, False.elim⟩

@[simp] lemma inW_eq_out (j : Fin m) : inW m l j = outW m l ↔ False :=
  ⟨inW_ne_out j, False.elim⟩

@[simp] lemma out_eq_inW (j : Fin m) : outW m l = inW m l j ↔ False :=
  ⟨fun h => inW_ne_out j h.symm, False.elim⟩

variable (m l)

/-- leaf of an input bit -/
def lfi (hml : m ≤ 2 ^ l) (j : Fin m) : Node l := nd 0 j.val (Nat.zero_le _) (by simp; omega)

/-- leaf `j` -/
def lf (j : Fin (2 ^ l)) : Node l := nd 0 j.val (Nat.zero_le _) (by simp)

lemma lfi_eq (hml : m ≤ 2 ^ l) (j : Fin m) : lfi m l hml j = lf l ⟨j.val, by omega⟩ := rfl

/-- children and parent at merge level `i + 1` -/
def chHi (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val + 1) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def chLo (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def par (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd (i.val + 1) j.val (by omega) j.isLt

def root : Node l := nd l 0 le_rfl (by simp)

variable (M : ℕ) (hml : m ≤ 2 ^ l)

noncomputable def LA : List (RG (NW m l)) :=
  (List.finRange m).map (fun j => RG.cx (inW m l j) (ancW m l (false, lfi m l hml j)))

noncomputable def LB : List (RG (NW m l)) :=
  (List.finRange m).flatMap (fun j =>
    if M.testBit j.val then [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else [])

noncomputable def LC : List (RG (NW m l)) :=
  (List.finRange (2 ^ l)).map (fun j => RG.x (ancW m l (M.testBit j.val, lf l j)))

noncomputable def MA (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).flatMap (fun j =>
    [RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (false, chLo l i j)) (ancW m l (false, par l i j)),
     RG.cx (ancW m l (true, chHi l i j)) (ancW m l (true, par l i j))])

noncomputable def MB (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).map (fun j =>
    RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (true, chLo l i j)) (ancW m l (true, par l i j)))

noncomputable def OUTL : List (RG (NW m l)) := [RG.cx (ancW m l (true, root l)) (outW m l)]

noncomputable def FWD : List (List (RG (NW m l))) :=
  [LA m l hml, LB m l M hml, LC m l M] ++ (List.finRange l).flatMap (fun i => [MA m l i, MB m l i])

end tree

end L3

namespace L3

section ok

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma nodup_pw {N : ℕ} (P : Fin N → Fin N → Prop) (h : ∀ a b, a ≠ b → P a b) :
    (List.finRange N).Pairwise P :=
  (List.nodup_finRange N).imp (fun hab => h _ _ hab)

lemma LA_ok : LayerOK (LA m l hml) := by
  constructor
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact inW_ne_anc j _
  · unfold LA
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LB_ok : LayerOK (LB m l M hml) := by
  constructor
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact inW_ne_anc j _
    · simp at hj
  · unfold LB
    rw [List.pairwise_flatMap]
    constructor
    · intro a _; split_ifs <;> simp
    · apply nodup_pw
      intro a b hab x hx y hy
      split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
      subst hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LC_ok : LayerOK (LC m l M) := by
  constructor
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    trivial
  · unfold LC
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simp [RG.wires, lf, hab']


lemma MA_ok (i : Fin l) : LayerOK (MA m l i) := by
  constructor
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg
    · refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
    · show ancW m l (true, chHi l i j) ≠ ancW m l (true, par l i j)
      simp [chHi, par]
  · unfold MA
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil)
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> simp_all
    · apply nodup_pw
      intro a b hab x hx y hy
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 <;>
        rcases h1 with rfl | rfl | rfl <;>
        simp_all [chHi, chLo, par] <;> omega

lemma MB_ok (i : Fin l) : LayerOK (MB m l i) := by
  constructor
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
  · unfold MB
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl <;>
      simp_all [chHi, chLo, par] <;> omega

lemma OUTL_ok : LayerOK (OUTL m l) := by
  constructor
  · intro g hg
    simp only [OUTL, List.mem_singleton] at hg
    subst hg
    exact (out_ne_anc _).symm
  · simp [OUTL]

lemma FWD_ok : ∀ gs ∈ FWD m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [FWD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and] at hgs
  rcases hgs with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
  · exact LA_ok m l hml
  · exact LB_ok m l M hml
  · exact LC_ok m l M
  · exact MA_ok m l i
  · exact MB_ok m l i

end ok

end L3

namespace L3

section evalsec

variable {m l : ℕ}

lemma any_key {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (j0 : Fin N) (hj0 : key j0 = q) (hinj : ∀ j, key j = q → j = j0) :
    (List.finRange N).any (fun j => decide (key j = q) && c j) = c j0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    rw [← hinj j hj.1]; exact hj.2
  · intro h
    exact ⟨j0, List.mem_finRange _, by simp [hj0, h]⟩

lemma any_key_none {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (h : ∀ j, key j ≠ q) : (List.finRange N).any (fun j => decide (key j = q) && c j) = false := by
  rw [List.any_eq_false]
  intro j _
  simp [h j]

lemma any_none' {n : ℕ} (gs : List (RG n)) (w : Fin n) (z : Qubits n) (h : ∀ g ∈ gs, g.targ ≠ w) :
    gs.any (fun g => decide (g.targ = w) && g.ctrl z) = false := by
  rw [List.any_eq_false]
  intro g hg
  simp [h g hg]

/-- one layer on an assembled state whose targets are all ancillas -/
lemma fold_asm (gs : List (RG (NW m l))) (hok : LayerOK gs) (x : Fin m → Bool) (b : Bool)
    (v v' : Anc l → Bool) (htg : ∀ g ∈ gs, ∃ q, g.targ = ancW m l q)
    (hv : ∀ q, xor (v q) (gs.any (fun g => decide (g.targ = ancW m l q) && g.ctrl (asm x b v))) = v' q) :
    gs.foldl (fun z g => g.fn z) (asm x b v) = asm x b v' := by
  apply state_eq
  · intro j
    rw [fold_layer gs hok, asm_in, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact inW_ne_anc j q he.symm
  · rw [fold_layer gs hok, asm_out, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact out_ne_anc q he.symm
  · intro q
    rw [fold_layer gs hok, asm_anc]
    exact hv q

/-- the padded input bits -/
def bx (x : Fin m → Bool) (t : ℕ) : Bool := if h : t < m then x ⟨t, h⟩ else false

lemma nd_eq_mk (r' j' : ℕ) (hr : r' ≤ l) (hj : j' < 2 ^ (l - r')) (r : Fin (l + 1)) (jj : Fin (2 ^ l))
    (hp : jj.val < 2 ^ (l - r.val)) :
    nd r' j' hr hj = (⟨(r, jj), hp⟩ : Node l) ↔ r' = r.val ∧ j' = jj.val := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

variable (m l) (M : ℕ) (hml : m ≤ 2 ^ l)

/-- ancillas after the first leaf layer -/
def vA (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.1 = false ∧ q.2.1.1.val = 0 then bx x q.2.1.2.val else false

lemma LA_eval (x : Fin m → Bool) (b : Bool) :
    (LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)) = asm x b (vA m l x) := by
  apply fold_asm _ (LA_ok m l hml)
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LA, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_in,
      Bool.false_xor]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = false ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (false, lfi m l hml j)) x _ ⟨jj.val, hjm⟩]
      · simp [vA, bx, hr, hjm]
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA]
        split_ifs with h2
        · have : ¬ jj.val < m := fun h3 => hq ⟨h2.1, h2.2, h3⟩
          simp [bx, this]
        · rfl
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩


lemma any_ite_single {n : ℕ} (c : Bool) (g : RG n) (P : RG n → Bool) :
    (if c then [g] else []).any P = (c && P g) := by
  cases c <;> simp

/-- ancillas after the second leaf layer -/
def vB (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = 0 then (if q.1 then (bx x q.2.1.2.val && M.testBit q.2.1.2.val) else bx x q.2.1.2.val)
  else false

lemma LB_eval (x : Fin m → Bool) (b : Bool) :
    (LB m l M hml).foldl (fun z g => g.fn z) (asm x b (vA m l x)) = asm x b (vB m l M x) := by
  apply fold_asm _ (LB_ok m l M hml)
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact ⟨_, rfl⟩
    · simp at hj
  · intro q
    simp only [LB, List.any_flatMap, any_ite_single, RG.targ, RG.ctrl, ancW_eq_iff, asm_in]
    have e : ∀ j : Fin m, (M.testBit j.val && (decide ((true, lfi m l hml j) = q) && x j)) =
        (decide ((true, lfi m l hml j) = q) && (M.testBit j.val && x j)) := by
      intro j; cases M.testBit j.val <;> cases decide ((true, lfi m l hml j) = q) <;> rfl
    simp only [e]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (true, lfi m l hml j)) (fun j => M.testBit j.val && x j) _ ⟨jj.val, hjm⟩]
      · simp only [vA, vB, bx, hr, hjm, dif_pos, if_true, Bool.false_xor, true_and,
          Bool.true_eq_false, false_and, if_false, Bool.xor_false]
        exact Bool.and_comm _ _
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA, vB, Bool.xor_false]
        by_cases hr : r.val = 0
        · cases c
          · simp [hr]
          · have : ¬ jj.val < m := fun h3 => hq ⟨rfl, hr, h3⟩
            simp [hr, bx, this]
        · simp [hr]
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩

/-- the summaries up to level `R` -/
def vR (R : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val ≤ R then
    (if q.1 then LV (bx x) M.testBit q.2.1.1.val q.2.1.2.val
      else EV (bx x) M.testBit q.2.1.1.val q.2.1.2.val)
  else false

lemma LC_eval (x : Fin m → Bool) (b : Bool) :
    (LC m l M).foldl (fun z g => g.fn z) (asm x b (vB m l M x)) = asm x b (vR m l M 0 x) := by
  apply fold_asm _ (LC_ok m l M)
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LC, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, Bool.and_true]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = M.testBit jj.val ∧ r.val = 0
    · obtain ⟨rfl, hr⟩ := hq
      have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (M.testBit jj.val, (⟨(r, jj), hp⟩ : Node l)))) = true := by
        rw [List.any_eq_true]
        exact ⟨jj, List.mem_finRange _, by simp [lf, nd_eq_mk, hr]⟩
      rw [e]
      simp only [vB, vR, hr, le_refl, if_true, EV_zero, LV_zero]
      cases h : M.testBit jj.val <;> cases hbx : bx x jj.val <;> simp [h, hbx]
    · have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (c, (⟨(r, jj), hp⟩ : Node l)))) = false := by
        rw [List.any_eq_false]
        intro j _
        simp only [decide_eq_true_eq, Prod.mk.injEq, lf, nd_eq_mk]
        rintro ⟨h1, h2, h3⟩
        apply hq
        refine ⟨?_, h2.symm⟩
        have : j = jj := Fin.ext h3
        subst this; exact h1.symm
      rw [e, Bool.xor_false]
      simp only [vB, vR]
      by_cases hr : r.val = 0
      · have hc : c ≠ M.testBit jj.val := fun h => hq ⟨h, hr⟩
        simp only [hr, le_refl, if_true, EV_zero, LV_zero]
        cases c <;> cases h : M.testBit jj.val <;> simp_all
      · have : ¬ r.val ≤ 0 := by omega
        simp [hr, this]


lemma any_or_split {α : Type} (l : List α) (p q : α → Bool) :
    l.any (fun a => p a || q a) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih]
    cases p a <;> cases q a <;> simp

/-- the ancillas between the two merge layers of level `i + 1` -/
def vMid (i : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = i + 1 then
    (if q.1 then LV (bx x) M.testBit i (2 * q.2.1.2.val + 1)
      else EV (bx x) M.testBit (i + 1) q.2.1.2.val)
  else vR m l M i x q

lemma MA_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MA m l i).foldl (fun z g => g.fn z) (asm x b (vR m l M i.val x)) = asm x b (vMid m l M i.val x) := by
  apply fold_asm _ (MA_ok m l i)
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg <;> exact ⟨_, rfl⟩
  · intro q
    simp only [MA, List.any_flatMap, List.any_cons, List.any_nil, Bool.or_false, RG.targ, RG.ctrl,
      ancW_eq_iff, asm_anc]
    rw [any_or_split]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hr : r.val = i.val + 1
    · have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      have hkeyF : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((false, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = false ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hkeyT : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((true, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = true ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hvR : vR m l M i.val x (c, ⟨(r, jj), hp⟩) = false := by
        unfold vR; rw [if_neg]; show ¬ r.val ≤ i.val; omega
      rw [hvR, Bool.false_xor]
      cases c
      · rw [any_key (fun j => (false, par l i j)) _ _ j0 ((hkeyF j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyF j).mp hj).2)]
        rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          have := ((hkeyT j).mp hj).1; simp at this)]
        simp only [Bool.or_false, vMid, hr, if_true, Bool.false_eq_true, if_false, vR, chHi, chLo, nd,
          le_refl, EV_succ]
        rfl
      · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          have := ((hkeyF j).mp hj).1; simp at this)]
        rw [any_key (fun j => (true, par l i j)) _ _ j0 ((hkeyT j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyT j).mp hj).2)]
        simp only [Bool.false_or, vMid, hr, if_true, vR, chHi, nd, le_refl]
        rfl
    · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm),
        any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm)]
      simp only [Bool.or_false, Bool.xor_false, vMid, hr, if_false]

lemma MB_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MB m l i).foldl (fun z g => g.fn z) (asm x b (vMid m l M i.val x)) =
      asm x b (vR m l M (i.val + 1) x) := by
  apply fold_asm _ (MB_ok m l i)
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [MB, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_anc]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = i.val + 1
    · obtain ⟨rfl, hr⟩ := hq
      have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      rw [any_key (fun j => (true, par l i j)) _ _ j0 (by simp [par, nd_eq_mk, j0, hr])
        (fun j hj => by
          simp only [Prod.mk.injEq, true_and, par, nd_eq_mk] at hj
          exact Fin.ext hj.2)]
      have h1 : i.val ≠ i.val + 1 := by omega
      simp only [vMid, vR, hr, if_true, chHi, chLo, nd, h1, if_false, le_refl, Bool.false_eq_true,
        LV_succ]
      first | rfl | simp
    · rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj
          exact hq ⟨hj.1.symm, hj.2.1.symm⟩)]
      rw [Bool.xor_false]
      simp only [vMid, vR]
      by_cases hr : r.val = i.val + 1
      · have hc : c = false := by
          cases c
          · rfl
          · exact absurd ⟨rfl, hr⟩ hq
        subst hc
        simp [hr]
      · by_cases hle : r.val ≤ i.val
        · have : r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]
        · have : ¬ r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]

end evalsec

end L3

namespace L3

section chain

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma leaf_eval (x : Fin m → Bool) (b : Bool) :
    evalL [LA m l hml, LB m l M hml, LC m l M] (asm x b (fun _ => false)) = asm x b (vR m l M 0 x) := by
  show (LC m l M).foldl (fun z g => g.fn z) ((LB m l M hml).foldl (fun z g => g.fn z)
    ((LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)))) = _
  rw [LA_eval, LB_eval, LC_eval]

lemma merge_eval (x : Fin m → Bool) (b : Bool) :
    ∀ k, k ≤ l → evalL (((List.finRange l).take k).flatMap (fun i => [MA m l i, MB m l i]))
      (asm x b (vR m l M 0 x)) = asm x b (vR m l M k x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkl : k < l := hk
    rw [List.take_succ, List.flatMap_append, evalL_append, ih (le_of_lt hkl)]
    have hget : (List.finRange l)[k]? = some ⟨k, hkl⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hkl)]
      simp
    rw [hget]
    show (MB m l ⟨k, hkl⟩).foldl (fun z g => g.fn z) ((MA m l ⟨k, hkl⟩).foldl (fun z g => g.fn z)
      (asm x b (vR m l M k x))) = _
    rw [MA_eval m l M ⟨k, hkl⟩ x b, MB_eval m l M ⟨k, hkl⟩ x b]

lemma fwd_eval (x : Fin m → Bool) (b : Bool) :
    evalL (FWD m l M hml) (asm x b (fun _ => false)) = asm x b (vR m l M l x) := by
  unfold FWD
  rw [evalL_append, leaf_eval]
  have := merge_eval m l M x b l le_rfl
  rwa [List.take_of_length_le (by simp)] at this

lemma out_eval (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) :
    evalL [OUTL m l] (asm x b v) = asm x (xor b (v (true, root l))) v := by
  show (OUTL m l).foldl (fun z g => g.fn z) (asm x b v) = _
  apply state_eq
  · intro j
    rw [fold_layer _ (OUTL_ok m l), asm_in, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]
  · rw [fold_layer _ (OUTL_ok m l), asm_out]
    simp [OUTL, RG.targ, RG.ctrl, asm_anc]
  · intro q
    rw [fold_layer _ (OUTL_ok m l), asm_anc, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]

/-- the whole clean circuit -/
noncomputable def TOT : List (List (RG (NW m l))) :=
  FWD m l M hml ++ [OUTL m l] ++ (FWD m l M hml).reverse

lemma TOT_ok : ∀ gs ∈ TOT m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [TOT, List.mem_append, List.mem_reverse, List.mem_singleton] at hgs
  rcases hgs with (h | rfl) | h
  · exact FWD_ok m l M hml gs h
  · exact OUTL_ok m l
  · exact FWD_ok m l M hml gs h

lemma TOT_eval (x : Fin m → Bool) (b : Bool) :
    evalL (TOT m l M hml) (asm x b (fun _ => false)) =
      asm x (xor b (vR m l M l x (true, root l))) (fun _ => false) := by
  unfold TOT
  rw [evalL_append, evalL_append, fwd_eval, out_eval, ← fwd_eval m l M hml x]
  exact evalL_reverse _ (FWD_ok m l M hml) _

include hml in
/-- the root summary is the threshold function -/
lemma root_val (hm : 1 ≤ m) (hM : M < 2 ^ m) (x : Fin m → Bool) :
    vR m l M l x (true, root l) = thresh m M x := by
  have h1 : (root l).1.1.val = l := rfl
  have h2 : (root l).1.2.val = 0 := rfl
  simp only [vR, h1, h2, le_refl, if_true, LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  have hMl : M < 2 ^ (2 ^ l) := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hml)
  rw [hx, sum_testBit M _ hMl]

end chain

end L3

namespace L3

section final

lemma two_pow_clog_lt (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < m by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma sum_pair {α β : Type} (L : List α) (A B : α → List β) :
    ((L.flatMap (fun i => [A i, B i])).map List.length).sum =
      (L.map (fun i => (A i).length + (B i).length)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

lemma geom_fin (l : ℕ) : ∑ i : Fin l, 2 ^ (l - (i.val + 1)) < 2 ^ l := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (l - (i + 1))) l]
  have : ∑ i ∈ Finset.range l, 2 ^ (l - (i + 1)) = ∑ i ∈ Finset.range l, 2 ^ (l - 1 - i) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  rw [this, Finset.sum_range_reflect (fun i => 2 ^ i) l]
  have := geom_lt (fun _ => 1) (fun _ => le_refl _) l
  simpa using this

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma FWD_length : (FWD m l M hml).length = 2 * l + 3 := by
  simp [FWD, List.length_flatMap]; ring

lemma FWD_size : ((FWD m l M hml).map List.length).sum ≤ 2 * m + 4 * 2 ^ l := by
  unfold FWD
  rw [List.map_append, List.sum_append]
  have hLA : (LA m l hml).length = m := by simp [LA]
  have hLB : (LB m l M hml).length ≤ m := by
    unfold LB
    rw [List.length_flatMap]
    calc ((List.finRange m).map (fun j => (if M.testBit j.val then
          [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else []).length)).sum
        ≤ ((List.finRange m).map (fun _ => 1)).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> simp
      _ = m := by simp
  have hLC : (LC m l M).length = 2 ^ l := by simp [LC]
  have hM : (((List.finRange l).flatMap (fun i => [MA m l i, MB m l i])).map List.length).sum =
      ∑ i : Fin l, 3 * 2 ^ (l - (i.val + 1)) := by
    rw [sum_pair, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [MA, MB, List.length_flatMap]
    ring
  rw [hM, ← Finset.mul_sum]
  have := geom_fin l
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLA, hLC]
  omega

lemma TOT_depth : (mkLC (TOT m l M hml)).depth = 4 * l + 7 := by
  rw [mkLC_depth]
  simp [TOT, FWD_length]; ring

lemma TOT_size : (mkLC (TOT m l M hml)).size ≤ 4 * m + 8 * 2 ^ l + 1 := by
  refine le_trans (mkLC_size _) ?_
  simp only [TOT, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := FWD_size m l M hml
  simp only [OUTL, List.length_singleton]
  omega

lemma main_case (hm : 1 ≤ m) (hM : M < 2 ^ m) :
    ∃ a : ℕ, ∃ c : LayeredCircuit QuantumLTF.Membership.gatesRev (m + 1 + a),
      CleanlyComputes c (thresh m M) ∧
      (c.depth : ℝ) ≤ 21 * (1 + Real.logb 2 m) ∧ (c.size : ℝ) ≤ 21 * m ∧ (a : ℝ) ≤ 21 * m := by
  set l := Nat.clog 2 m with hl
  have hml : m ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) m
  have hlt := two_pow_clog_lt m hm
  rw [← hl] at hlt
  refine ⟨Fintype.card (Anc l), mkLC (TOT m l M hml), ?_, ?_, ?_, ?_⟩
  · intro x b
    rw [mkLC_unitary _ (TOT_ok m l M hml), act_permMat_ket]
    have e : threshIdx (a := Fintype.card (Anc l)) x b = asm x b (fun _ => false) := rfl
    rw [e, TOT_eval, root_val m l M hml hm hM]
    rfl
  · rw [TOT_depth]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm1
    have hll : (l : ℝ) ≤ Real.logb 2 m + 1 := by
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · rw [h0]; push_cast; linarith
      · have h1 : 2 ^ (l - 1) < m := by
          have : 2 * 2 ^ (l - 1) = 2 ^ l := by rw [← pow_succ']; congr 1; omega
          omega
        have h2 : ((l - 1 : ℕ) : ℝ) ≤ Real.logb 2 m := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
          rw [Real.rpow_natCast]
          exact_mod_cast h1.le
        have : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    push_cast
    nlinarith
  · have := TOT_size m l M hml
    have h2 : (mkLC (TOT m l M hml)).size ≤ 21 * m := by omega
    exact_mod_cast h2
  · have hc : Fintype.card (Anc l) = 2 * Fintype.card (Node l) := by
      simp [Anc, Fintype.card_prod]
    have h2 : Fintype.card (Anc l) ≤ 21 * m := by
      have := card_node (l := l)
      omega
    exact_mod_cast h2

end final

end L3

namespace L3

lemma intVal_lt' {m : ℕ} (x : Fin m → Bool) : intVal x < 2 ^ m := by
  have h := geom_lt (fun t => bv (if h : t < m then x ⟨t, h⟩ else false)) (fun _ => bv_le _) m
  have e : ∑ t ∈ Finset.range m, 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) = intVal x := by
    unfold intVal
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Fin.is_lt, dif_pos, Fin.eta, bv]
    split_ifs <;> simp
  omega

lemma thr_in {m a : ℕ} (x : Fin m → Bool) (b : Bool) (j : Fin m) :
    threshIdx (a := a) x b (Fin.castAdd a (Fin.castAdd 1 j)) = x j := by
  simp only [threshIdx, Fin.append_left]

lemma thr_out {m a : ℕ} (x : Fin m → Bool) (b : Bool) :
    threshIdx (a := a) x b (Fin.castAdd a (Fin.natAdd m (0 : Fin 1))) = b := by
  simp only [threshIdx, Fin.append_left, Fin.append_right]

lemma top_case (m : ℕ) (hm : 1 ≤ m) :
    ∃ a : ℕ, ∃ c : LayeredCircuit QuantumLTF.Membership.gatesRev (m + 1 + a),
      CleanlyComputes c (thresh m (2 ^ m)) ∧
      (c.depth : ℝ) ≤ 21 * (1 + Real.logb 2 m) ∧ (c.size : ℝ) ≤ 21 * m ∧ (a : ℝ) ≤ 21 * m := by
  set w : Fin (m + 1 + 0) := Fin.castAdd 0 (Fin.natAdd m (0 : Fin 1)) with hw
  have hok : ∀ gs ∈ [[RG.x w]], LayerOK gs := by
    intro gs hgs
    simp only [List.mem_singleton] at hgs
    subst hgs
    exact ⟨fun g hg => by simp only [List.mem_singleton] at hg; subst hg; trivial, by simp⟩
  refine ⟨0, mkLC [[RG.x w]], ?_, ?_, ?_, ?_⟩
  · intro x b
    rw [mkLC_unitary _ hok, act_permMat_ket]
    congr 1
    have hthr : thresh m (2 ^ m) x = true := by
      simp [thresh, intVal_lt' x]
    rw [hthr]
    show Function.update (threshIdx (a := 0) x b) w (xor (threshIdx (a := 0) x b w) true) = _
    funext u
    refine Fin.addCases (fun u1 => ?_) (fun k => Fin.elim0 k) u
    refine Fin.addCases (fun j => ?_) (fun o => ?_) u1
    · have hne : (Fin.castAdd 0 (Fin.castAdd 1 j) : Fin (m + 1 + 0)) ≠ w := by
        intro h; have := congrArg Fin.val h; simp [hw] at this; omega
      rw [Function.update_of_ne hne, thr_in, thr_in]
    · have ho : o = 0 := Subsingleton.elim _ _
      subst ho
      have he : (Fin.castAdd 0 (Fin.natAdd m (0 : Fin 1)) : Fin (m + 1 + 0)) = w := rfl
      rw [he, Function.update_self, hw, thr_out, thr_out]
  · rw [mkLC_depth]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := Real.logb_nonneg (b := 2) (by norm_num) hm1
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  · have := mkLC_size [[RG.x w]]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_singleton] at this
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2 : ((mkLC [[RG.x w]]).size : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  · simp only [Nat.cast_zero]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

end L3

open L3 in
theorem solution :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ M : ℕ, M ≤ 2 ^ m →
      ∃ a : ℕ, ∃ c : LayeredCircuit QuantumLTF.Membership.gatesRev (m + 1 + a),
        CleanlyComputes c (thresh m M) ∧
        (c.depth : ℝ) ≤ C * (1 + Real.logb 2 m) ∧ (c.size : ℝ) ≤ C * m ∧ (a : ℝ) ≤ C * m := by
  refine ⟨21, fun m hm M hM => ?_⟩
  rcases Nat.lt_or_ge M (2 ^ m) with h | h
  · exact main_case m M hm h
  · have : M = 2 ^ m := le_antisymm hM h
    subst this
    exact top_case m hm
