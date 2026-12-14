-- Prove2me | solution 1 for FanInSemigroup.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:49:29.493907+00:00
-- url     : https://prove2.me/submissions/7cd6c3d7-ff90-4cfb-be93-4137c15f28df

import Definitions.hex_d1.hex_21.Def_FanInSemigroup_HasConstDepthPolySize
import Definitions.hex_f2.hex_ff.Def_FanInSemigroup_IsGroupfree

set_option autoImplicit false

open FanInSemigroup

namespace P2M_6d1f6479

open FanInSemigroup Circuit

noncomputable section

section Gen

variable {V O : Type*}

/-- value of a source of gate `g`, given values `val` of all gates -/
def srcVal (C : Circuit V O) (x : V → Bool) (val : Fin C.gates → Bool) (g : Fin C.gates) :
    V ⊕ Fin g → Bool
  | Sum.inl v => x v
  | Sum.inr h => val ⟨h.val, h.isLt.trans g.isLt⟩

/-- one evaluation step -/
def step (C : Circuit V O) (x : V → Bool) (val : Fin C.gates → Bool) (g : Fin C.gates) : Bool :=
  match C.kind g with
  | GateKind.and => (C.srcs g).inf (srcVal C x val g)
  | GateKind.or => (C.srcs g).sup (srcVal C x val g)
  | GateKind.not => !((C.srcs g).inf (srcVal C x val g))

lemma gateVal_eq_step (C : Circuit V O) (x : V → Bool) (g : Fin C.gates) :
    C.gateVal x g = step C x (C.gateVal x) g := by
  rw [Circuit.gateVal]
  rfl

lemma step_congr (C : Circuit V O) (x : V → Bool) (v₁ v₂ : Fin C.gates → Bool) (g : Fin C.gates)
    (h : ∀ h' : Fin C.gates, h'.val < g.val → v₁ h' = v₂ h') : step C x v₁ g = step C x v₂ g := by
  have hs : srcVal C x v₁ g = srcVal C x v₂ g := by
    funext s
    cases s with
    | inl v => rfl
    | inr h' => exact h _ h'.isLt
  simp only [step, hs]

lemma gateVal_char (C : Circuit V O) (x : V → Bool) (val : Fin C.gates → Bool)
    (hval : ∀ g, val g = step C x val g) : ∀ g, C.gateVal x g = val g := by
  intro g
  induction' hg : g.val using Nat.strong_induction_on with N ih generalizing g
  rw [gateVal_eq_step, hval g]
  apply step_congr
  intro h' hh'
  exact ih h'.val (hg ▸ hh') h' rfl

/-- sources' levels -/
def srcLev (C : Circuit V O) (lev : Fin C.gates → ℕ) (g : Fin C.gates) : V ⊕ Fin g → ℕ
  | Sum.inl _ => 0
  | Sum.inr h => lev ⟨h.val, h.isLt.trans g.isLt⟩

lemma gateLevel_eq (C : Circuit V O) (g : Fin C.gates) :
    C.gateLevel g = (C.srcs g).sup (srcLev C C.gateLevel g) + 1 := by
  rw [Circuit.gateLevel]
  rfl

lemma gateLevel_le (C : Circuit V O) (B : Fin C.gates → ℕ)
    (hB : ∀ g, (C.srcs g).sup (srcLev C B g) + 1 ≤ B g) : ∀ g, C.gateLevel g ≤ B g := by
  intro g
  induction' hg : g.val using Nat.strong_induction_on with N ih generalizing g
  rw [gateLevel_eq]
  refine le_trans ?_ (hB g)
  apply Nat.add_le_add_right
  apply Finset.sup_mono_fun
  intro s _
  cases s with
  | inl v => exact le_refl _
  | inr h' => exact ih h'.val (hg ▸ h'.isLt) _ rfl

end Gen


section Comp

variable {W V O : Type*} [DecidableEq W]

/-- lift a node into a larger gate range -/
def liftNode {a b : ℕ} (hab : a ≤ b) : W ⊕ Fin a → W ⊕ Fin b
  | Sum.inl w => Sum.inl w
  | Sum.inr p => Sum.inr ⟨p.val, lt_of_lt_of_le p.isLt hab⟩

/-- where a source of a `C`-gate goes in the composed circuit -/
def cmap (P : Circuit W V) {c g : ℕ} (hg : P.gates + c = g) : V ⊕ Fin c → W ⊕ Fin g
  | Sum.inl v => liftNode (by omega) (P.out v)
  | Sum.inr h => Sum.inr ⟨P.gates + h.val, by omega⟩

/-- composition: first `P` computes the inputs of `C`, then `C`. -/
def comp (C : Circuit V O) (P : Circuit W V) : Circuit W O where
  gates := P.gates + C.gates
  kind g := if h : g.val < P.gates then P.kind ⟨g.val, h⟩ else C.kind ⟨g.val - P.gates, by omega⟩
  srcs g := if h : g.val < P.gates then P.srcs ⟨g.val, h⟩ else
    (C.srcs ⟨g.val - P.gates, by omega⟩).image (cmap P (c := g.val - P.gates) (by omega))
  srcs_nonempty g := by
    by_cases h : g.val < P.gates
    · rw [dif_pos h]; exact P.srcs_nonempty _
    · rw [dif_neg h]; exact (C.srcs_nonempty _).image _
  srcs_not g hg := by
    by_cases h : g.val < P.gates
    · rw [dif_pos h] at hg ⊢; exact P.srcs_not _ hg
    · rw [dif_neg h] at hg ⊢
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (C.srcs_not _ hg)
      rw [hs, Finset.image_singleton, Finset.card_singleton]
  out o := cmap P (c := C.gates) rfl (C.out o)

variable (C : Circuit V O) (P : Circuit W V)

lemma comp_gates : (comp C P).gates = P.gates + C.gates := rfl

lemma comp_kind_lt (g : Fin (comp C P).gates) (h : g.val < P.gates) :
    (comp C P).kind g = P.kind ⟨g.val, h⟩ := dif_pos h

lemma comp_kind_ge (g : Fin (comp C P).gates) (h : ¬ g.val < P.gates) :
    (comp C P).kind g = C.kind ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ :=
  dif_neg h

lemma comp_srcs_lt (g : Fin (comp C P).gates) (h : g.val < P.gates) :
    (comp C P).srcs g = P.srcs ⟨g.val, h⟩ := dif_pos h

lemma comp_srcs_ge (g : Fin (comp C P).gates) (h : ¬ g.val < P.gates) :
    (comp C P).srcs g = (C.srcs ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩).image
      (cmap P (c := g.val - P.gates) (by omega)) := dif_neg h

/-- candidate values of the composed circuit -/
def compVal (x : W → Bool) (g : Fin (comp C P).gates) : Bool :=
  if h : g.val < P.gates then P.gateVal x ⟨g.val, h⟩ else
    C.gateVal (P.eval x) ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩

lemma compVal_step (x : W → Bool) :
    ∀ g, compVal C P x g = step (comp C P) x (compVal C P x) g := by
  intro g
  by_cases h : g.val < P.gates
  · have e1 : compVal C P x g = P.gateVal x ⟨g.val, h⟩ := dif_pos h
    rw [e1, gateVal_eq_step]
    have hs : srcVal (comp C P) x (compVal C P x) g = srcVal P x (P.gateVal x) ⟨g.val, h⟩ := by
      funext s
      cases s with
      | inl w => rfl
      | inr h' =>
        simp only [srcVal]
        exact dif_pos (lt_trans h'.isLt h)
    unfold step
    rw [comp_kind_lt C P g h, comp_srcs_lt C P g h, hs]
  · have hg : P.gates ≤ g.val := by omega
    have e1 : compVal C P x g = C.gateVal (P.eval x)
        ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ := dif_neg h
    rw [e1, gateVal_eq_step]
    have hs : srcVal (comp C P) x (compVal C P x) g ∘ cmap P (c := g.val - P.gates) (by omega) =
        srcVal C (P.eval x) (C.gateVal (P.eval x))
          ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ := by
      funext s
      cases s with
      | inl v =>
        simp only [Function.comp, cmap, srcVal]
        unfold Circuit.eval
        cases hv : P.out v with
        | inl w => rfl
        | inr p =>
          simp only [liftNode, srcVal, Circuit.nodeVal, compVal]
          rw [dif_pos p.isLt]
      | inr h' =>
        simp only [Function.comp, cmap, srcVal, compVal]
        rw [dif_neg (by omega)]
        congr 1
        ext
        simp
    unfold step
    rw [comp_kind_ge C P g h, comp_srcs_ge C P g h, Finset.inf_image, Finset.sup_image, hs]

lemma comp_gateVal (x : W → Bool) : ∀ g, (comp C P).gateVal x g = compVal C P x g :=
  gateVal_char _ x _ (compVal_step C P x)

lemma comp_nodeVal_liftNode (x : W → Bool) (hab : P.gates ≤ (comp C P).gates)
    (nd : W ⊕ Fin P.gates) :
    (comp C P).nodeVal x (liftNode hab nd) = P.nodeVal x nd := by
  cases nd with
  | inl w => rfl
  | inr p =>
    simp only [liftNode, Circuit.nodeVal]
    rw [comp_gateVal]
    simp only [compVal]
    rw [dif_pos p.isLt]

lemma comp_eval (x : W → Bool) : (comp C P).eval x = C.eval (P.eval x) := by
  funext o
  unfold Circuit.eval
  show (comp C P).nodeVal x (cmap P (c := C.gates) rfl (C.out o)) = C.nodeVal (P.eval x) (C.out o)
  cases hco : C.out o with
  | inl v =>
    simp only [cmap]
    exact comp_nodeVal_liftNode C P x _ (P.out v)
  | inr c =>
    simp only [cmap, Circuit.nodeVal]
    rw [comp_gateVal]
    simp only [compVal]
    rw [dif_neg (by omega)]
    congr 1
    ext
    simp

variable [Fintype V]

/-- level bounds of the composed circuit -/
def compB (g : Fin (comp C P).gates) : ℕ :=
  if h : g.val < P.gates then P.gateLevel ⟨g.val, h⟩ else
    C.gateLevel ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ + P.depth

lemma gateLevel_le_depth {V' O' : Type*} [Fintype O'] (Q : Circuit V' O') (o : O')
    (p : Fin Q.gates) (hp : Q.out o = Sum.inr p) : Q.gateLevel p ≤ Q.depth := by
  have : Q.nodeLevel (Q.out o) ≤ Q.depth :=
    Finset.le_sup (f := fun o => Q.nodeLevel (Q.out o)) (Finset.mem_univ o)
  rw [hp] at this
  exact this

lemma compB_step :
    ∀ g, ((comp C P).srcs g).sup (srcLev (comp C P) (compB C P) g) + 1 ≤ compB C P g := by
  intro g
  by_cases h : g.val < P.gates
  · have e1 : compB C P g = P.gateLevel ⟨g.val, h⟩ := dif_pos h
    rw [e1, gateLevel_eq, comp_srcs_lt C P g h]
    have hs : srcLev (comp C P) (compB C P) g = srcLev P P.gateLevel ⟨g.val, h⟩ := by
      funext s
      cases s with
      | inl w => rfl
      | inr h' =>
        simp only [srcLev]
        exact dif_pos (lt_trans h'.isLt h)
    rw [hs]
  · have hg : P.gates ≤ g.val := by omega
    have e1 : compB C P g = C.gateLevel
        ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ + P.depth := dif_neg h
    rw [e1, gateLevel_eq, comp_srcs_ge C P g h, Finset.sup_image]
    have key : ∀ s, (srcLev (comp C P) (compB C P) g ∘ cmap P (c := g.val - P.gates) (by omega)) s
        ≤ srcLev C C.gateLevel
          ⟨g.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ s + P.depth := by
      intro s
      cases s with
      | inl v =>
        simp only [Function.comp, cmap, srcLev, zero_add]
        cases hv : P.out v with
        | inl w => simp [liftNode, srcLev]
        | inr p =>
          simp only [liftNode, srcLev, compB]
          rw [dif_pos p.isLt]
          exact gateLevel_le_depth P v p hv
      | inr h' =>
        simp only [Function.comp, cmap, srcLev, compB]
        rw [dif_neg (by omega)]
        have : (⟨P.gates + h'.val - P.gates, by have := g.isLt; simp [comp] at this; omega⟩ :
            Fin C.gates) = ⟨h'.val, by have := h'.isLt; have := g.isLt; simp [comp] at this; omega⟩ :=
          Fin.ext (by simp)
        rw [this]
    calc _ ≤ ((C.srcs _).sup (srcLev C C.gateLevel _) + P.depth) + 1 := by
          apply Nat.add_le_add_right
          apply Finset.sup_le
          intro s hs
          exact le_trans (key s) (Nat.add_le_add_right (Finset.le_sup hs) _)
      _ = _ := by ring

lemma comp_gateLevel_le : ∀ g, (comp C P).gateLevel g ≤ compB C P g :=
  gateLevel_le _ _ (compB_step C P)

lemma compB_natAdd (c : Fin C.gates) (hc : P.gates + c.val < (comp C P).gates) :
    compB C P ⟨P.gates + c.val, hc⟩ = C.gateLevel c + P.depth := by
  have key : ∀ j : Fin C.gates, j.val = c.val → C.gateLevel j + P.depth = C.gateLevel c + P.depth :=
    fun j hj => by rw [Fin.ext hj]
  unfold compB
  rw [dif_neg (by simp)]
  exact key _ (by simp)

lemma comp_depth_le [Fintype O] : (comp C P).depth ≤ C.depth + P.depth := by
  apply Finset.sup_le
  intro o _
  show (comp C P).nodeLevel (cmap P (c := C.gates) rfl (C.out o)) ≤ C.depth + P.depth
  cases hco : C.out o with
  | inl v =>
    simp only [cmap]
    cases hv : P.out v with
    | inl w => simp [liftNode, Circuit.nodeLevel]
    | inr p =>
      simp only [liftNode, Circuit.nodeLevel]
      have h1 := comp_gateLevel_le C P
        ⟨p.val, by have := p.isLt; simp only [comp_gates]; omega⟩
      have h1' : compB C P ⟨p.val, by have := p.isLt; simp only [comp_gates]; omega⟩ =
          P.gateLevel p := dif_pos p.isLt
      have h2 := gateLevel_le_depth P v p hv
      omega
  | inr c =>
    simp only [cmap, Circuit.nodeLevel]
    have h1 := comp_gateLevel_le C P
      ⟨P.gates + c.val, by have := c.isLt; simp only [comp_gates]; omega⟩
    have h1' := compB_natAdd C P c (by have := c.isLt; simp only [comp_gates]; omega)
    have h2 := gateLevel_le_depth C o c hco
    omega

lemma sum_fin_split (n a b : ℕ) (h : n = a + b) (f : Fin n → ℕ) :
    ∑ g, f g = ∑ i : Fin a, f ⟨i.val, by omega⟩ + ∑ j : Fin b, f ⟨a + j.val, by omega⟩ := by
  subst h
  exact Fin.sum_univ_add f

lemma comp_size_le : (comp C P).size ≤ C.size + P.size := by
  unfold Circuit.size
  rw [sum_fin_split (comp C P).gates P.gates C.gates rfl, add_comm]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro c _
    have key : ∀ j : Fin C.gates, j.val = c.val → (C.srcs j).card = (C.srcs c).card :=
      fun j hj => by rw [Fin.ext hj]
    rw [comp_srcs_ge C P ⟨P.gates + c.val, by have := c.isLt; simp only [comp_gates]; omega⟩
      (by simp)]
    exact le_trans Finset.card_image_le (le_of_eq (key _ (by simp)))
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg Finset.card (comp_srcs_lt C P
      ⟨p.val, by have := p.isLt; simp only [comp_gates]; omega⟩ (by simp))

end Comp

section Layer

variable {V O : Type*} [Fintype O]

/-- a one-layer circuit: every gate reads only input variables -/
def layer (kd : O → GateKind) (S : O → Finset V) (hne : ∀ o, (S o).Nonempty)
    (hnot : ∀ o, kd o = GateKind.not → (S o).card = 1) : Circuit V O where
  gates := Fintype.card O
  kind g := kd ((Fintype.equivFin O).symm g)
  srcs g := (S ((Fintype.equivFin O).symm g)).map ⟨Sum.inl, Sum.inl_injective⟩
  srcs_nonempty g := (hne _).map
  srcs_not g hg := by rw [Finset.card_map]; exact hnot _ hg
  out o := Sum.inr (Fintype.equivFin O o)

variable (kd : O → GateKind) (S : O → Finset V) (hne : ∀ o, (S o).Nonempty)
    (hnot : ∀ o, kd o = GateKind.not → (S o).card = 1)

lemma layer_eval (x : V → Bool) (o : O) :
    (layer kd S hne hnot).eval x o = match kd o with
      | GateKind.and => (S o).inf x
      | GateKind.or => (S o).sup x
      | GateKind.not => !((S o).inf x) := by
  have hg : ∃ g : Fin (layer kd S hne hnot).gates, (layer kd S hne hnot).out o = Sum.inr g ∧
      (layer kd S hne hnot).kind g = kd o ∧
      (layer kd S hne hnot).srcs g = (S o).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    refine ⟨Fintype.equivFin O o, rfl, ?_, ?_⟩
    · show kd ((Fintype.equivFin O).symm (Fintype.equivFin O o)) = kd o
      rw [Equiv.symm_apply_apply]
    · show (S ((Fintype.equivFin O).symm (Fintype.equivFin O o))).map _ = _
      rw [Equiv.symm_apply_apply]
  obtain ⟨g, hout, hk, hs⟩ := hg
  unfold Circuit.eval
  rw [hout]
  show (layer kd S hne hnot).gateVal x g = _
  rw [gateVal_eq_step]
  unfold step
  rw [hk, hs, Finset.inf_map, Finset.sup_map]
  rfl

lemma layer_gateLevel (g : Fin (layer kd S hne hnot).gates) :
    (layer kd S hne hnot).gateLevel g = 1 := by
  rw [gateLevel_eq]
  have hs : (layer kd S hne hnot).srcs g =
      (S ((Fintype.equivFin O).symm g)).map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
  rw [hs, Finset.sup_map]
  have : (srcLev (layer kd S hne hnot) (layer kd S hne hnot).gateLevel g ∘
      ⇑(⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin g)) = fun _ => 0 := by
    funext v; rfl
  rw [this]
  simp

lemma layer_depth : (layer kd S hne hnot).depth ≤ 1 := by
  unfold Circuit.depth
  apply Finset.sup_le
  intro o _
  exact le_of_eq (layer_gateLevel kd S hne hnot (Fintype.equivFin O o))

lemma layer_size : (layer kd S hne hnot).size = ∑ o, (S o).card := by
  simp only [Circuit.size, layer, Finset.card_map]
  exact (Fintype.equivFin O).symm.sum_comp (fun o => (S o).card)

end Layer

section DNF

variable {V O T : Type*} [Fintype V] [DecidableEq V] [Fintype O] [Fintype T]

def litLayer (V : Type*) [Fintype V] : Circuit V (V × Bool) :=
  layer (fun l => if l.2 then GateKind.and else GateKind.not) (fun l => {l.1})
    (fun _ => Finset.singleton_nonempty _) (fun _ _ => Finset.card_singleton _)

omit [DecidableEq V] in
lemma litLayer_eval (x : V → Bool) (l : V × Bool) :
    (litLayer V).eval x l = if l.2 then x l.1 else !x l.1 := by
  rw [litLayer, layer_eval]
  rcases l with ⟨v, b⟩
  cases b <;> simp

def andLayer (lits : T → Finset (V × Bool)) (hl : ∀ τ, (lits τ).Nonempty) :
    Circuit (V × Bool) T :=
  layer (fun _ => GateKind.and) lits hl (fun _ h => by cases h)

def orLayer (terms : O → Finset T) (ht : ∀ o, (terms o).Nonempty) : Circuit T O :=
  layer (fun _ => GateKind.or) terms ht (fun _ h => by cases h)

def dnf (lits : T → Finset (V × Bool)) (hl : ∀ τ, (lits τ).Nonempty)
    (terms : O → Finset T) (ht : ∀ o, (terms o).Nonempty) : Circuit V O :=
  comp (orLayer terms ht) (comp (andLayer lits hl) (litLayer V))

variable (lits : T → Finset (V × Bool)) (hl : ∀ τ, (lits τ).Nonempty)
    (terms : O → Finset T) (ht : ∀ o, (terms o).Nonempty)

lemma dnf_eval (x : V → Bool) (o : O) :
    (dnf lits hl terms ht).eval x o =
      (terms o).sup (fun τ => (lits τ).inf (fun l => if l.2 then x l.1 else !x l.1)) := by
  rw [dnf, comp_eval, comp_eval, orLayer, layer_eval]
  simp only
  congr 1
  funext τ
  rw [andLayer, layer_eval]
  simp only
  congr 1
  funext l
  exact litLayer_eval x l

lemma dnf_depth : (dnf lits hl terms ht).depth ≤ 3 := by
  unfold dnf
  have h1 := comp_depth_le (orLayer terms ht) (comp (andLayer lits hl) (litLayer V))
  have h2 := comp_depth_le (andLayer lits hl) (litLayer V)
  have h3 : (orLayer terms ht).depth ≤ 1 := layer_depth _ _ _ _
  have h4 : (andLayer lits hl).depth ≤ 1 := layer_depth _ _ _ _
  have h5 : (litLayer V).depth ≤ 1 := layer_depth _ _ _ _
  omega

lemma dnf_size : (dnf lits hl terms ht).size ≤
    ∑ o, (terms o).card + ∑ τ, (lits τ).card + 2 * Fintype.card V := by
  unfold dnf
  have h1 := comp_size_le (orLayer terms ht) (comp (andLayer lits hl) (litLayer V))
  have h2 := comp_size_le (andLayer lits hl) (litLayer V)
  have h3 : (orLayer terms ht).size = ∑ o, (terms o).card := layer_size _ _ _ _
  have h4 : (andLayer lits hl).size = ∑ τ, (lits τ).card := layer_size _ _ _ _
  have h5 : (litLayer V).size = 2 * Fintype.card V := by
    rw [litLayer, layer_size]
    simp [Fintype.card_prod, Fintype.card_bool]
    ring
  omega

end DNF

section BoolLemmas

lemma inf_true {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ a ∈ s, f a = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    simp [ih]

lemma sup_true {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    simp [ih]

end BoolLemmas

section Grp

variable {S : Type*} [Semigroup S]

/-- the group structure on a subgroup-like subset -/
def grpOn (H : Set S) (u : S) (hH : IsNontrivialGroupIn H u) : Group H where
  mul a b := ⟨a.1 * b.1, hH.2.1 _ a.2 _ b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨u, hH.1⟩
  one_mul a := Subtype.ext (hH.2.2.1 a.1 a.2).1
  mul_one a := Subtype.ext (hH.2.2.1 a.1 a.2).2
  inv a := ⟨Classical.choose (hH.2.2.2.1 a.1 a.2),
    (Classical.choose_spec (hH.2.2.2.1 a.1 a.2)).1⟩
  inv_mul_cancel a := Subtype.ext (Classical.choose_spec (hH.2.2.2.1 a.1 a.2)).2.2

lemma exists_hom [Finite S] (hS : ¬ IsGroupfree S) :
    ∃ m : ℕ, 1 < m ∧ ∃ φ : Multiplicative (ZMod m) → S,
      Function.Injective φ ∧ ∀ a b, φ (a * b) = φ a * φ b := by
  unfold IsGroupfree at hS
  push Not at hS
  obtain ⟨H, u, hH⟩ := hS
  letI : Group H := grpOn H u hH
  haveI : Finite H := Subtype.finite
  obtain ⟨g, hgH, hgu⟩ := hH.2.2.2.2
  set g' : H := ⟨g, hgH⟩ with hg'
  have hg1 : g' ≠ 1 := by
    intro h
    apply hgu
    exact congrArg Subtype.val h
  have hm0 : 0 < orderOf g' := orderOf_pos g'
  have hm1 : orderOf g' ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.mp h)
  have hm : 1 < orderOf g' := by omega
  haveI : NeZero (orderOf g') := ⟨by omega⟩
  refine ⟨orderOf g', hm, fun a => ((g' ^ (Multiplicative.toAdd a).val : H) : S), ?_, ?_⟩
  · intro a b hab
    have h1 : g' ^ (Multiplicative.toAdd a).val = g' ^ (Multiplicative.toAdd b).val :=
      Subtype.ext hab
    rw [pow_inj_mod, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
    exact ZMod.val_injective _ h1
  · intro a b
    show ((g' ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val : H) : S) = _
    rw [ZMod.val_add, pow_mod_orderOf, pow_add]
    rfl

lemma foldl_hom {T : Type*} [Semigroup T] (φ : T → S) (hφ : ∀ a b, φ (a * b) = φ a * φ b) :
    ∀ (l : List T) (x : T), (l.map φ).foldl (· * ·) (φ x) = φ (l.foldl (· * ·) x) := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons a l ih =>
    intro x
    simp only [List.map_cons, List.foldl_cons]
    rw [← hφ, ih]

lemma tupleProd_hom {T : Type*} [Semigroup T] (φ : T → S) (hφ : ∀ a b, φ (a * b) = φ a * φ b)
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → T) :
    tupleProd hn (fun i => φ (a i)) = φ (tupleProd hn a) := by
  unfold tupleProd wordProd
  rw [← foldl_hom φ hφ]
  congr 1
  rw [List.map_tail, List.map_ofFn]
  rfl

end Grp

end

end P2M_6d1f6479

open P2M_6d1f6479

theorem solution {S : Type*} [Semigroup S] [Finite S] (hS : ¬ IsGroupfree S) :
    ∃ m : ℕ, 1 < m ∧ ∀ {k k' : ℕ} (e : S → Fin k → Bool) (e' : Multiplicative (ZMod m) → Fin k' → Bool),
      Function.Injective e → Function.Injective e' →
      ∃ A B : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n) (C : Circuit (Fin n × Fin k) (Fin k)),
        ComputesProduct e hn C →
        ∃ C' : Circuit (Fin n × Fin k') (Fin k'), ComputesProduct e' hn C' ∧
          C'.depth ≤ C.depth + A ∧ C'.size ≤ C.size + B * n := by
  obtain ⟨m, hm, φ, hφinj, hφmul⟩ := exists_hom hS
  refine ⟨m, hm, ?_⟩
  intro k k' e e' he he'
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fact (1 < m) := ⟨hm⟩
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h01 : (1 : Multiplicative (ZMod m)) = Multiplicative.ofAdd 1 :=
      hφinj (he (funext (fun i => i.elim0)))
    have h02 := congrArg Multiplicative.toAdd h01
    rw [toAdd_one, toAdd_ofAdd] at h02
    exact zero_ne_one h02
  have hk' : 0 < k' := by
    by_contra h0
    have hk0 : k' = 0 := by omega
    subst hk0
    have h01 : (1 : Multiplicative (ZMod m)) = Multiplicative.ofAdd 1 :=
      he' (funext (fun i => i.elim0))
    have h02 := congrArg Multiplicative.toAdd h01
    rw [toAdd_one, toAdd_ofAdd] at h02
    exact zero_ne_one h02
  refine ⟨6, (k * (m + 1) + (2 + m * k') + 2 * k') + (k' * (m + 1) + (2 + m * k) + 2 * k), ?_⟩
  intro n hn C hC
  -- the encoder
  let v₀ : Fin n × Fin k' := (⟨0, hn⟩, ⟨0, hk'⟩)
  let litsE : Option (Fin n × Multiplicative (ZMod m)) → Finset ((Fin n × Fin k') × Bool) :=
    fun τ => match τ with
      | none => {(v₀, true), (v₀, false)}
      | some ia => Finset.univ.image (fun t : Fin k' => ((ia.1, t), e' ia.2 t))
  have hlitsE : ∀ τ, (litsE τ).Nonempty := by
    intro τ
    rcases τ with _ | ia
    · simp [litsE]
    · haveI : Nonempty (Fin k') := ⟨⟨0, hk'⟩⟩
      exact Finset.univ_nonempty.image _
  let termsE : Fin n × Fin k → Finset (Option (Fin n × Multiplicative (ZMod m))) :=
    fun o => insert none
      ((Finset.univ.filter (fun a => e (φ a) o.2 = true)).image (fun a => some (o.1, a)))
  have htermsE : ∀ o, (termsE o).Nonempty := fun o => Finset.insert_nonempty _ _
  -- the decoder
  let w₀ : Fin k := ⟨0, hk⟩
  let litsD : Option (Multiplicative (ZMod m)) → Finset (Fin k × Bool) :=
    fun τ => match τ with
      | none => {(w₀, true), (w₀, false)}
      | some a => Finset.univ.image (fun t : Fin k => (t, e (φ a) t))
  have hlitsD : ∀ τ, (litsD τ).Nonempty := by
    intro τ
    rcases τ with _ | a
    · simp [litsD]
    · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.univ_nonempty.image _
  let termsD : Fin k' → Finset (Option (Multiplicative (ZMod m))) :=
    fun j => insert none ((Finset.univ.filter (fun a => e' a j = true)).image some)
  have htermsD : ∀ j, (termsD j).Nonempty := fun j => Finset.insert_nonempty _ _
  refine ⟨comp (dnf litsD hlitsD termsD htermsD) (comp C (dnf litsE hlitsE termsE htermsE)),
    ?_, ?_, ?_⟩
  · -- correctness
    intro A
    rw [comp_eval, comp_eval]
    have hEnc : (dnf litsE hlitsE termsE htermsE).eval (fun v => e' (A v.1) v.2) =
        fun v => e (φ (A v.1)) v.2 := by
      funext v
      rcases v with ⟨i, j⟩
      rw [dnf_eval]
      apply Bool.eq_iff_iff.mpr
      rw [sup_true]
      constructor
      · rintro ⟨τ, hτ, hτ'⟩
        rw [inf_true] at hτ'
        simp only [termsE, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hτ
        rcases hτ with rfl | ⟨a, ha, rfl⟩
        · have h1 := hτ' (v₀, true) (by simp [litsE])
          have h2 := hτ' (v₀, false) (by simp [litsE])
          simp only [if_true] at h1
          simp only [Bool.false_eq_true, if_false] at h2
          rw [h1] at h2
          simp at h2
        · have hA : A i = a := by
            apply he'
            funext t
            have h1 := hτ' ((i, t), e' a t) (by simp [litsE])
            simp only at h1
            cases h2 : e' a t <;> cases h3 : e' (A i) t <;> simp_all
          rw [hA]
          exact ha
      · intro h
        refine ⟨some (i, A i), ?_, ?_⟩
        · simp [termsE, h]
        · rw [inf_true]
          intro l hl
          simp only [litsE, Finset.mem_image, Finset.mem_univ, true_and] at hl
          obtain ⟨t, rfl⟩ := hl
          simp only
          cases e' (A i) t <;> rfl
    rw [hEnc]
    have hCA : C.eval (fun v => e (φ (A v.1)) v.2) = e (tupleProd hn (fun i => φ (A i))) :=
      hC (fun i => φ (A i))
    rw [hCA, tupleProd_hom φ hφmul hn A]
    funext j
    rw [dnf_eval]
    apply Bool.eq_iff_iff.mpr
    rw [sup_true]
    constructor
    · rintro ⟨τ, hτ, hτ'⟩
      rw [inf_true] at hτ'
      simp only [termsD, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hτ
      rcases hτ with rfl | ⟨a, ha, rfl⟩
      · have h1 := hτ' (w₀, true) (by simp [litsD])
        have h2 := hτ' (w₀, false) (by simp [litsD])
        simp only [if_true] at h1
        simp only [Bool.false_eq_true, if_false] at h2
        rw [h1] at h2
        simp at h2
      · have hA : tupleProd hn A = a := by
          apply hφinj
          apply he
          funext t
          have h1 := hτ' (t, e (φ a) t) (by simp [litsD])
          simp only at h1
          cases h2 : e (φ a) t <;> cases h3 : e (φ (tupleProd hn A)) t <;> simp_all
        rw [hA]
        exact ha
    · intro h
      refine ⟨some (tupleProd hn A), ?_, ?_⟩
      · simp [termsD, h]
      · rw [inf_true]
        intro l hl
        simp only [litsD, Finset.mem_image, Finset.mem_univ, true_and] at hl
        obtain ⟨t, rfl⟩ := hl
        simp only
        cases e (φ (tupleProd hn A)) t <;> rfl
  · -- depth
    have h1 := comp_depth_le (dnf litsD hlitsD termsD htermsD)
      (comp C (dnf litsE hlitsE termsE htermsE))
    have h2 := comp_depth_le C (dnf litsE hlitsE termsE htermsE)
    have h3 := dnf_depth litsD hlitsD termsD htermsD
    have h4 := dnf_depth litsE hlitsE termsE htermsE
    omega
  · -- size
    have h1 := comp_size_le (dnf litsD hlitsD termsD htermsD)
      (comp C (dnf litsE hlitsE termsE htermsE))
    have h2 := comp_size_le C (dnf litsE hlitsE termsE htermsE)
    have h3 := dnf_size litsD hlitsD termsD htermsD
    have h4 := dnf_size litsE hlitsE termsE htermsE
    have hZ : Fintype.card (Multiplicative (ZMod m)) = m := by
      simp [Fintype.card_multiplicative, ZMod.card]
    have hE1 : ∑ o, (termsE o).card ≤ n * k * (m + 1) := by
      have : ∀ o, (termsE o).card ≤ m + 1 := by
        intro o
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans Finset.card_image_le ?_) 1
        refine le_trans (Finset.card_filter_le _ _) ?_
        rw [Finset.card_univ, hZ]
      calc ∑ o, (termsE o).card ≤ ∑ _o : Fin n × Fin k, (m + 1) := Finset.sum_le_sum (fun o _ => this o)
        _ = n * k * (m + 1) := by simp
    have hE2 : ∑ τ, (litsE τ).card ≤ 2 + n * m * k' := by
      rw [Fintype.sum_option]
      apply Nat.add_le_add
      · simp only [litsE]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      · have : ∀ ia : Fin n × Multiplicative (ZMod m), (litsE (some ia)).card ≤ k' := by
          intro ia
          simp only [litsE]
          exact le_trans Finset.card_image_le (by simp)
        calc ∑ ia, (litsE (some ia)).card ≤ ∑ _ia : Fin n × Multiplicative (ZMod m), k' :=
              Finset.sum_le_sum (fun ia _ => this ia)
          _ = n * m * k' := by simp [hZ]
    have hE3 : Fintype.card (Fin n × Fin k') = n * k' := by simp
    have hD1 : ∑ j, (termsD j).card ≤ k' * (m + 1) := by
      have : ∀ j, (termsD j).card ≤ m + 1 := by
        intro j
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans Finset.card_image_le ?_) 1
        refine le_trans (Finset.card_filter_le _ _) ?_
        rw [Finset.card_univ, hZ]
      calc ∑ j, (termsD j).card ≤ ∑ _j : Fin k', (m + 1) := Finset.sum_le_sum (fun j _ => this j)
        _ = k' * (m + 1) := by simp
    have hD2 : ∑ τ, (litsD τ).card ≤ 2 + m * k := by
      rw [Fintype.sum_option]
      apply Nat.add_le_add
      · simp only [litsD]
        exact le_trans (Finset.card_insert_le _ _) (by simp)
      · have : ∀ a : Multiplicative (ZMod m), (litsD (some a)).card ≤ k := by
          intro a
          simp only [litsD]
          exact le_trans Finset.card_image_le (by simp)
        calc ∑ a, (litsD (some a)).card ≤ ∑ _a : Multiplicative (ZMod m), k :=
              Finset.sum_le_sum (fun a _ => this a)
          _ = m * k := by simp [hZ]
    have hD3 : Fintype.card (Fin k) = k := by simp
    rw [hE3] at h4
    rw [hD3] at h3
    have hn1 : 1 ≤ n := hn
    nlinarith
