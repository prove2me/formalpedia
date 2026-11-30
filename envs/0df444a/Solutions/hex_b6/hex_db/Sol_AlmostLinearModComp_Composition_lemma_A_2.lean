-- Prove2me | solution 1 for AlmostLinearModComp.Composition.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:22.977097+00:00
-- url     : https://prove2.me/submissions/066f391f-59bc-4696-b18f-cea3228932ba

import Definitions.hex_db.hex_b4.Def_AlmostLinearModComp_Composition_Transposition

namespace AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition

variable {R : Type*} [CommRing R]

def rd (x vals : List R) : LinearWire → R
  | .zero => 0
  | .input i => x.getD i 0
  | .gate i => vals.getD i 0

def gev (sc x vals : List R) : LinearGate → R
  | .add a b => rd x vals a + rd x vals b
  | .sub a b => rd x vals a - rd x vals b
  | .scale k a => sc.getD k 0 * rd x vals a

def LV (sc x : List R) (gs : List LinearGate) : List R :=
  gs.foldl (fun vals g => vals ++ [gev sc x vals g]) []

theorem foldl_snoc_prefix (sc x : List R) (gs : List LinearGate) (V : List R) :
    ∃ W, gs.foldl (fun vals g => vals ++ [gev sc x vals g]) V = V ++ W := by
  induction gs generalizing V with
  | nil => exact ⟨[], by simp⟩
  | cons g gs ih =>
    obtain ⟨W, hW⟩ := ih (V ++ [gev sc x V g])
    exact ⟨[gev sc x V g] ++ W, by simp [hW]⟩

theorem LV_snoc (sc x : List R) (gs : List LinearGate) (g : LinearGate) :
    LV sc x (gs ++ [g]) = LV sc x gs ++ [gev sc x (LV sc x gs) g] := by
  simp [LV, List.foldl_append]

theorem LV_length (sc x : List R) (gs : List LinearGate) : (LV sc x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [LV_snoc, ih]

theorem LV_append (sc x : List R) (gs hs : List LinearGate) :
    ∃ W, LV sc x (gs ++ hs) = LV sc x gs ++ W := by
  unfold LV; rw [List.foldl_append]; exact foldl_snoc_prefix sc x hs _

theorem rd_append (x V W : List R) (w : LinearWire) (n : ℕ) (hw : w.valid n V.length) :
    rd x (V ++ W) w = rd x V w := by
  cases w with
  | zero => rfl
  | input i => rfl
  | gate j =>
    simp only [rd, LinearWire.valid] at *
    rw [List.getD_append _ _ _ _ hw]

theorem foldl_toList_comm {α β : Type*} (F : Array α → β → Array α) (G : List α → β → List α)
    (hFG : ∀ arr g, (F arr g).toList = G arr.toList g) (gs : List β) (arr : Array α) :
    (gs.foldl F arr).toList = gs.foldl G arr.toList := by
  induction gs generalizing arr with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons]; rw [ih, hFG]

theorem eval_eq (p : LinearProgram) (sc x : List R) :
    p.eval sc x = p.outputs.map (rd x (LV sc x p.gates)) := by
  unfold LinearProgram.eval
  simp only
  apply List.map_congr_left
  intro w _
  cases w with
  | zero => rfl
  | input i => simp [rd, List.getD_eq_getElem?_getD]
  | gate i =>
    simp only [rd, List.getD_eq_getElem?_getD]
    rw [← Array.getElem?_toList,
      foldl_toList_comm _ (fun vals g => vals ++ [gev sc x vals g])]
    · rfl
    · intro arr g
      rw [Array.toList_push]
      congr 2
      cases g with
      | add a d => cases a <;> cases d <;> simp [gev, rd, List.getD_eq_getElem?_getD]
      | sub a d => cases a <;> cases d <;> simp [gev, rd, List.getD_eq_getElem?_getD]
      | scale k a => cases a <;> simp [gev, rd, List.getD_eq_getElem?_getD]

end AlmostLinearModComp.Composition.A2

namespace AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition

variable {R : Type*} [CommRing R]

def WOK (len : ℕ) (w : LinearWire) : Prop := w = .zero ∨ ∃ m < len, w = .gate m

theorem WOK.valid {len : ℕ} {w : LinearWire} (h : WOK len w) (r : ℕ) : w.valid r len := by
  rcases h with rfl | ⟨m, hm, rfl⟩
  · trivial
  · exact hm

theorem WOK.mono {len len' : ℕ} {w : LinearWire} (h : WOK len w) (hl : len ≤ len') : WOK len' w := by
  rcases h with rfl | ⟨m, hm, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, by omega, rfl⟩

theorem LinearWire.valid_mono {r len len' : ℕ} {w : LinearWire} (h : w.valid r len)
    (hl : len ≤ len') : w.valid r len' := by
  cases w with
  | zero => trivial
  | input i => exact h
  | gate j => exact lt_of_lt_of_le h hl

structure TOK (k r : ℕ) (B : AdjointBuilder) : Prop where
  inp : ∀ j, WOK B.gates.length (B.inputAdjoint j)
  gat : ∀ g, WOK B.gates.length (B.gateAdjoint g)
  gv : ∀ m (h : m < B.gates.length), (B.gates[m]).valid k r m

def rdT (sc b : List R) (B : AdjointBuilder) (w : LinearWire) : R := rd b (LV sc b B.gates) w

theorem rdT_ext (sc b : List R) {B B' : AdjointBuilder} (ops : List LinearGate)
    (hg : B'.gates = B.gates ++ ops) (r : ℕ) (w : LinearWire)
    (hw : w.valid r B.gates.length) : rdT sc b B' w = rdT sc b B w := by
  unfold rdT
  rw [hg]
  obtain ⟨W, hW⟩ := LV_append sc b B.gates ops
  rw [hW]
  apply rd_append _ _ _ _ r
  rw [LV_length]; exact hw

def Phi (sc b x : List R) (vp : ℕ → R) (s t : ℕ) (B : AdjointBuilder) : R :=
  ∑ j ∈ Finset.range s, rdT sc b B (B.inputAdjoint j) * x.getD j 0 +
    ∑ g ∈ Finset.range t, rdT sc b B (B.gateAdjoint g) * vp g

def tval (x : List R) (vp : ℕ → R) : LinearWire → R
  | .zero => 0
  | .input j => x.getD j 0
  | .gate g => vp g

theorem gate_new (sc b : List R) (B : AdjointBuilder) (op : LinearGate) :
    rd b (LV sc b (B.gates ++ [op])) (.gate B.gates.length) = gev sc b (LV sc b B.gates) op := by
  rw [LV_snoc]
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_right, LV_length]

theorem accumulate_spec (sc b x : List R) (vp : ℕ → R) {k r s t : ℕ} {B : AdjointBuilder}
    (hB : TOK k r B) (u : LinearWire) (hu : u.valid r B.gates.length)
    (tw : LinearWire) (htw : tw.valid s t) (sub : Bool) :
    TOK k r (B.accumulate tw u sub) ∧
    (∃ ops : List LinearGate, ops.length ≤ 1 ∧ (B.accumulate tw u sub).gates = B.gates ++ ops) ∧
    Phi sc b x vp s t (B.accumulate tw u sub) =
      Phi sc b x vp s t B + (if sub then -(rdT sc b B u) else rdT sc b B u) * tval x vp tw := by

  have hold_in : ∀ j, (B.inputAdjoint j).valid r B.gates.length := fun j => (hB.inp j).valid r
  have hold_g : ∀ g, (B.gateAdjoint g).valid r B.gates.length := fun g => (hB.gat g).valid r
  cases tw with
  | zero =>
    refine ⟨?_, ⟨[], by simp, by simp [AdjointBuilder.accumulate]⟩, ?_⟩
    · simpa [AdjointBuilder.accumulate] using hB
    · simp [AdjointBuilder.accumulate, tval]
  | input i =>
    have hi : i < s := htw
    set op : LinearGate := if sub then LinearGate.sub (B.inputAdjoint i) u
      else LinearGate.add (B.inputAdjoint i) u with hop
    have hacc : B.accumulate (.input i) u sub =
        { B with gates := B.gates ++ [op],
                 inputAdjoint := Function.update B.inputAdjoint i (.gate B.gates.length) } := by
      simp [AdjointBuilder.accumulate, hop]
    rw [hacc]
    have hlen : (B.gates ++ [op]).length = B.gates.length + 1 := by simp
    refine ⟨⟨?_, ?_, ?_⟩, ⟨[op], by simp, rfl⟩, ?_⟩
    · intro j
      simp only [Function.update_apply]
      split_ifs
      · exact Or.inr ⟨B.gates.length, by simp, rfl⟩
      · exact (hB.inp j).mono (by simp)
    · intro g; exact (hB.gat g).mono (by simp)
    · intro m hm
      simp only at hm ⊢
      by_cases hm' : m < B.gates.length
      · rw [List.getElem_append_left hm']; exact hB.gv m hm'
      · have : m = B.gates.length := by simp at hm; omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero, hop]
        split_ifs <;> exact ⟨hold_in i, hu⟩
    · set B1 : AdjointBuilder := { B with gates := B.gates ++ [op], inputAdjoint := Function.update B.inputAdjoint i (.gate B.gates.length) } with hB1
      have hval : rdT sc b B1 (.gate B.gates.length) =
          rdT sc b B (B.inputAdjoint i) + (if sub then -(rdT sc b B u) else rdT sc b B u) := by
        rw [hB1]; unfold rdT; simp only
        rw [gate_new]
        rw [hop]; split_ifs <;> simp [gev, sub_eq_add_neg] <;> rfl
      have hterm : ∀ j, rdT sc b B1 (B1.inputAdjoint j) * x.getD j 0 =
          rdT sc b B (B.inputAdjoint j) * x.getD j 0 +
            if j = i then (if sub then -(rdT sc b B u) else rdT sc b B u) * x.getD j 0 else 0 := by
        intro j
        show rdT sc b B1 (Function.update B.inputAdjoint i (.gate B.gates.length) j) * _ = _
        by_cases h : j = i
        · rw [h]
          rw [Function.update_self, hval, if_pos rfl]; ring
        · rw [Function.update_of_ne h, if_neg h,
            rdT_ext sc b (B := B) (B' := B1) [op] rfl r _ (hold_in j)]; ring
      have hg : ∀ j, rdT sc b B1 (B1.gateAdjoint j) = rdT sc b B (B.gateAdjoint j) :=
        fun j => rdT_ext sc b (B := B) (B' := B1) [op] rfl r _ (hold_g j)
      unfold Phi
      simp only [hterm, hg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hi,
        if_true, tval]
      ring
  | gate g0 =>
    have hi : g0 < t := htw
    set op : LinearGate := if sub then LinearGate.sub (B.gateAdjoint g0) u
      else LinearGate.add (B.gateAdjoint g0) u with hop
    have hacc : B.accumulate (.gate g0) u sub =
        { B with gates := B.gates ++ [op],
                 gateAdjoint := Function.update B.gateAdjoint g0 (.gate B.gates.length) } := by
      simp [AdjointBuilder.accumulate, hop]
    rw [hacc]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨[op], by simp, rfl⟩, ?_⟩
    · intro j; exact (hB.inp j).mono (by simp)
    · intro j
      simp only [Function.update_apply]
      split_ifs
      · exact Or.inr ⟨B.gates.length, by simp, rfl⟩
      · exact (hB.gat j).mono (by simp)
    · intro m hm
      simp only at hm ⊢
      by_cases hm' : m < B.gates.length
      · rw [List.getElem_append_left hm']; exact hB.gv m hm'
      · have : m = B.gates.length := by simp at hm; omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero, hop]
        split_ifs <;> exact ⟨hold_g g0, hu⟩
    · set B1 : AdjointBuilder := { B with gates := B.gates ++ [op], gateAdjoint := Function.update B.gateAdjoint g0 (.gate B.gates.length) } with hB1
      have hval : rdT sc b B1 (.gate B.gates.length) =
          rdT sc b B (B.gateAdjoint g0) + (if sub then -(rdT sc b B u) else rdT sc b B u) := by
        rw [hB1]; unfold rdT; simp only
        rw [gate_new]
        rw [hop]; split_ifs <;> simp [gev, sub_eq_add_neg] <;> rfl
      have hterm : ∀ j, rdT sc b B1 (B1.gateAdjoint j) * vp j =
          rdT sc b B (B.gateAdjoint j) * vp j +
            if j = g0 then (if sub then -(rdT sc b B u) else rdT sc b B u) * vp j else 0 := by
        intro j
        show rdT sc b B1 (Function.update B.gateAdjoint g0 (.gate B.gates.length) j) * _ = _
        by_cases h : j = g0
        · rw [h]
          rw [Function.update_self, hval, if_pos rfl]; ring
        · rw [Function.update_of_ne h, if_neg h,
            rdT_ext sc b (B := B) (B' := B1) [op] rfl r _ (hold_g j)]; ring
      have hg : ∀ j, rdT sc b B1 (B1.inputAdjoint j) = rdT sc b B (B.inputAdjoint j) :=
        fun j => rdT_ext sc b (B := B) (B' := B1) [op] rfl r _ (hold_in j)
      unfold Phi
      simp only [hterm, hg, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hi,
        if_true, tval]
      ring

end AlmostLinearModComp.Composition.A2

namespace AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition

variable {R : Type*} [CommRing R]

def seedF (b : AdjointBuilder) (wi : LinearWire × ℕ) : AdjointBuilder :=
  b.accumulate wi.1 (.input wi.2)

def revF (b : AdjointBuilder) (gi : LinearGate × ℕ) : AdjointBuilder :=
  reverseLinearGate b gi.1 gi.2

def init0 : AdjointBuilder :=
  { gates := [], inputAdjoint := fun _ => .zero, gateAdjoint := fun _ => .zero }

def finB (p : LinearProgram) : AdjointBuilder :=
  p.gates.zipIdx.reverse.foldl revF (p.outputs.zipIdx.foldl seedF init0)

theorem tp_eq (p : LinearProgram) (s : ℕ) :
    transposeProgram p s =
      { gates := (finB p).gates, outputs := List.ofFn fun i : Fin s => (finB p).inputAdjoint i } :=
  rfl

theorem TOK_init (k r : ℕ) : TOK k r init0 :=
  ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun m h => by simp [init0] at h⟩

theorem Phi_init (sc b x : List R) (vp : ℕ → R) (s t : ℕ) : Phi sc b x vp s t init0 = 0 := by
  simp [Phi, init0, rdT, rd]

theorem gev_append (sc x V W : List R) (g : LinearGate) (k s : ℕ)
    (hg : g.valid k s V.length) : gev sc x (V ++ W) g = gev sc x V g := by
  cases g with
  | add a d => simp only [gev]; rw [rd_append _ _ _ _ s hg.1, rd_append _ _ _ _ s hg.2]
  | sub a d => simp only [gev]; rw [rd_append _ _ _ _ s hg.1, rd_append _ _ _ _ s hg.2]
  | scale k' a => simp only [gev]; rw [rd_append _ _ _ _ s hg.2]

theorem seed_spec (sc b x : List R) (vp : ℕ → R) {k r s c : ℕ} (os : List LinearWire)
    (hos : ∀ w ∈ os, w.valid s c) (hlen : os.length ≤ r) (B : AdjointBuilder) (hB : TOK k r B) :
    TOK k r (os.zipIdx.foldl seedF B) ∧
    (∃ ops : List LinearGate, ops.length ≤ os.length ∧
      (os.zipIdx.foldl seedF B).gates = B.gates ++ ops) ∧
    Phi sc b x vp s c (os.zipIdx.foldl seedF B) =
      Phi sc b x vp s c B +
        ∑ i ∈ Finset.range os.length, b.getD i 0 * tval x vp (os.getD i .zero) := by
  induction os using List.reverseRecOn with
  | nil => exact ⟨hB, ⟨[], by simp, by simp⟩, by simp⟩
  | append_singleton os o ih =>
    have hos' : ∀ w ∈ os, w.valid s c := fun w hw => hos w (by simp [hw])
    obtain ⟨h1, ⟨ops, hops, hg⟩, h3⟩ := ih hos' (by simp at hlen; omega)
    rw [List.zipIdx_append, List.foldl_append]
    simp only [List.zipIdx_singleton, Nat.zero_add, List.foldl_cons, List.foldl_nil]
    set B1 := os.zipIdx.foldl seedF B
    have hu : (LinearWire.input os.length).valid r B1.gates.length := by
      show os.length < r; simp at hlen; omega
    obtain ⟨t1, ⟨ops2, hops2, hg2⟩, t3⟩ :=
      accumulate_spec sc b x vp h1 (.input os.length) hu o (hos o (by simp)) false
    refine ⟨t1, ⟨ops ++ ops2, by simp; omega, ?_⟩, ?_⟩
    · simp only [seedF]; rw [hg2, hg, List.append_assoc]
    · simp only [seedF]
      rw [t3, h3]
      simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton,
        Finset.sum_range_succ]
      have hrd : rdT sc b B1 (.input os.length) = b.getD os.length 0 := rfl
      rw [hrd]
      have hget : ∀ i ∈ Finset.range os.length, b.getD i 0 * tval x vp ((os ++ [o]).getD i .zero) =
          b.getD i 0 * tval x vp (os.getD i .zero) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [List.getD_append _ _ _ _ hi]
      rw [Finset.sum_congr rfl hget]
      have : (os ++ [o]).getD os.length .zero = o := by simp
      rw [this]; ring

def gevT (sc x : List R) (vp : ℕ → R) : LinearGate → R
  | .add a d => tval x vp a + tval x vp d
  | .sub a d => tval x vp a - tval x vp d
  | .scale kk a => sc.getD kk 0 * tval x vp a

theorem rev_step (sc b x : List R) (vp : ℕ → R) {k r s : ℕ} (B : AdjointBuilder) (hB : TOK k r B)
    (g : LinearGate) (i : ℕ) (hg : g.valid k s i)
    (hvp : vp i = gevT sc x vp g) :
    TOK k r (reverseLinearGate B g i) ∧
    (∃ ops : List LinearGate, ops.length ≤ 2 ∧ (reverseLinearGate B g i).gates = B.gates ++ ops) ∧
    Phi sc b x vp s i (reverseLinearGate B g i) = Phi sc b x vp s (i + 1) B := by
  have hsucc : Phi sc b x vp s (i + 1) B =
      Phi sc b x vp s i B + rdT sc b B (B.gateAdjoint i) * vp i := by
    simp only [Phi, Finset.sum_range_succ]; ring
  have hv : (B.gateAdjoint i).valid r B.gates.length := (hB.gat i).valid r
  cases g with
  | add a d =>
    simp only [reverseLinearGate]
    obtain ⟨a1, ⟨o1, ho1, hg1⟩, a3⟩ := accumulate_spec sc b x vp hB _ hv a hg.1 false
    have hv' : (B.gateAdjoint i).valid r (B.accumulate a (B.gateAdjoint i) false).gates.length :=
      LinearWire.valid_mono hv (by rw [hg1]; simp)
    obtain ⟨b1, ⟨o2, ho2, hg2⟩, b3⟩ := accumulate_spec sc b x vp a1 _ hv' d hg.2 false
    refine ⟨b1, ⟨o1 ++ o2, by simp; omega, by rw [hg2, hg1, List.append_assoc]⟩, ?_⟩
    rw [b3, a3, hsucc, hvp, rdT_ext sc b o1 hg1 r _ hv]
    simp only [gevT, Bool.false_eq_true, if_false]; ring
  | sub a d =>
    simp only [reverseLinearGate]
    obtain ⟨a1, ⟨o1, ho1, hg1⟩, a3⟩ := accumulate_spec sc b x vp hB _ hv a hg.1 false
    have hv' : (B.gateAdjoint i).valid r (B.accumulate a (B.gateAdjoint i) false).gates.length :=
      LinearWire.valid_mono hv (by rw [hg1]; simp)
    obtain ⟨b1, ⟨o2, ho2, hg2⟩, b3⟩ := accumulate_spec sc b x vp a1 _ hv' d hg.2 true
    refine ⟨b1, ⟨o1 ++ o2, by simp; omega, by rw [hg2, hg1, List.append_assoc]⟩, ?_⟩
    rw [b3, a3, hsucc, hvp, rdT_ext sc b o1 hg1 r _ hv]
    simp only [gevT, Bool.false_eq_true, if_false, if_true]; ring
  | scale kk a =>
    simp only [reverseLinearGate]
    set B' : AdjointBuilder := { B with gates := B.gates ++ [LinearGate.scale kk (B.gateAdjoint i)] }
      with hB'
    have tB' : TOK k r B' := by
      refine ⟨fun j => (hB.inp j).mono (by simp [B']), fun j => (hB.gat j).mono (by simp [B']), ?_⟩
      intro m hm
      simp only [B'] at hm ⊢
      by_cases hm' : m < B.gates.length
      · rw [List.getElem_append_left hm']; exact hB.gv m hm'
      · have : m = B.gates.length := by simp at hm; omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact ⟨hg.1, hv⟩
    have hu : (LinearWire.gate B.gates.length).valid r B'.gates.length := by
      show B.gates.length < (B.gates ++ _).length; simp
    obtain ⟨a1, ⟨o1, ho1, hg1⟩, a3⟩ := accumulate_spec sc b x vp tB' _ hu a hg.2 false
    refine ⟨a1, ⟨LinearGate.scale kk (B.gateAdjoint i) :: o1, by simp; omega,
      by rw [hg1]; simp [B']⟩, ?_⟩
    rw [a3, hsucc, hvp]
    have hPhi : Phi sc b x vp s i B' = Phi sc b x vp s i B := by
      unfold Phi
      simp only [B']
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [rdT_ext sc b [LinearGate.scale kk (B.gateAdjoint i)] rfl r _ ((hB.inp j).valid r)]
      · apply Finset.sum_congr rfl; intro j _
        rw [rdT_ext sc b [LinearGate.scale kk (B.gateAdjoint i)] rfl r _ ((hB.gat j).valid r)]
    have hnew : rdT sc b B' (.gate B.gates.length) = sc.getD kk 0 * rdT sc b B (B.gateAdjoint i) := by
      unfold rdT; simp only [B']; rw [gate_new]; rfl
    rw [hPhi, hnew]
    simp only [gevT, Bool.false_eq_true, if_false]; ring

theorem rev_spec (sc b x : List R) {k r s : ℕ} (p : LinearProgram)
    (hgv : ∀ i : Fin p.gates.length, (p.gates[i]).valid k s i.val)
    (gs : List LinearGate) (hpre : ∃ rest, gs ++ rest = p.gates)
    (B : AdjointBuilder) (hB : TOK k r B) :
    let vp := fun g => (LV sc x p.gates).getD g 0
    TOK k r (gs.zipIdx.reverse.foldl revF B) ∧
    (∃ ops : List LinearGate, ops.length ≤ 2 * gs.length ∧
      (gs.zipIdx.reverse.foldl revF B).gates = B.gates ++ ops) ∧
    Phi sc b x vp s 0 (gs.zipIdx.reverse.foldl revF B) = Phi sc b x vp s gs.length B := by
  intro vp
  induction gs using List.reverseRecOn generalizing B with
  | nil => exact ⟨hB, ⟨[], by simp, by simp⟩, rfl⟩
  | append_singleton gs g ih =>
    obtain ⟨rest, hrest⟩ := hpre
    have hpre' : ∃ rest, gs ++ rest = p.gates := ⟨g :: rest, by rw [← hrest]; simp⟩
    rw [List.zipIdx_append, List.reverse_append]
    simp only [List.zipIdx_singleton, Nat.zero_add, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]

    have hlt : gs.length < p.gates.length := by rw [← hrest]; simp
    have hgi : p.gates[gs.length] = g := by
      simp only [← hrest]; simp
    have hgval : g.valid k s gs.length := by
      have h2 : p.gates[(⟨gs.length, hlt⟩ : Fin p.gates.length)] = g := hgi
      have := hgv ⟨gs.length, hlt⟩; rw [h2] at this; exact this
    have hLV : (LV sc x p.gates) = LV sc x gs ++ [gev sc x (LV sc x gs) g] ++
        (LV sc x (gs ++ [g] ++ rest)).drop (gs.length + 1) := by
      rw [← hrest]
      obtain ⟨W, hW⟩ := LV_append sc x (gs ++ [g]) rest
      rw [hW, ← LV_snoc, List.drop_left' (l₁ := LV sc x (gs ++ [g])) (by simp [LV_length])]
    have hvp : vp gs.length = gev sc x (LV sc x p.gates) g := by
      simp only [vp]
      rw [hLV]
      rw [List.append_assoc, gev_append sc x _ _ g k s (by rw [LV_length]; exact hgval)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, LV_length]
    have htv : ∀ w : LinearWire, tval x vp w = rd x (LV sc x p.gates) w := by
      intro w; cases w <;> rfl
    have hgg : ∀ g' : LinearGate, gev sc x (LV sc x p.gates) g' = gevT sc x vp g' := by
      intro g'; cases g' <;> simp [gev, gevT, htv]
    have hvp' : vp gs.length = gevT sc x vp g := by rw [hvp, hgg]
    obtain ⟨t1, ⟨o1, ho1, hg1⟩, t3⟩ := rev_step sc b x vp B hB g gs.length hgval hvp'
    obtain ⟨u1, ⟨o2, ho2, hg2⟩, u3⟩ := ih hpre' _ t1
    refine ⟨u1, ⟨o1 ++ o2, by simp; omega, ?_⟩, ?_⟩
    · show (List.foldl revF (reverseLinearGate B g gs.length) gs.zipIdx.reverse).gates = _
      rw [hg2, hg1, List.append_assoc]
    · show Phi sc b x vp s 0 (List.foldl revF (reverseLinearGate B g gs.length) gs.zipIdx.reverse) = _
      rw [u3, t3]; simp

theorem finB_spec (sc b x : List R) {k r s : ℕ} (p : LinearProgram) (hv : p.valid k s r) :
    let vp := fun g => (LV sc x p.gates).getD g 0
    TOK k r (finB p) ∧ (finB p).gates.length ≤ r + 2 * p.gates.length ∧
    Phi sc b x vp s 0 (finB p) =
      ∑ i ∈ Finset.range r, b.getD i 0 * (p.eval sc x).getD i 0 := by
  intro vp
  obtain ⟨hgv, hol, how⟩ := hv
  obtain ⟨s1, ⟨o1, ho1, hg1⟩, s3⟩ :=
    seed_spec sc b x vp (k := k) (r := r) (s := s) (c := p.gates.length) p.outputs how
      (by rw [hol]) init0 (TOK_init k r)
  obtain ⟨r1, ⟨o2, ho2, hg2⟩, r3⟩ := rev_spec sc b x p hgv p.gates ⟨[], by simp⟩ _ s1
  refine ⟨r1, ?_, ?_⟩
  · unfold finB; rw [hg2, hg1]; simp [init0]; omega
  · unfold finB; rw [r3, s3, Phi_init, zero_add, hol]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    rw [eval_eq]
    have hi' : i < p.outputs.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some]
    cases p.outputs[i] <;> rfl

theorem pairing {k r s : ℕ} (p : LinearProgram) (hv : p.valid k s r) (sc x b : List R) :
    ∑ i ∈ Finset.range r, b.getD i 0 * (p.eval sc x).getD i 0 =
      ∑ j ∈ Finset.range s, ((transposeProgram p s).eval sc b).getD j 0 * x.getD j 0 := by
  obtain ⟨_, _, h3⟩ := finB_spec sc b x p hv
  rw [← h3]
  unfold Phi
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  rw [tp_eq, eval_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
  simp [hj, rdT]

theorem tp_valid_cost {k r s : ℕ} (p : LinearProgram) (hv : p.valid k s r) :
    (transposeProgram p s).valid k r s ∧
    (transposeProgram p s).gates.length ≤ r + 2 * p.gates.length ∧
    ∀ w ∈ (transposeProgram p s).outputs, w = .zero ∨ ∃ m, w = .gate m := by
  obtain ⟨h1, h2, _⟩ := finB_spec ([] : List ℤ) [] [] p hv
  rw [tp_eq]
  refine ⟨⟨fun i => h1.gv i.val i.isLt, by simp, ?_⟩, h2, ?_⟩
  · intro w hw
    simp only [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact (h1.inp i).valid r
  · intro w hw
    simp only [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    rcases h1.inp i with h | ⟨m, _, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, h⟩

end AlmostLinearModComp.Composition.A2

namespace AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem flat_eq {α : Type*} {m n : ℕ} (y : Fin m → Fin n → α) :
    (List.ofFn fun i => List.ofFn (y i)).flatten =
      List.ofFn fun I : Fin (m * n) =>
        y ⟨I / n, by
            have hI := I.isLt
            have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hI)
            exact (Nat.div_lt_iff_lt_mul hn).2 hI⟩
          ⟨I % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; have := I.isLt; simp at this))⟩ := by
  rw [List.ofFn_mul]
  congr 1; congr 1; funext i; congr 1; funext j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have h2 : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext h1.symm
  · exact Fin.ext h2.symm

theorem getD_flat {α : Type*} {m n : ℕ} (y : Fin m → Fin n → α) (d : α) (i : Fin m) (j : Fin n) :
    (List.ofFn fun i => List.ofFn (y i)).flatten.getD (i.val * n + j.val) d = y i j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : i.val * n + j.val < m * n := by
    have := i.isLt; have := j.isLt; nlinarith
  rw [flat_eq]
  rw [show i.val * n + j.val = (⟨i.val * n + j.val, hlt⟩ : Fin (m * n)).val from rfl, getD_ofFn]
  have h1 : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have h2 : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem sum_flat {M : Type*} [AddCommMonoid M] (m n : ℕ) (F : ℕ → M) :
    ∑ I ∈ Finset.range (m * n), F I = ∑ i : Fin m, ∑ t : Fin n, F (i.val * n + t.val) := by
  rw [Finset.sum_range, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro t _
  congr 1
  simp [finProdFinEquiv]; ring

variable {R : Type} [CommRing R]

theorem part1 {k r s : ℕ} (p : LinearProgram) (hv : p.valid k s r) (scalars : List R)
    (A : Matrix (Fin r) (Fin s) R)
    (hA : ∀ x : Fin s → R, p.eval scalars (List.ofFn x) = matrixAction A x)
    (b : Fin r → R) :
    (transposeProgram p s).eval scalars (List.ofFn b) = matrixAction A.transpose b := by
  have hlen : ((transposeProgram p s).eval scalars (List.ofFn b)).length = s := by
    rw [eval_eq, List.length_map]; exact (tp_valid_cost p hv).1.2.1
  apply List.ext_getElem (by rw [hlen]; simp [matrixAction])
  intro j h1 h2
  rw [hlen] at h1
  set jj : Fin s := ⟨j, h1⟩
  have hp := pairing p hv scalars (List.ofFn (Pi.single jj (1 : R))) (List.ofFn b)
  rw [hA, Finset.sum_range, Finset.sum_range] at hp
  simp only [matrixAction, getD_ofFn, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hp
  have hp' : ((transposeProgram p s).eval scalars (List.ofFn b)).getD j 0 =
      ∑ i : Fin r, b i * A i jj := hp.symm
  simp only [matrixAction, List.getElem_ofFn, Matrix.transpose_apply]
  rw [← List.getD_eq_getElem _ 0, hp']
  apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _

theorem rbi_eq (q i t : ℕ) (ht : t < q) : reverseBlockIndex q (i * q + t) = i * q + (q - 1 - t) := by
  have hq : 0 < q := by omega
  unfold reverseBlockIndex
  have h1 : (i * q + t) / q = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : (i * q + t) % q = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h1, h2]

theorem rd_rev (q N : ℕ) (β β' V : List R) (hβ : ∀ i < N, β'.getD i 0 = β.getD (reverseBlockIndex q i) 0)
    (w : LinearWire) (m : ℕ) (hw : w.valid N m) :
    rd β V (reverseInputWire q w) = rd β' V w := by
  cases w with
  | zero => rfl
  | gate j => rfl
  | input i => simp only [reverseInputWire, rd]; rw [hβ i hw]

theorem LV_rev (q N k : ℕ) (sc β β' : List R)
    (hβ : ∀ i < N, β'.getD i 0 = β.getD (reverseBlockIndex q i) 0)
    (gs : List LinearGate) (hgs : ∀ g ∈ gs, ∃ m, g.valid k N m) :
    LV sc β (gs.map (reverseInputGate q)) = LV sc β' gs := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, LV_snoc, LV_snoc, ih (fun g hg => hgs g (by simp [hg]))]
    congr 2
    obtain ⟨m, hm⟩ := hgs g (by simp)
    cases g with
    | add a d => simp only [reverseInputGate, gev]; rw [rd_rev q N β β' _ hβ a m hm.1, rd_rev q N β β' _ hβ d m hm.2]
    | sub a d => simp only [reverseInputGate, gev]; rw [rd_rev q N β β' _ hβ a m hm.1, rd_rev q N β β' _ hβ d m hm.2]
    | scale kk a => simp only [reverseInputGate, gev]; rw [rd_rev q N β β' _ hβ a m hm.2]

theorem reorder {α : Type*} (s q : ℕ) (z : List α) (d : α) (hz : z.length = s * q) :
    (List.range s).flatMap (fun i => ((z.drop (i * q)).take q).reverse) =
      (List.ofFn fun j : Fin s => List.ofFn fun k' : Fin q => z.getD (j.val * q + (q - 1 - k'.val)) d).flatten := by
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hjq : (j + 1) * q ≤ s * q := Nat.mul_le_mul_right _ h1
  have hjq' : j * q + q ≤ s * q := by rw [Nat.add_mul, Nat.one_mul] at hjq; exact hjq
  apply List.ext_getElem
  · simp [hz]; rw [Nat.add_mul] at hjq; omega
  · intro k' k1 k2
    simp only [List.length_ofFn] at k2
    simp only [List.getElem_reverse, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by rw [hz]; omega)]
    congr 1
    simp only [List.length_take, List.length_drop, hz]
    omega

theorem part2 {k r s q : ℕ} (hq : 1 ≤ q) (p : LinearProgram) (hv : p.valid k (s * q) (r * q))
    (scalars : List R) (A : Matrix (Fin r) (Fin s) (Polynomial R))
    (hA : ∀ x : Fin s → Fin q → R,
      p.eval scalars ((List.ofFn fun i => List.ofFn (x i)).flatten) = coefficientAction q A x)
    (b : Fin r → Fin q → R) :
    (transposeTruncated p s q).eval scalars ((List.ofFn fun i => List.ofFn (b i)).flatten) =
      coefficientAction q A.transpose b := by
  set β := (List.ofFn fun i => List.ofFn (b i)).flatten with hβdef
  set β' : List R := List.ofFn fun I : Fin (r * q) => β.getD (reverseBlockIndex q I) 0 with hβ'def
  have hβ : ∀ i < r * q, β'.getD i 0 = β.getD (reverseBlockIndex q i) 0 := by
    intro i hi
    rw [hβ'def, show i = (⟨i, hi⟩ : Fin (r * q)).val from rfl, getD_ofFn]
  obtain ⟨tpv, _, tpo⟩ := tp_valid_cost p hv
  set tp := transposeProgram p (s * q) with htp

  have heval : (transposeTruncated p s q).eval scalars β =
      (List.range s).flatMap (fun i => (((tp.eval scalars β').drop (i * q)).take q).reverse) := by
    rw [eval_eq]
    simp only [transposeTruncated, ← htp]
    rw [LV_rev q (r * q) k scalars β β' hβ tp.gates (by
      intro g hg
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
      exact ⟨m, tpv.1 ⟨m, hm⟩⟩)]
    have hmap : tp.outputs.map (rd β (LV scalars β' tp.gates)) =
        tp.outputs.map (rd β' (LV scalars β' tp.gates)) := by
      apply List.map_congr_left
      intro w hw
      rcases tpo w hw with rfl | ⟨m, rfl⟩ <;> rfl
    rw [eval_eq, List.map_flatMap]
    congr 1; funext i
    rw [List.map_reverse, List.map_take, List.map_drop, hmap]
  have hzlen : (tp.eval scalars β').length = s * q := by
    rw [eval_eq, List.length_map]; exact tpv.2.1
  rw [heval, reorder s q _ 0 hzlen]
  unfold coefficientAction
  congr 1; congr 1; funext j; congr 1; funext k'

  set kk : Fin q := Fin.rev k'
  set x' : Fin s → Fin q → R := fun j0 k0 => if j0 = j ∧ k0 = kk then 1 else 0 with hx'
  have hp := pairing p hv scalars ((List.ofFn fun i => List.ofFn (x' i)).flatten) β'
  rw [hA, sum_flat, sum_flat] at hp
  simp only [getD_flat] at hp

  have hR : ∑ i : Fin s, ∑ t : Fin q, (tp.eval scalars β').getD (i.val * q + t.val) 0 * x' i t =
      (tp.eval scalars β').getD (j.val * q + (q - 1 - k'.val)) 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single kk]
      · simp [hx', kk, Fin.val_rev]; congr 2; omega
      · intro t _ ht; simp [hx', ht]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero; intro t _; simp [hx', hi]
    · simp
  rw [← htp, hR] at hp
  rw [← hp]

  unfold coefficientAction
  simp only [getD_flat]
  have hβ'v : ∀ (i : Fin r) (t : Fin q), β'.getD (i.val * q + t.val) 0 = b i (Fin.rev t) := by
    intro i t
    have hlt : i.val * q + t.val < r * q := by
      have := i.isLt; have := t.isLt; nlinarith
    rw [hβ _ hlt, rbi_eq q i t t.isLt, hβdef]
    have := getD_flat b 0 i (Fin.rev t)
    rw [Fin.val_rev] at this
    rw [show q - 1 - t.val = q - (t.val + 1) by omega, this]
  simp only [hβ'v]
  apply Finset.sum_congr rfl; intro i _
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl; intro u _
  simp only [Fin.revPerm_apply, Fin.rev_rev, Matrix.transpose_apply]
  have hG : ∑ j0 : Fin s, ∑ k0 : Fin q,
      (if k0.val ≤ (Fin.rev u).val then (A i j0).coeff ((Fin.rev u).val - k0.val) * x' j0 k0 else 0) =
      if kk.val ≤ (Fin.rev u).val then (A i j).coeff ((Fin.rev u).val - kk.val) else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single kk]
      · simp [hx']
      · intro t _ ht; simp [hx', ht]
      · simp
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro t _; simp [hx', hi']
    · simp
  rw [hG]
  simp only [kk, Fin.val_rev]
  have hu := u.isLt; have hk := k'.isLt
  by_cases h : u.val ≤ k'.val
  · rw [if_pos (by omega), if_pos h]
    rw [show q - (u.val + 1) - (q - (k'.val + 1)) = k'.val - u.val by omega]; ring
  · rw [if_neg (by omega), if_neg h]; ring

end AlmostLinearModComp.Composition.A2

namespace AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition

theorem rbi_lt {q r i : ℕ} (hq : 1 ≤ q) (hi : i < r * q) : reverseBlockIndex q i < r * q := by
  unfold reverseBlockIndex
  have h1 : i / q < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have h2 : (i / q + 1) * q ≤ r * q := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  have h3 : i % q < q := Nat.mod_lt _ (by omega)
  omega

theorem riw_valid {q N m : ℕ} (hq : 1 ≤ q) (w : LinearWire) (hw : w.valid (N * q) m) :
    (reverseInputWire q w).valid (N * q) m := by
  cases w with
  | zero => trivial
  | gate j => exact hw
  | input i => exact rbi_lt hq hw

theorem rig_valid {q N m k : ℕ} (hq : 1 ≤ q) (g : LinearGate) (hg : g.valid k (N * q) m) :
    (reverseInputGate q g).valid k (N * q) m := by
  cases g with
  | add a d => exact ⟨riw_valid hq a hg.1, riw_valid hq d hg.2⟩
  | sub a d => exact ⟨riw_valid hq a hg.1, riw_valid hq d hg.2⟩
  | scale kk a => exact ⟨hg.1, riw_valid hq a hg.2⟩

theorem tt_valid_cost {k r s q : ℕ} (hq : 1 ≤ q) (p : LinearProgram) (hv : p.valid k (s * q) (r * q)) :
    (transposeTruncated p s q).valid k (r * q) (s * q) ∧
    (transposeTruncated p s q).gates.length ≤ r * q + 2 * p.gates.length := by
  obtain ⟨tpv, tpc, _⟩ := tp_valid_cost p hv
  set tp := transposeProgram p (s * q) with htp
  have hz : tp.outputs.length = s * q := tpv.2.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hi : i.val < tp.gates.length := by simpa [transposeTruncated, ← htp] using i.isLt
    show LinearGate.valid k (r * q) i.val
      ((tp.gates.map (reverseInputGate q))[i.val]'(by simpa using hi))
    rw [List.getElem_map]
    exact rig_valid hq _ (tpv.1 ⟨i.val, hi⟩)
  · simp only [transposeTruncated, ← htp]
    rw [reorder s q tp.outputs .zero hz, flat_eq, List.length_ofFn]
  · intro w hw
    simp only [transposeTruncated, ← htp, List.mem_flatMap, List.mem_reverse] at hw ⊢
    obtain ⟨i, _, hw⟩ := hw
    have hw' : w ∈ tp.outputs := List.mem_of_mem_drop (List.mem_of_mem_take hw)
    simpa using tpv.2.2 w hw'
  · simp only [transposeTruncated, ← htp, List.length_map]; exact tpc

end AlmostLinearModComp.Composition.A2

open AlmostLinearModComp.Composition in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      (∀ (k r s : ℕ) (p : LinearProgram), p.valid k s r →
        (transposeProgram p s).valid k r s ∧
        ((transposeProgram p s).cost : ℝ) ≤ C * (p.cost + r + s) ∧
        ∀ (R : Type) [CommRing R] (scalars : List R), scalars.length = k →
          ∀ A : Matrix (Fin r) (Fin s) R,
            (∀ x : Fin s → R, p.eval scalars (List.ofFn x) = matrixAction A x) →
            ∀ b : Fin r → R,
              (transposeProgram p s).eval scalars (List.ofFn b) =
                matrixAction A.transpose b) ∧
      (∀ (k r s q : ℕ) (hq : 1 ≤ q) (p : LinearProgram),
        p.valid k (s * q) (r * q) →
        (transposeTruncated p s q).valid k (r * q) (s * q) ∧
        ((transposeTruncated p s q).cost : ℝ) ≤ C * (p.cost + (r + s) * q) ∧
        ∀ (R : Type) [CommRing R] (scalars : List R), scalars.length = k →
          ∀ A : Matrix (Fin r) (Fin s) (Polynomial R),
            (∀ x : Fin s → Fin q → R,
              p.eval scalars ((List.ofFn fun i => List.ofFn (x i)).flatten) =
                coefficientAction q A x) →
            ∀ b : Fin r → Fin q → R,
              (transposeTruncated p s q).eval scalars
                  ((List.ofFn fun i => List.ofFn (b i)).flatten) =
                coefficientAction q A.transpose b) := by
  refine ⟨3, by norm_num, ?_, ?_⟩
  · intro k r s p hv
    obtain ⟨h1, h2, _⟩ := AlmostLinearModComp.Composition.A2.tp_valid_cost p hv
    refine ⟨h1, ?_, ?_⟩
    · have : (transposeProgram p s).cost ≤ 3 * (p.cost + r + s) := by
        unfold LinearProgram.cost; omega
      exact_mod_cast this
    · intro R _ scalars _ A hA b
      exact AlmostLinearModComp.Composition.A2.part1 p hv scalars A hA b
  · intro k r s q hq p hv
    obtain ⟨h1, h2⟩ := AlmostLinearModComp.Composition.A2.tt_valid_cost hq p hv
    refine ⟨h1, ?_, ?_⟩
    · have : (transposeTruncated p s q).cost ≤ 3 * (p.cost + (r + s) * q) := by
        unfold LinearProgram.cost
        have : r * q ≤ (r + s) * q := Nat.mul_le_mul_right _ (by omega)
        omega
      exact_mod_cast this
    · intro R _ scalars _ A hA b
      exact AlmostLinearModComp.Composition.A2.part2 hq p hv scalars A hA b
