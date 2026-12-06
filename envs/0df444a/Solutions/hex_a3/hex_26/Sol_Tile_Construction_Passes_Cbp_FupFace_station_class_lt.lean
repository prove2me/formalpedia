-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.FupFace.station_class_lt
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:05:04.907349+00:00
-- url     : https://prove2.me/submissions/54a4f4ea-39c4-417c-ab0d-70ae44cf8dfd

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.LocatedTree
section

set_option autoImplicit false

namespace Tile.Checker

namespace LocatedTree

variable {D : Nat → Type} {α : Type}

/-- Every rendered subtree has its intrinsic interval length. -/
@[simp] theorem render_size (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).size = n := by
  cases t <;> rfl

/-- Well-formed numeric sizes require no generated certificate: they follow
by structural induction from the interval-indexed constructors. -/
theorem render_wf (f : (i : Nat) → D i → α)
    {lo n : Nat} (t : LocatedTree D lo n) : (render f t).wfB = true := by
  induction t with
  | leaf => rfl
  | node l v r hl hr =>
      simp [render, IndexTree.T.wfB, hl, hr]

end LocatedTree

end Tile.Checker



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

namespace Data

variable (D : Data)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

/-- The class-site check reads the stock only. -/
theorem withTable_completeB : (D.withTable kt ot).completeB = D.completeB := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

/-- **The class sites of the BF1e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The class sites of the BF0o stock are complete.** -/
theorem data_complete : data.completeB = true := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

/-- **The class sites of the BF2e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

/-- **The class sites of the BF3e stock are complete** (the `BF` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF.data_complete

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

/-- **The class sites of the BF1o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

/-- **The class sites of the BF2o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

/-- **The class sites of the BF3o stock are complete** (the `BF0o` stock). -/
theorem data_complete : data.completeB = true := by
  rw [data_eq, Data.withTable_completeB]
  exact BF0o.data_complete

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by cases b <;> cases bp <;> simp [shapes]

theorem mem_sitesOfSlots_of (slots : Bool → Bool → List Slot) (b bp : Bool) (x : Slot)
    (hx : x ∈ slots b bp) (q : Direction 3) (c : ℕ) (hc : x.2.1.classAt q = some c) :
    ((b, bp, q, x.2.1, x.2.2) : Site) ∈ sitesOfSlots slots c := by
  simp only [sitesOfSlots, List.mem_flatMap, List.mem_filterMap]
  exact ⟨(b, bp), mem_shapes b bp, x, hx, q, mem_directions q, by simp [hc]⟩

theorem sitesFromSlots_getD (slots : Bool → Bool → List Slot) (n c : ℕ) (hc : c < n) :
    (sitesFromSlots slots n).getD c [] = sitesOfSlots slots c := by
  simp [sitesFromSlots, List.getD_eq_getElem?_getD, List.getElem?_range hc]

/-- **The post-elbow data is complete** whenever the source is (its extras are unchanged)
and the rewritten shapes name only classes below `nClasses`. -/
theorem complete_elbow (D : Data) (hC : D.Complete) (hb : classBoundB D.elbow = true) :
    D.elbow.Complete where
  slots := by
    intro b bp x hx q c hc
    refine ⟨?_, ?_⟩
    · simp only [classBoundB, List.all_eq_true] at hb
      have := hb (b, bp) (mem_shapes b bp) x hx q (mem_directions q)
      rw [hc] at this
      simpa using this
    · show _ ∈ (sitesFromSlots (fun b bp => elbowSlots (D.slots b bp)) D.nClasses).getD c []
      have hlt : c < D.nClasses := by
        simp only [classBoundB, List.all_eq_true] at hb
        have := hb (b, bp) (mem_shapes b bp) x hx q (mem_directions q)
        rw [hc] at this
        exact (by simpa using this : c < D.elbow.nClasses)
      rw [sitesFromSlots_getD _ _ _ hlt]
      exact mem_sitesOfSlots_of _ b bp x hx q c hc
  extras := hC.extras

theorem stock_cbpFamily (De Do : Data) :
    (cbpFamily De Do).stock =
      De.stock.image (GlueLift.liftTile fun l => (false, l)) ∪
        Do.elbow.stock.image (GlueLift.liftTile fun l => (true, l)) := by
  simp only [cbpFamily, Tile.Construction.Family.Family.stock_union,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_ofFinset]

theorem elbow_slots (D : Data) : D.elbow.slots = fun b bp => elbowSlots (D.slots b bp) := rfl

theorem elbow_nClasses (D : Data) : D.elbow.nClasses = D.nClasses := rfl

/-- `classBoundB` of an elbowed leaf reads only the source shapes and the class count. -/
theorem classBound_elbow_congr {D E : Data} (hs : D.slots = E.slots)
    (hc : D.nClasses = E.nClasses) : classBoundB D.elbow = classBoundB E.elbow := by
  unfold classBoundB
  rw [elbow_slots D, elbow_slots E, elbow_nClasses D, elbow_nClasses E, hs, hc]

theorem namesClass_of_classAt {κ : Kind} {q : Direction 3} {c : ℕ}
    (h : κ.classAt q = some c) : NamesClass κ c := by
  unfold Kind.classAt Kind.face at h
  unfold NamesClass
  split_ifs at h <;> simp [h]

theorem classAt_of_namesClass {κ : Kind} {c : ℕ} (h : NamesClass κ c) :
    ∃ q, κ.classAt q = some c := by
  have h1 : xp ≠ xm := by decide
  have h2 : ym ≠ xm := by decide
  have h3 : ym ≠ xp := by decide
  have h4 : yp ≠ xm := by decide
  have h5 : yp ≠ xp := by decide
  have h6 : yp ≠ ym := by decide
  have h7 : zm ≠ xm := by decide
  have h8 : zm ≠ xp := by decide
  have h9 : zm ≠ ym := by decide
  have h10 : zm ≠ yp := by decide
  have h11 : zp ≠ xm := by decide
  have h12 : zp ≠ xp := by decide
  have h13 : zp ≠ ym := by decide
  have h14 : zp ≠ yp := by decide
  have h15 : zp ≠ zm := by decide
  unfold NamesClass at h
  unfold Kind.classAt Kind.face
  rcases h with h | h | h | h | h | h
  · exact ⟨xm, by rw [if_pos rfl]; exact h⟩
  · exact ⟨xp, by rw [if_neg h1, if_pos rfl]; exact h⟩
  · exact ⟨ym, by rw [if_neg h2, if_neg h3, if_pos rfl]; exact h⟩
  · exact ⟨yp, by rw [if_neg h4, if_neg h5, if_neg h6, if_pos rfl]; exact h⟩
  · exact ⟨zm, by rw [if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos rfl]; exact h⟩
  · exact ⟨zp, by rw [if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15]; exact h⟩

theorem namesClass_saKind {κ : Kind} {c : ℕ} (h : NamesClass (saKind κ) c) :
    NamesClass κ c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · simp [saKind] at h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl h

theorem namesClass_elbowKind {κa κ2 : Kind} {c : ℕ} (h : NamesClass (elbowKind κa κ2) c) :
    NamesClass κa c ∨ NamesClass κ2 c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · simp [elbowKind] at h
  · simp [elbowKind] at h
  · simp [elbowKind] at h
  · exact Or.inl (Or.inl h)
  · simp [elbowKind] at h

theorem namesClass_sbKind {κ2 κb : Kind} {c : ℕ} (h : NamesClass (sbKind κ2 κb) c) :
    NamesClass κb c ∨ NamesClass κ2 c := by
  unfold NamesClass at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · simp [sbKind] at h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- Every class named on an elbowed shape is named on the source shape. -/
theorem elbowSlots_names : ∀ (l : List Slot) (x : Slot), x ∈ elbowSlots l → ∀ c,
    NamesClass x.2.1 c → ∃ y ∈ l, NamesClass y.2.1 c
  | [], _, hx, _, _ => absurd hx List.not_mem_nil
  | [_], x, hx, _, hc => ⟨x, hx, hc⟩
  | [_, _], x, hx, _, hc => ⟨x, hx, hc⟩
  | a :: b :: d :: rest, x, hx, c, hc => by
      by_cases h : storeMatch a b d = true
      · rw [elbowSlots, if_pos h] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨a, List.mem_cons_self, namesClass_saKind hc⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases namesClass_elbowKind hc with h' | h'
          · exact ⟨a, List.mem_cons_self, h'⟩
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rcases namesClass_sbKind hc with h' | h'
          · exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h'⟩
          · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
        · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
            hc⟩
      · rw [elbowSlots, if_neg h] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, hc⟩
        · obtain ⟨y, hy, hyc⟩ := elbowSlots_names (b :: d :: rest) x hx c hc
          exact ⟨y, List.mem_cons_of_mem _ hy, hyc⟩

/-- **The class bound of the elbowed data from the completeness of the source.** -/
theorem classBound_elbow_of_complete (D : Data) (hC : D.Complete) :
    classBoundB D.elbow = true := by
  unfold classBoundB
  simp only [List.all_eq_true]
  intro bb _ x hx q _
  cases hcq : x.2.1.classAt q with
  | none => rfl
  | some c =>
    obtain ⟨y, hy, hyc⟩ := elbowSlots_names (D.slots bb.1 bb.2) x hx c (namesClass_of_classAt hcq)
    obtain ⟨q', hq'⟩ := classAt_of_namesClass hyc
    exact decide_eq_true (hC.slots bb.1 bb.2 y hy q' c hq').1

theorem classBound_0 : classBoundB Tile.Construction.Select.Select.BF0o.data.elbow = true :=
  classBound_elbow_of_complete _ (Data.complete_of_completeB _ BF0o.data_complete)

/-- The odd leaf of side `1` is `BF0o.data` with its own machine tables
(`BF1o.data_eq`): the same shapes and class count. -/
theorem classBound_1 : classBoundB Tile.Construction.Select.Select.BF1o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF1o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

/-- The odd leaf of side `2` is `BF0o.data` with its own machine tables
(`BF2o.data_eq`): the same shapes and class count. -/
theorem classBound_2 : classBoundB Tile.Construction.Select.Select.BF2o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF2o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

/-- The odd leaf of side `3` is `BF0o.data` with its own machine tables
(`BF3o.data_eq`): the same shapes and class count. -/
theorem classBound_3 : classBoundB Tile.Construction.Select.Select.BF3o.data.elbow = true :=
  (classBound_elbow_congr
    ((congrArg Data.slots Tile.Construction.Select.Select.BF3o.data_eq).trans
      (Data.withTable_slots _ _ _)) rfl).trans
    classBound_0

theorem complete_elbow_0 : Tile.Construction.Select.Select.BF0o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF0o.data_complete) classBound_0

theorem complete_elbow_1 : Tile.Construction.Select.Select.BF1o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF1o.data_complete) classBound_1

theorem complete_elbow_2 : Tile.Construction.Select.Select.BF2o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF2o.data_complete) classBound_2

theorem complete_elbow_3 : Tile.Construction.Select.Select.BF3o.data.elbow.Complete :=
  complete_elbow _ (Data.complete_of_completeB _ BF3o.data_complete) classBound_3

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

theorem cbp_data (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbp d = Tile.Construction.Passes.Cbp.Elbow.cbpFamily
        (evenData d) (oddData d) := by
  fin_cases d <;> rfl

end Tile.Construction.Family.Select



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem tbl_ok : injTbl.length = 288 ∧ evenTemplates.size = 288 ∧
    allIdx (fun i E => decide (evenTemplates[i]? = some (E.ar, E.km, E.tmpl))) 0 injTbl = true := by
  decide +kernel

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Cbp.FupFace
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.FNs (HU)

/-- A complete data's stock presents only classes below `nClasses`. -/
theorem class_lt (D : Data) (hC : D.Complete) (v : PTile) (hv : v ∈ D.stock)
    (q : Direction 3) (L : Label) (h : v q = some L) : L.1 < D.nClasses := by
  rcases (D.mem_stock v).mp hv with ⟨r, -, x, hx, rfl⟩ | hext
  · rw [Data.tile_apply] at h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (hC.slots r.b r.bp x hx q f.1 (by simp [Kind.classAt, hf])).1
  · exact (hC.extras v hext q L h).1

theorem even_complete (d : Fin 4) : (Tile.Construction.Family.Select.evenData d).Complete := by
  fin_cases d
  · exact Data.complete_of_completeB _ BF.data_complete
  · exact Data.complete_of_completeB _ BF1e.data_complete
  · exact Data.complete_of_completeB _ BF2e.data_complete
  · exact Data.complete_of_completeB _ BF3e.data_complete

theorem odd_complete (d : Fin 4) : (Tile.Construction.Family.Select.oddData d).elbow.Complete := by
  fin_cases d
  · exact Tile.Construction.Passes.Cbp.Elbow.complete_elbow_0
  · exact Tile.Construction.Passes.Cbp.Elbow.complete_elbow_1
  · exact Tile.Construction.Passes.Cbp.Elbow.complete_elbow_2
  · exact Tile.Construction.Passes.Cbp.Elbow.complete_elbow_3

theorem even_nClasses (d : Fin 4) : (Tile.Construction.Family.Select.evenData d).nClasses =
    288 := by
  fin_cases d <;> rfl

theorem odd_nClasses (d : Fin 4) : (Tile.Construction.Family.Select.oddData d).elbow.nClasses =
    310 := by
  fin_cases d <;> rfl

theorem evenTemplates_size : evenTemplates.size = 288 :=
    Tile.Construction.Select.SpellInj.tbl_ok.2.1

theorem oddTemplates_size : oddTemplates.size = 310 := by
  rw [Tile.Construction.Family.SelectSpelling.oddTemplates, List.size_toArray,
    ← Tile.Checker.IndexTree.T.size_eq_length _ (Tile.Checker.LocatedTree.render_wf _ _),
    Tile.Checker.LocatedTree.render_size]

/-- **Every station label of side `d` has an existing class template of its parity.** -/
theorem station_class_lt_proof (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l) :
    l.2.1 < (if l.1 then oddTemplates else evenTemplates).size := by
  have hm := Tile.Construction.Family.Family.gen_mem_stock
      (Tile.Construction.Passes.Cbp.Elbow.cbp d) i
  generalize (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i = w at hm h
  rw [Tile.Construction.Family.Select.cbp_data, Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
      at hm
  rcases Finset.mem_union.mp hm with hm | hm
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hm
    rw [← hve, GlueLift.liftTile_apply] at h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
    have := class_lt _ (even_complete d) v hv e L hL
    rw [even_nClasses] at this
    simpa [evenTemplates_size] using this
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hm
    rw [← hve, GlueLift.liftTile_apply] at h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
    have := class_lt _ (odd_complete d) v hv e L hL
    rw [odd_nClasses] at this
    simpa [oddTemplates_size] using this

open Tile.Construction.Seed.RootedNative (Pre)

end Tile.Construction.Passes.Cbp.FupFace



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.FupFace in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.Select in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.FNs (HU) in
theorem solution :
    ∀ (d : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp d).Index)
    (e : Direction 3)
    (l : Bool × Label) (h : (Tile.Construction.Passes.Cbp.Elbow.cbp d).gen i e = some l),
    l.2.1 < (if l.1 then oddTemplates else evenTemplates).size :=
  @Tile.Construction.Passes.Cbp.FupFace.station_class_lt_proof
end
