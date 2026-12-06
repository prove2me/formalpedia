-- Prove2me | solution 1 for Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:21:47.040082+00:00
-- url     : https://prove2.me/submissions/32386cf7-12fa-435f-8c61-5e865d31413c

import Definitions.hex_55.hex_40.Def_Tile_Construction_Passes_Out_PrefixEffect
import Definitions.hex_43.hex_fe.Def_Tile_Construction_Select_BF3eOut_part2
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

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

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

theorem getD_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- The option rows of the machine table (the `BF` table). -/
theorem data_optLen : data.optTable.length = 2 * data.n := by
  change BF.optTable.length = 2 * 2904
  exact BF.data_optLen

/-- The record tree of the BF0o table lists its states (`Tile.Construction.Select.Fast`). -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3o.keyTable = BF0o.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF0o.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF0o.data_optLen

/-- The record tree of the BF3o table lists its states (`Tile.Construction.Select.Fast`):
the `BF0o` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF0o.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF0o.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF0o.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Select.OutTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- **At most two digits make an admissible OUT run.** -/
theorem admRun_out (d : Fin 4) : ∀ (w : List Sym) (g : ℕ × OState),
    g.1 + w.countP isD ≤ 2 → AdmRun (outStepN d) outAdm g w
  | [], _, _ => trivial
  | s :: w, g, h => by
      simp only [List.countP_cons] at h
      cases s with
      | D x =>
          simp only [isD, if_true] at h
          exact ⟨by simp [outAdm]; omega, admRun_out d w _ (by simp [outStepN, isD]; omega)⟩
      | E => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩
      | _ => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩

theorem isD_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).countP isD = 0
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      simp only [cbSyms, List.countP_cons, List.countP_append, isD_cbSyms ss (i + 1) cs]
      simp [isD, List.countP_map, Function.comp_def]

theorem isD_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ), (recsFrom c mk r k).countP isD = 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons,
          isD_recsFrom c mk k (r + 1)]
      have : (segsOf c mk.live mk.em mk.t r).countP isD = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, isD]
      simp [this, isD]

/-- **A carried word has exactly two digits.** -/
theorem countP_isD_render (c : Content) (mk : Marks) : (rowF c mk).countP isD = 2 := by
  simp only [rowF, preSyms, List.countP_append, List.countP_cons, isD_cbSyms, isD_recsFrom,
    List.countP_nil]
  simp [isD, List.countP_map, Function.comp_def]

/-- **Every carried word is an admissible OUT run.** -/
theorem admRun_rowF_out (d : Fin 4) (c : Content) (mk : Marks) :
    AdmRun (outStepN d) outAdm oq0N (rowF c mk) :=
  admRun_out d _ _ (by rw [countP_isD_render]; rfl)

/-- Every symbol of a carried word without `S*` is in the OUT alphabet. -/
theorem rowF_out (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ outAlphabet := by
  apply rowF_mem outAlphabet c mk hs
  · intro x; cases x <;> simp [outAlphabet]
  · intro x hx; simp [outAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [outAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [outAlphabet]
    | flag m e t => simp [outAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

namespace BFOutTable

variable (T : BFOutTable)

end BFOutTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem detRow_spec {mask : Nat} {row : List (Bool × Nat)} (h : detRow mask row = true) :
    ∃ o, row = [o] ∧ mask.testBit o.2 = true := by
  rcases row with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · simp [detRow] at h
  · exact ⟨o, rfl, h⟩
  · simp [detRow] at h

theorem detFrom_sound (mask n : Nat) :
    ∀ (ks : List Nat) (rows : List (List (Bool × Nat))) (i : Nat),
      detFrom mask n i ks rows = true → ∀ j, mask.testBit (i + j) = true → 4 ≤ ks.getD j 0 →
        i + j < n ∧ ∀ b : Bool, ∃ o, rows.getD (2 * j + b.toNat) [] = [o] ∧
          mask.testBit o.2 = true
  | [], _, _, _, j, _, hk => by simp at hk
  | k :: ks, rows, i, h, j, hm, hk => by
    simp only [detFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hm
      simp only [List.getD_cons_zero] at hk
      rcases h0 with (hn | hn) | ⟨⟨hi, hr0⟩, hr1⟩
      · rw [hm] at hn; cases hn
      · omega
      · refine ⟨by omega, fun b => ?_⟩
        cases b
        · simpa using detRow_spec hr0
        · simpa using detRow_spec hr1
    | succ j =>
      simp only [List.getD_cons_succ] at hk
      obtain ⟨hlt, hb⟩ := detFrom_sound mask n ks (rows.drop 2) (i + 1) hrest j
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hm) hk
      refine ⟨by omega, fun b => ?_⟩
      obtain ⟨o, ho, hmo⟩ := hb b
      refine ⟨o, ?_, hmo⟩
      rw [Tile.Construction.Select.ReachTable.getD_drop_two] at ho
      rw [show 2 * (j + 1) + b.toNat = 2 * j + b.toNat + 2 by omega]
      exact ho

theorem det_sound {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) :
    s < D.n ∧ ∀ b : Bool, ∃ o, D.opts s b = [o] ∧ mask.testBit o.2 = true := by
  have hk' : 4 ≤ D.keyTable.getD s 0 := hk
  obtain ⟨hn, hb⟩ := detFrom_sound mask D.n D.keyTable D.optTable 0 h s
    (by simpa using hm) hk'
  exact ⟨by simpa using hn, fun b => by simpa [Data.opts] using hb b⟩

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

theorem path_scan {D : Data} {mask : Nat} (h : detCheck D mask = true) {s t : Nat}
    {input out : List Bool} (p : OutputPath D s input out t) :
    mask.testBit s = true → D.tableScan s (lift input) = (t, out) ∧ mask.testBit t = true := by
  induction p with
  | nil s => exact fun hm => ⟨rfl, hm⟩
  | cons s b bs out t r hr hs hb hk _ ih =>
    intro hm
    obtain ⟨-, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hro : (r.bp, r.t) = o := by
      have hmem := ((D.mem_rows r).mp hr).2
      rw [hs, hb, ho] at hmem
      simpa using hmem
    have hmt : mask.testBit r.t = true := by rw [← hro] at hmo; exact hmo
    obtain ⟨hscan, hmT⟩ := ih hmt
    refine ⟨?_, hmT⟩
    simp only [lift_cons, Data.tableScan, pick_of_single ho, ← hro, hscan]

theorem row_det {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) {r : Row} (hr : r ∈ D.rows)
    (hs : r.s = s) : (r.bp, r.t) = D.pick s r.b false := by
  obtain ⟨-, hdet⟩ := det_sound h hm hk
  obtain ⟨o, ho, -⟩ := hdet r.b
  have hmem := ((D.mem_rows r).mp hr).2
  rw [hs, ho] at hmem
  rw [pick_of_single ho]
  simpa using hmem

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

theorem path_of_active {D : Data} {mask : Nat} (h : detCheck D mask = true) :
    ∀ (input : List Bool) (s : Nat), mask.testBit s = true → ActiveRun D s input →
      OutputPath D s input (D.tableScan s (lift input)).2 (D.tableScan s (lift input)).1
  | [], s, _, _ => .nil s
  | b :: bs, s, hm, ⟨hk, hrest⟩ => by
    obtain ⟨hn, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hp := pick_of_single ho
    rw [hp] at hrest
    have hr : (⟨s, b, o.1, o.2⟩ : Row) ∈ D.rows :=
      (D.mem_rows _).mpr ⟨hn, by rw [ho]; exact List.mem_singleton_self _⟩
    have tail := path_of_active h bs o.2 hmo hrest
    simp only [lift_cons, Data.tableScan, hp]
    exact .cons s b bs _ _ ⟨s, b, o.1, o.2⟩ hr rfl rfl hk tail

theorem actRunT_sound (D : Data) (hT : TreeOK D) :
    ∀ (l : List Bool) (s : Nat), actRunT (recTree D) s l = true → ActiveRun D s l
  | [], _, _ => trivial
  | b :: bs, s, h => by
    simp only [actRunT, Bool.and_eq_true, decide_eq_true_eq, keyT_eq D hT, optsT_eq D hT] at h
    refine ⟨h.1, ?_⟩
    rw [pick_false]
    exact actRunT_sound D hT bs _ h.2

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

theorem active_scan (D : Data) (hT : TreeOK D) {ct : List (σ × ℕ)}
    (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : activeScanB adm alpha (recTree D) ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c → ActiveRun D c (w.flatMap encF) := by
  intro w
  induction w with
  | nil => intro _ _ _ _ _; trivial
  | cons s w ih =>
    intro q c hw hadm hc
    have hs : s ∈ alpha := hw s (List.mem_cons_self ..)
    obtain ⟨c1, hc1, hsc⟩ := D.scanCheck_sound step adm alpha h1 hc hs hadm.1
    have hx := List.all_eq_true.mp (List.all_eq_true.mp h2 _ (mem_of_lookupCode hc)) s hs
    simp only [hadm.1, Bool.not_true, Bool.false_or] at hx
    have hhead := actRunT_sound D hT _ _ hx
    have hlast : (D.tableScan c (lift (encF s))).1 = c1 := by
      have : lift (encF s) = symBitsF s := rfl
      rw [this, hsc]
    rw [List.flatMap_cons, activeRun_append, hlast]
    exact ⟨hhead, ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1⟩

end Generic

theorem outPrefixEffect_sound (B : BFOutTable) (hT : TreeOK B.base.data)
    (h : outCheck (recTree B.base.data) B = true) : OutPrefixEffectFact B := by
  unfold outCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hdet, hseed⟩, hkey⟩, hact⟩, hend⟩ := h
  rw [keyT_eq _ hT] at hkey
  set D := B.base.data with hD
  refine ⟨fun input out t p => (path_scan hdet p hseed).1, ?_, ?_, ?_⟩
  · intro input out t p hk r hr hs
    exact row_det hdet (path_scan hdet p hseed).2 hk hr hs
  · intro c hc mk hs
    have hh := B.out_header
    unfold Data.headerScanCheckB at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨-, hc0⟩ := hh
    obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
    have halpha := rowF_out c mk hs
    have hadm := admRun_gstep (outStepN B.side) outAdm (rowF c mk) ph0 oq0N hph
      (admRun_rowF_out B.side c mk)
    have hbody := active_scan (gstep (outStepN B.side)) (admG outAdm) outAlphabet D hT
      B.out_scan hact (rowF c mk) (ph0, oq0N) _ halpha hadm hc0
    obtain ⟨cf, hcf, hscan⟩ := D.table_scan (gstep (outStepN B.side)) (admG outAdm) outAlphabet
      B.out_scan (rowF c mk) (ph0, oq0N) _ halpha hadm hc0
    rw [scan_gstep, hfin] at hcf
    have hx := List.all_eq_true.mp hend _ (mem_of_lookupCode hcf)
    simp only [finPh, decide_true, Bool.not_true, Bool.false_or] at hx
    have hE := actRunT_sound D hT _ _ hx
    refine ⟨hkey, ?_⟩
    rw [render_eq_rowF, List.flatMap_append, activeRun_append]
    refine ⟨hbody, ?_⟩
    have hlast : (D.tableScan (D.pick B.outStart true false).2
        (lift ((rowF c mk).flatMap encF))).1 = cf := by
      rw [← bitsF_eq_lift, hscan]
    rw [hlast]
    simpa using hE
  · intro input hact'
    exact path_of_active hdet input B.outStart hseed hact'

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Passes.Out.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffectBF

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree TreeOK)

theorem treeOK_BF3o : TreeOK BF3o.data := BF3o.treeOK

/-- `outCheck` reads only `n`, the machine tables, the OUT start and the OUT codes. -/
theorem outCheck_congr {B B' : BFOutTable} (hn : B.base.data.n = B'.base.data.n)
    (hk : B.base.data.keyTable = B'.base.data.keyTable)
    (ho : B.base.data.optTable = B'.base.data.optTable) (hs : B.outStart = B'.outStart)
    (hc : B.outCode = B'.outCode) :
    outCheck (recTree B.base.data) B = outCheck (recTree B'.base.data) B' := by
  unfold outCheck detCheck recTree
  rw [hn, hk, ho, hs, hc]

theorem check_3e : outCheck (recTree BF3e.data) BF3e.outTable = true := by decide +kernel

/-- The parity-`o` table of side `3` has the machine table, OUT start and OUT codes of `BF3e`. -/
theorem check_3o : outCheck (recTree BF3o.data) BF3o.outTable = true :=
  (outCheck_congr (B := BF3o.outTable) (B' := BF3e.outTable) rfl rfl rfl rfl rfl).trans check_3e

theorem fact_3o_proof : OutPrefixEffectFact BF3o.outTable :=
  outPrefixEffect_sound _ treeOK_BF3o check_3o

end Tile.Construction.Passes.Out.PrefixEffectBF



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.PrefixEffectBF in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.PrefixEffect in
open Tile.Construction.Select.TraceTable (recTree TreeOK) in
theorem solution :
    OutPrefixEffectFact BF3o.outTable :=
  @Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o_proof
end
