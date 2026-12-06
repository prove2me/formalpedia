-- Prove2me | solution 1 for Tile.Construction.Passes.Out.OutgoingEnvelope.o_envelope
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:09:28.982703+00:00
-- url     : https://prove2.me/submissions/6fdd43bd-744b-4ee1-aeb8-df8c04fa8987

import Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Delay.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Word

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Transducer

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

/-- The station row fits inside half a block: `32L + 20 < H`. -/
theorem width_lt_half (n : ℕ) : 32 * Lz n + 20 < 17 * hz n + 170 := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Lz hz
  omega

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

theorem inCube_of_inStrip {H : ℤ} (hH : 124 ≤ H) {f : Fin 4} {w : Pt} (h : InStrip H f w) :
    InCube H w := by
  fin_cases f <;> simp only [InStrip, InCube] at h ⊢ <;> omega

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem half_ge' (n : ℕ) : 124 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have := half_ge n; omega

/-- **The strip certificate** (affine, pass index explicit, every `n`, all four
sides): a crossing-pass cell that leaves its sender's cube lies in the receiving
strip of the face it crosses. -/
theorem strip_of_outside (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side)) :
    InStrip (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side)) := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, InStrip, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

/-- Moving to the neighbour block in direction `f`. -/
theorem at_recv (n : ℕ) (b : Position 3) (f : Fin 4) (w : Pt) :
    at_ n b w = at_ n (b + vec (dirOf f)) (recv (Tile.Construction.Model.Scale.scaleR5 n) f w) := by
  funext k
  simp only [at_, scaleInt_eq, recv, Pi.add_apply]
  fin_cases k <;> simp [vec] <;> ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Chain.Footprint
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Footprint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

section Legs

variable (n : ℕ)

local notation "P" => Tile.Construction.Model.Scale.px (Lz n)

local notation "h" => hz n

local notation "R" => Rz n

local notation "L" => Lz n

local notation "Y" => yF n

local notation "D" => dlyLast n

end Legs

/-- `dlyLast` bounds: `17·D ≤ 32(L-1) + 16`. -/
theorem dlyLast_le (n : ℕ) : 17 * dlyLast n ≤ 32 * (Lz n - 1) + 16 := by
  unfold dlyLast; omega

end Tile.Construction.Chain.Footprint



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Native.RetentionNotch
section

set_option autoImplicit false

namespace Tile.Construction.Native.RetentionNotch

open Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- **Only TDN_12 reaches the notch** (affine, pass index explicit, every `n`, all
four sides, box templates).  A crossing cell outside its sender at receiver depth
at least 113 is a cell of the last TDN pass of chain 0, 1 or 3, at depth
`97 + u.y`, so `u.y ≥ 16`. -/
theorem notch_is_tdn12 (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ) (u : Pt)
    (hlo : (leg n s).lo ≤ i) (hhi : i ≤ (leg n s).hi)
    (hbox : -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧
      -8 ≤ u.2.2 ∧ u.2.2 ≤ 18)
    (hout : ¬ InCube (Tile.Construction.Model.Repr.halfScale n) (rot ((leg n s).place i u) side))
    (hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
      (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
          (rot ((leg n s).place i u) side))) :
    ((s = .c0tdn ∧ i = 11) ∨ (s = .c1tdn ∧ i = 8) ∨ (s = .c3tdn ∧ i = 2)) ∧
      depthOf (Tile.Construction.Model.Repr.halfScale n) (face side s)
        (recv (Tile.Construction.Model.Scale.scaleR5 n) (face side s)
            (rot ((leg n s).place i u) side)) =
          97 + u.2.1 ∧
      16 ≤ u.2.1 := by
  have hH := halfScale_eq n
  have hc := scale_eq n
  have hw := width_lt_half n
  have hh : (0 : ℤ) ≤ hz n := by unfold hz; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hbox
  rw [hH] at hout hd ⊢
  rw [hc] at hd ⊢
  fin_cases side <;> cases s <;>
    simp [face, faceIdx, depthOf, InCube, recv, dirOf, leg, Leg.place, rot, rot1,
      Tile.Construction.Model.Scale.px] at hlo hhi hout hd ⊢ <;>
    omega

end Tile.Construction.Native.RetentionNotch



end

-- source: Tile.Construction.Chain.DelayBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.DelayBox

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Inventory Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.Stage

open Tile.Construction.Passes.Delay.Word (passKey)

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

end Pieces

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `Tile.Construction.Chain.Footprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (lastPass w : ℤ) = Tile.Construction.Chain.Footprint.dlyLast n := by
  have h1 : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    have := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
    unfold Tile.Construction.Chain.RetentionHome.Lz at this
    omega
  rw [lastPass_eq, hn, Tile.Construction.Chain.Footprint.dlyLast,
      Tile.Construction.Chain.RetentionHome.Lz]
  omega

end Rounds

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Sched

end Tile.Construction.Chain.DelayBox



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

/-- **Sender side of the seam** (affine, every `n`): a transit cell of sender
`q` lies in the neighbour across some face `f` at receiver depth at most 122. -/
theorem transit_depth_le {n : ℕ} {tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n}
    {q p : Position 3}
    (h : Tile.Construction.Chain.RetentionHome.r5Transit n tpl q p) :
    ∃ f : Fin 4,
      blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q +
          Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          f) ∧
      Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (centred n (q + Tile.Construction.Chain.RetentionHome.vec
            (Tile.Construction.Chain.RetentionCommit.dirOf f)) p) ≤ 122 := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place i u)
          side) := by
    intro hin
    exact hne (by rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]; exact
                    Tile.Construction.Chain.RetentionCommit.blockIndex_at n q hin)
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  refine ⟨Tile.Construction.Chain.RetentionCommit.face side s, ?_, ?_⟩
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s),
      centred_at]
    have hy := (tpl.box s i u hu).2.2.2.1
    by_cases hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        side s)
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face side s)
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place
              i u) side))
    · obtain ⟨-, heq, -⟩ :=
        Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
            (tpl.box s i u hu) hout hd
      rw [heq]; omega
    · omega

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Chain.CrossSplit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.TemplatesAll (chainTemplates)

open Tile.Construction.Chain.RetentionHome (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)

open Tile.Construction.Chain.RetentionCommit (InCube place_eq_at blockIndex_at)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The site leg places pass `i` exactly as the crossing leg does. -/
theorem siteLeg_place (n : ℕ) (s : Site) (i : ℤ) (u : Pt) :
    (siteLeg n s).leg.place i u = (leg n s).place i u := by
  cases s <;> rfl

theorem chain0_split (n : ℕ) : ∀ l ∈ chain0 n, LegSplit n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (4 : ℤ) ≤ i
            · right
              refine ⟨Site.c0tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain1_split (n : ℕ) : ∀ l ∈ chain1 n, LegSplit n l := by
  simp only [chain1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (1 : ℤ) ≤ i
            · right
              refine ⟨Site.c1tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

theorem chain3_split (n : ℕ) : ∀ l ∈ chain3 n, LegSplit n l := by
  simp only [chain3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            obtain ⟨x, y, z⟩ := u
            simp only [kindBox, stdBox, dlyBox] at hu
            left
            rw [hH]
            fin_cases side <;>
              simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                  at hlo hhi ⊢ <;>
              omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (hz n + 14) ≤ i
            · right
              refine ⟨Site.c3stage4, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3stage5, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))
  · ((
        (
            intro side i u hlo hhi hu
            obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params n
            have hD := dlyLast_le n
            by_cases hc : (0 : ℤ) ≤ i
            · right
              refine ⟨Site.c3tdn, rfl, ?_, ?_⟩ <;> simp [leg] at hhi ⊢ <;> omega
            · obtain ⟨x, y, z⟩ := u
              simp only [kindBox, stdBox, dlyBox] at hu
              left
              rw [hH]
              fin_cases side <;>
                simp [Leg.place, rot, rot1, InCube, T1, T31, T32, T33, yF, Tile.Construction.Model.Scale.px]
                    at hlo hhi ⊢ <;>
                omega)))

/-- **Every own-chain pass stays home or is a crossing-site pass** (every `n`, side,
leg, pass, template cell in the leg's box). -/
theorem chain_split (n : ℕ) (side : Fin 4) {l : ChainLeg} (hl : l ∈ chainLegs n)
    {i : ℤ} (hlo : l.leg.lo ≤ i) (hhi : i ≤ l.leg.hi) {u : Pt} (hu : kindBox n l.kind u) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi := by
  simp only [chainLegs, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact chain0_split n l hl side i u hlo hhi hu
  · exact chain1_split n l hl side i u hlo hhi hu
  · exact chain3_split n l hl side i u hlo hhi hu

end Tile.Construction.Chain.CrossSplit

open Tile.Construction.Chain.CrossSplit in
#print axioms passTemplates

open Tile.Construction.Chain.CrossSplit in
#print axioms chain_split



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

/-- A quarter turn keeps a centred point with `|x|, |y| < H` and `-H < z < H` in the cube. -/
theorem inCube_rot (H : ℤ) (w : Pt) (s : ℕ) (hx : -H < w.1 ∧ w.1 < H)
    (hy : -H < w.2.1 ∧ w.2.1 < H) (hz : -H ≤ w.2.2 ∧ w.2.2 < H) :
    InCube H (Tile.Construction.Model.Scale.rot w s) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  unfold Tile.Construction.Model.Scale.rot InCube
  rcases h with h | h | h | h <;> rw [h] <;> simp [Tile.Construction.Model.Scale.rot1]
                                              at hx hy hz ⊢ <;> omega

/-- **DelayCube, the placement half**: every point of the repaired box at an admissible
generation of a DELAY leg lies in the sender cube. -/
theorem delay_leg_cube (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Leg} (hℓ : ℓ ∈ delayLegs n)
    {g : ℤ} (hg0 : 0 ≤ g) (hg : 17 * g ≤ 32 * Lz n - 16) {u : Pt} (hu : dlyBoxR n u) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (place n b s (ℓ.place g u)) = b := by
  rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, hsc, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x, y, z⟩ := u
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  simp only at h1 h2 h3 h4 h5 h6
  simp only [delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  apply inCube_rot <;> rw [hH] <;>
    rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Model.Scale.px, Tile.Construction.Chain.Footprint.T31,
      Tile.Construction.Chain.Footprint.T32] <;> omega

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem chainOf_length (n : ℕ) (bay : Fin 3) : (chainOf n bay).length = len bay := by
  fin_cases bay <;> rfl

theorem chainLegAt_mem (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainLegs n := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  have hm : chainLegAt n bay idx ∈ chainOf n bay := by
    unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'
  fin_cases bay <;> simp only [chainLegs, List.mem_append] <;> simp only [chainOf] at hm <;> tauto

theorem legAt_lo (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) : (legAt n bay idx).lo =
    0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *)))

theorem kind_std (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (chainLegAt n bay idx).kind = .std := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> first | rfl | exact absurd rfl (hd _)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

/-- **The envelope of one standard-leg pass cell**: in the sender cube, or a transit cell across
a horizontal face at depth `≤ 122` (`chain_split`, `transit_depth_le` with `boxTpl`). -/
theorem env_std (n : ℕ) (B : Position 2) (s : ℕ) {l : Tile.Construction.Chain.Footprint.ChainLeg}
    (hl : l ∈ Tile.Construction.Chain.Footprint.chainLegs n) (hk : l.kind = .std) {i : ℤ}
        (hlo : l.leg.lo ≤ i)
    (hhi : i ≤ l.leg.hi) {u : Tile.Construction.Model.Scale.Pt}
        (hu : Tile.Construction.Chain.Footprint.stdBox n u) :
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt n B True
      (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) := by
  by_cases hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
      (Tile.Construction.Chain.RetentionHome.place n
          (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) =
      Tile.Construction.Encoding.GridLayout.slice.embed B
  · exact Or.inl hb
  right
  refine ⟨trivial, ?_⟩
  have hsd : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases Tile.Construction.Chain.CrossSplit.chain_split n ⟨s % 4, hsd⟩ hl hlo hhi
      (by rw [hk]; exact hu) with
    hin | ⟨s', hs', h1, h2⟩
  · exfalso; apply hb
    rw [place_mod, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  · have ht : Tile.Construction.Chain.RetentionHome.r5Transit n (boxTpl n)
      (Tile.Construction.Encoding.GridLayout.slice.embed B)
        (Tile.Construction.Chain.RetentionHome.place n
            (Tile.Construction.Encoding.GridLayout.slice.embed B) s (l.leg.place i u)) := by
      refine ⟨⟨⟨s % 4, hsd⟩, s', i, h1, h2, u, hu, ?_⟩, hb⟩
      rw [← hs', Tile.Construction.Chain.CrossSplit.siteLeg_place, place_mod]
    obtain ⟨f, hf1, hf2⟩ := Tile.Construction.Model.ServiceModel.transit_depth_le ht
    exact ⟨f, hf1, by rw [hf1]; exact hf2⟩

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

/-- **The outgoing envelope** (consumer 4, `OutgoingFromDispatch.outgoing_envelope`): every
outgoing occurrence satisfying `O` lies in its owner's cube or crosses into a horizontal
neighbour at depth `≤ 122`. -/
theorem o_envelope_proof {x : Occurrence} (h : O code hcode hseed x) :
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length x.owner True
        x.position := by
  obtain ⟨ρ, bay, -, -, s, -, idx, i, hidx, hsend, hlen, -, hcl⟩ := h
  have howner : x.owner = ρ.word.sender := hsend
  rw [howner]
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  -- the non-DELAY legs
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤
          (legAt code.tiles.length bay idx).hi →
      Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length ρ.word.sender True
          x.position := by
    intro hd hfr hhi
    have hk : ∀ run, x.source.context.kind ≠ .delay run := by
      intro run hrun
      have hcl' := hcl
      cases hseg : segAt bay idx with
      | dly j => exact hd j hseg
      | out => rw [hseg] at hcl'; rw [hcl'.2.2.1] at hrun; cases hrun
      | lift =>
          rw [hseg] at hcl'
          rcases hcl'.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
            rw [hp] at hrun <;> cases hrun
      | trv j => rw [hseg] at hcl'; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdm j => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdn => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
    have hbox := std_piece_box x.source hk hL1 x.frame.turn hm
    rw [hlen] at hbox
    rw [hpos, hfr]
    unfold fr
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
    refine env_std code.tiles.length ρ.word.sender s
      (Tile.Construction.Passes.Out.OutgoingLegs.chainLegAt_mem code.tiles.length bay hidx)
      (Tile.Construction.Passes.Out.OutgoingLegs.kind_std code.tiles.length bay hidx hd) ?_ hhi hbox
    show (legAt code.tiles.length bay idx).lo ≤ _
    rw [Tile.Construction.Passes.Out.OutgoingLegs.legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
      rw [hseg] at hcl
      obtain ⟨hfr, hc3⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg code.tiles.length bay
          hidx hseg
      refine hstd (not_dly_lift hseg) hfr ?_
      rw [hhi]
      rcases hc3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hiV, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hiV)
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hi3, -⟩ := hcl
      obtain ⟨hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg code.tiles.length bay
          hidx hseg
      exact hstd (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨hfr, hoff, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg code.tiles.length bay
          hidx hseg
      refine hstd (fun j h => by rw [hseg] at h; cases h) hfr ?_
      rw [hhi]; omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, hF, hg, -, hw, hG⟩ := hcl
      obtain ⟨-, hdz, hmem⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg code.tiles.length
          bay hidx hseg
      have hk : x.source.context.kind = .delay run := by rw [hctx]
      have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hlen, hctx]
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hrl]; exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
      have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
          (by rw [hrl]; have := two_le_L code.tiles.length; omega)
        x.frame.turn hm
      rw [hrl] at hbox
      have hF0 : run.entryFrame = legFrame code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
              (legAt code.tiles.length bay idx) 0 := by
        rw [hF]; unfold fr; simp
      have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run
          hF0 hdz
      have hGd : (run.generation : ℤ) ≤ Tile.Construction.Chain.Footprint.dlyLast
          code.tiles.length := by
        have := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
            code.tiles.length holen
        have hG' : (run.generation : ℤ) ≤ (Tile.Construction.Passes.Delay.Generation.lastGeneration
            run.original.bits : ℤ) := by
          exact_mod_cast hG
        exact hG'.trans (le_of_eq this)
      left
      rw [hpos, hfr, hframe, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
      apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
          (Nat.cast_nonneg _)
      · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
        have : (2 : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
          unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast two_le_L code.tiles.length
        omega
      · exact hbox

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget) in
open Tile.Construction.Select.SiteIndex (bits) in
open Tile.Construction.Select.Select (Framed) in
open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff) in
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame) in
open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB) in
open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot) in
open Tile.Construction.Travel.RouteOK (modeAt) in
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {x : Occurrence} (h : O code hcode hseed x),
    Tile.Construction.Invariant.RootOwnership.EnvelopeAt code.tiles.length x.owner True
        x.position :=
  @Tile.Construction.Passes.Out.OutgoingEnvelope.o_envelope_proof
end
