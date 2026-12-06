-- Prove2me | solution 1 for Tile.Construction.Seed.Intake.q6_seed
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:16:35.213175+00:00
-- url     : https://prove2.me/submissions/3b813b47-d266-48df-8b72-568c16f337f5

import Definitions.hex_b0.hex_c7.Def_Tile_Construction_Prefix_ReaderTableData
import Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
import Definitions.hex_ae.hex_16.Def_Tile_Construction_Intake_ReceiverCube_grp
import Theorems.hex_e7.hex_38.Thm_Tile_Construction_Seed_Intake_lane_seed
import Theorems.hex_73.hex_a5.Thm_Tile_Construction_Seed_Intake_q6_geom

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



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

-- source: Tile.Construction.Seed.LaneVacant
section

set_option autoImplicit false

namespace Tile.Construction.Seed.LaneVacant

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Model.Witness

open Tile.Construction.Intake.Lane

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Checker.SegmentBoxes (inBoxB)

variable {SL : Type} [DecidableEq SL]

/-- A station geometry's kind is indexed by its bit, so its ordinal is among that bit's
geometries (seven kinds, no reader state inspected). -/
theorem kind_ordinal_mem {b : Bool} (g : Tile.Checker.ReaderStock.GeometryKind b) :
    g.ordinal ∈ oddBitGeoms b := by
  cases g <;> decide

theorem odd_geoOf_bit (s : Tile.Construction.Prefix.Q6serGen.QState) (b : Bool) :
    Tile.Construction.Prefix.Q6serTable.oddTable.geoOf s b ∈ oddBitGeoms b :=
  kind_ordinal_mem (Tile.Construction.Prefix.Q6serGen.reader s b).geometry

theorem odd_colOK : colOK Tile.Construction.Prefix.Q6serTable.oddTable.geom oddBitGeoms = true := by
  decide +kernel

theorem colOK_pair {geom : ℕ → List (Position 3)} {bitGeoms : Bool → List ℕ}
    (hok : colOK geom bitGeoms = true) {b : Bool} {g : ℕ} (hg : g ∈ bitGeoms b)
    {p : Position 3} (hp : p ∈ geom g) (b' f : Bool) {ρ : ℤ × ℤ × ℤ} (hρ : ρ ∈ resCol b' f) :
    pairOK b p b' f ρ = true := by
  unfold colOK at hok
  simp only [List.all_eq_true, Bool.and_eq_true] at hok
  exact (hok b (by cases b <;> simp) g hg p hp).1 b' (by cases b' <;> simp) f
    (by cases f <;> simp) ρ hρ

theorem colOK_end {geom : ℕ → List (Position 3)} {bitGeoms : Bool → List ℕ}
    (hok : colOK geom bitGeoms = true) {b : Bool} {g : ℕ} (hg : g ∈ bitGeoms b)
    {p : Position 3} (hp : p ∈ geom g) {ρ : ℤ × ℤ × ℤ} (hρ : ρ ∈ resEnd) :
    endOK p ρ = true := by
  unfold colOK at hok
  simp only [List.all_eq_true, Bool.and_eq_true] at hok
  exact (hok b (by cases b <;> simp) g hg p hp).2 ρ hρ

theorem pairOK_imp {b : Bool} {p : Position 3} {b' f : Bool} {ρ : ℤ × ℤ × ℤ} {d : ℤ}
    (h : pairOK b p b' f ρ = true) (h1 : p 1 + 114 = ρ.2.1) (h2 : p 2 = ρ.2.2)
    (h3 : p 0 - ρ.1 = 32 * d) : (d = 0 ∧ b' ≠ b) ∨ (f = true ∧ 0 < d) := by
  unfold pairOK at h
  rw [h3, h1, h2] at h
  simp at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩

theorem endOK_imp {p : Position 3} {ρ : ℤ × ℤ × ℤ} {d : ℤ}
    (h : endOK p ρ = true) (h1 : p 1 + 114 = ρ.2.1) (h2 : p 2 = ρ.2.2)
    (h3 : p 0 - ρ.1 = 32 * d) : d ≤ 0 := by
  unfold endOK at h
  rw [h3, h1, h2] at h
  simp at h
  omega

end Tile.Construction.Seed.LaneVacant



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

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Seed.Intake
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **A Q6 cell of column `j` on the delivered word `w` is no residue cell of `w`**
(`Tile.Construction.Seed.LaneVacant.odd_colOK`: equal columns carry one bit, column `0` is left of
every station, and no station meets the end residue). -/
theorem q6_not_resCell {d0 d1 mark : Bool} {cc : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ¬ResCell word (m.1 0 + 32 * j) (m.1 1 + 114) (m.1 2) := by
  obtain ⟨S, hp⟩ := q6_geom word hword hfs j hj hm
  have hg := Tile.Construction.Seed.LaneVacant.odd_geoOf_bit S (word.get ⟨j,hj⟩)
  rintro (⟨j', hj', hmem⟩ | hend)
  · have h := Tile.Construction.Seed.LaneVacant.pairOK_imp (d := (j' : ℤ) - j)
      (Tile.Construction.Seed.LaneVacant.colOK_pair Tile.Construction.Seed.LaneVacant.odd_colOK hg
          hp word[j']
        (decide (j' = 0)) hmem) rfl rfl (by simp only; ring)
    rcases h with ⟨hji, hbit⟩ | ⟨hj0, hpos⟩
    · have hjj : j' = j := by omega
      subst hjj
      exact hbit (by rw [List.get_eq_getElem])
    · simp only [decide_eq_true_eq] at hj0
      omega
  · have h := Tile.Construction.Seed.LaneVacant.endOK_imp (d := (word.length : ℤ) - j)
      (Tile.Construction.Seed.LaneVacant.colOK_end Tile.Construction.Seed.LaneVacant.odd_colOK hg hp
          hend) rfl rfl
      (by simp only; ring)
    omega

theorem n_facts (n : ℕ) :
    (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz; omega

theorem q6_seed_proof (c : ReceiverContext code) (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (hword : Fed code hcode hseed c → c.original.bits = fedWord code hcode hseed c)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.q6 column index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.q6Moves column).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.q6Moves column, m = (c.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := Tile.Construction.Intake.ReceiverCube.q6Piece_bounds
      c.original.bits
    c.word_eq c.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords
      c.original.bits.length column.val
    column.isLt mv.1
  have hlen : c.original.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [c.word_eq, ← Tile.Construction.Intake.ReceiverCube.receiverC_eq]
    exact c.fields.full_length
  have hcol := column.isLt
  have hCL := n_facts code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  show (simulator code hcode hseed).seed (c.place (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver c.original.bits.length
      column.val) mv.1)) = none
  apply lane_seed c hb
  · rw [c0]; omega
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c1]; omega
  · rw [c2]; omega
  · rw [c2]; omega
  · intro hf _
    rw [c0, c1, c2, ← hword hf]
    exact q6_not_resCell c.original.bits c.word_eq c.fields.fields_length column.val
      column.isLt hmv

end

end Tile.Construction.Seed.Intake



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Seed in
open Tile.Construction.Seed.Intake in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep) in
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf) in
open Tile.Construction.Chain.RetentionHome (Lz hz) in
open Tile.Construction.Seed.LaneVacant (ResCell) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (c : ReceiverContext code) (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (hword : Fed code hcode hseed c → c.original.bits = fedWord code hcode hseed c)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.q6 column index)).1 = none :=
  @Tile.Construction.Seed.Intake.q6_seed_proof
end
