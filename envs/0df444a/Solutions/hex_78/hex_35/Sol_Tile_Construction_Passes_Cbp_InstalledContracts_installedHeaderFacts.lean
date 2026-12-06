-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:39:06.693825+00:00
-- url     : https://prove2.me/submissions/09279a9f-b7b5-4982-8dfd-3cfdf6b80ca9

import Definitions.hex_a1.hex_ee.Def_Tile_Construction_Passes_Cbp_HeaderTargets
import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Cbp.HeaderTargets
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.HeaderTargets

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

theorem targetsAboveHeaders_sound (D : Data) (check : targetsAboveHeaders D.optTable = true)
    (state : Nat) (read : Bool) (option : Bool × Nat) (member : option ∈ D.opts state read) :
    4 ≤ option.2 := by
  unfold Data.opts at member
  rw [List.getD_eq_getElem?_getD] at member
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at member
  | some row =>
    simp only [h,Option.getD_some] at member
    have hrow : row ∈ D.optTable := List.mem_iff_getElem?.mpr ⟨_,h⟩
    have hall := List.all_eq_true.mp check row hrow
    exact of_decide_eq_true (List.all_eq_true.mp hall option member)

/-- The linear check on all eight installed tables. -/
theorem installed_check (side : Fin 4) (odd : Bool) :
    targetsAboveHeaders (cbpData side odd).optTable = true := by
  fin_cases side <;> cases odd <;> decide +kernel

/-- **No installed edge targets a header index.** -/
theorem edge_target (side : Fin 4) (odd : Bool) {state next : Nat} {read written : Bool}
    (edge : InstalledCbp.Edge side odd state read written next) : 4 ≤ next :=
  targetsAboveHeaders_sound (cbpData side odd) (installed_check side odd) state read
    (written,next) edge

/-- A nonempty installed path ends above the header indices. -/
theorem path_target (side : Fin 4) (odd : Bool) {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) (nonempty : input ≠ []) :
    4 ≤ finish := by
  induction path with
  | nil => exact absurd rfl nonempty
  | @cons state next finish read written input output edge tail ih =>
    by_cases h : input = []
    · subst h
      cases tail
      exact edge_target side odd edge
    · exact ih h

/-- **Protected headers**: an installed path from a header that ends at any
header index is empty, so it ends at that same header. -/
theorem header_protected (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header)
    {finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd header.index input output finish) (low : finish < 4) :
    input = [] ∧ output = [] ∧ finish = header.index := by
  by_cases empty : input = []
  · subst input
    cases path
    exact ⟨rfl,rfl,rfl⟩
  · exact absurd (path_target side odd path empty) (by omega)

end Tile.Construction.Passes.Cbp.HeaderTargets



end

-- source: Tile.Construction.Passes.Cbp.InstalledContracts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.InstalledContracts

open Tile.Construction.Platform.StaticContracts

theorem installedHeaderFacts_proof : InstalledHeaderFacts :=
  ⟨fun side odd _ _ _ _ edge => Tile.Construction.Passes.Cbp.HeaderTargets.edge_target side odd
      edge,
    fun side odd header _ _ _ path low =>
      Tile.Construction.Passes.Cbp.HeaderTargets.header_protected side odd header path low⟩

end Tile.Construction.Passes.Cbp.InstalledContracts



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.InstalledContracts in
open Tile.Construction.Platform.StaticContracts in
theorem solution :
    InstalledHeaderFacts :=
  @Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts_proof
end
