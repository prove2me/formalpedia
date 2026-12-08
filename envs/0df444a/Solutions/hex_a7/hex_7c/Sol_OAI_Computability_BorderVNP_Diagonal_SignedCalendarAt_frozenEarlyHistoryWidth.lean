-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenEarlyHistoryWidth
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T22:31:03.943081+00:00
-- url     : https://prove2.me/submissions/f922c30e-e417-4684-9b49-769dabc85798

import Mathlib
import Definitions.hex_61.hex_39.Def_BorderRealization433D06
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.PackedTerminalGroupedHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- The attachment-defined table agrees with the physical grid constructor's
retained vertex map at each original block. -/
theorem attached_eq_retained {q d : ℕ}
    (order : Fin (tileCount q d) ≃ (Fin q → Cover.Deck (d+2)))
    (position : (Fin q → Cover.Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (N : Network D (Fin groups × Fin (tileCount q d)) (fun _ => copies*inputBlockWidth r n q d))
    (keep : Retains (groupedBottom G q d order position groups copies) N) (u : Fin (R+1)) (i : ℕ) :
    (attachedHosts G Fintype.card_pos count N).host (u,i) =
      (blockHosts G q d order position groups copies count N keep).host (u,i) := by
  let grp := (teamBlocks groups copies count u).1
  let v : Fin (tileCount q d) := if h : i < tileCount q d then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩
  have owner : order v = baseHost order i := by
    dsimp only [v,baseHost,tileCount]
    split <;> rfl
  exact (keep.attach (grp,v)).trans (congrArg (fun z => keep.site ⟨grp,z⟩) owner)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSignedHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped Classical BorderVNP.Epoch.Cube
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The block endpoints in the wire export are exactly the retained original
grid hosts used by the signed terminal contraction. -/
theorem enrichedBlockHosts_attached (q : (packHistory bottom M.epoch T).Index) :
    let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    GridHosts.attachedHosts G Fintype.card_pos count L = enrichedBlockHosts G axes gridDepth order position count M bottom installed q := by
  intro L
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans (enrichedOuterHosts M bottom q)
  have hosts := fun z : Fin (R+1) × ℕ => GridHosts.attached_eq_retained G count order position L retained z.1 z.2
  change ∀ z, (GridHosts.attachedHosts G Fintype.card_pos count L).host z =
    (enrichedBlockHosts G axes gridDepth order position count M bottom installed q).host z at hosts
  cases h₁ : GridHosts.attachedHosts G Fintype.card_pos count L with
  | mk first ok =>
    cases h₂ : enrichedBlockHosts G axes gridDepth order position count M bottom installed q with
    | mk second ok₂ =>
      rw [h₁,h₂] at hosts
      cases funext hosts
      rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedSiteWiring
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The native RAM's sorter and the enriched private verifier use identical
wiring with these tails, for every packet placement and every later pin. -/
theorem wiringWith_enriched (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (k pins link ec : ℕ)
    (fit : fitsWith physical reg operands r w a R link (k+1) ec) :
    wiringWith physical P data pins link (k+1) ec fit =
      Diagonal.CellEntries.SewnTape.wiring (regs := reg) (w := w) (ec := ec) (width := w+1)
        physical fit (data.enrichedFree physical P (k+1) ec link) pins := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenRawLabelEnvelope
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)

local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {X c : ℕ} (widths : plan.SewnWidths count link X (1/2))
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include widths in
/-- Integral width of the real numbered-cell network, after installing any late private
literals on the signed template and selecting any path back to the frozen initial state. -/
theorem frozen_signed_intercell_width : intercellWidth net cell ≤ (R+1)*X := by
  let tile (v : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin v)
  have ren : intercellWidth net cell = intercellWidth net tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  rw [ren]
  exact (widths G₀ order position table geom (leaf).property q).2.2 le_rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapedInstallation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

/-- All public seed words select exactly the grouped grid at the original tape wiring. -/
theorem frozen_leaf_installed :
    (plan.frozenLeaf G order position W tag sites edges ports table x).val.pack.layout =
      (wiredGrid G axes d order position).groupedRepeat
        (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal.CellEntries.SewnTape

open Crossing Cover Packing Packing.DeckGrid Diagonal.ExternalSew GridHosts TeamContraction
open VPVNP ParseBatch ParseBatchVerifier Prewire
open scoped Classical

variable {D R r pins link k d a regs rw ec width copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {axes : ℕ} (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Installing the actual literal leaves the original grouped grid on exactly the
same slots, for every filled assignment in the chosen native processor program. -/
theorem template_grid_installed (free : Fin (R+1) → Fin r → Fin a → Bool) :
    (wiredGrid (tapeTemplate p fit pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiring p fit free pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := rfl

open TeamContraction.ProcessorSlots

/-- Directly at the real RAM wiring, including the interpreter prefix, startup
addresses and pin-dependent payload, the installed original layout is the zero seed's grid. -/
theorem native_grid_installed {pc op routines tail : ℕ} (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc regs op routines) (data : SiteData R r regs op rw tail)
    (fits : fitsWith physical regs op r rw tail R link (k+1) ec) :
    (wiredGrid (tapeTemplate (regs:=regs) (w:=rw) (e:=ec) (width:=rw+1)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r op regs rw (k+1)+1+tail)) physical fits pins)
      axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiringWith physical P data pins link (k+1) ec fits) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := by
  rw [wiringWith_enriched]
  exact template_grid_installed physical fits order position (data.enrichedFree physical P (k+1) ec link)

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCalendarEarlyHistoryWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000
attribute [local irreducible] Nat.clog Fintype.card Finset.univ

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "originalWire" => wiringWith (prog₁) (program₁) blank₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation "outside" => TeamScales.exterior ξ₁ r₁ (l+1)

/-- The native source rows on the initial physical wiring use the original
terminal block hosts. The sparse width of their crossings therefore fits the chosen
exterior clock. -/
theorem SignedCalendarAt.frozenEarlyHistoryWidth
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let state := stageAt[values,history]
    let before := (Shortening.Adaptive.flattenPack T₁ state.pack).layout
    let attached := GridHosts.attachedHosts originalWire Fintype.card_pos grid.count before
    let params : FieldExport.Params := ⟨R₁,r₁,(originalWire).program.length+(cutWidth (l+1)+extra₁),
      ℓ₁,GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩
    let net := FieldExport.finalLayout params attached
    let cell := fun v : net.Site => owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) (state.route.origin v))
    intercellWidth net cell ≤ 2*(R₁+1)*outside := by
  intro state before attached params
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁).trans (CellEntries.SewnTape.native_grid_installed (R:=R₁) (r:=r₁) (copies:=copies₁) (pins:=pins₁)
      order₁ position prog₁ program₁ blank₁ (geo₁).fits)
  have same := enrichedBlockHosts_attached originalWire axes d₁ order₁ position grid.count
    (plan₁).compiled.machine (seed₁[values]) installed history
  let literal := (blank₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
  have widths : (plan₁).SewnWidths grid.count ℓ₁ outside (1/2) :=
    (congrArg (fun link => (plan₁).SewnWidths grid.count link outside (1/2)) grid.link_eq).mp
      (routing.sewn header Q (plan₁)).choose_spec
  have sparse := (plan₁).frozen_signed_intercell_width prog₁ (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ literal grid.count widths history owners₁
  dsimp only [attached]
  rw [same]
  exact sparse.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))

end Diagonal

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenEarlyHistoryWidth := @OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenEarlyHistoryWidth
