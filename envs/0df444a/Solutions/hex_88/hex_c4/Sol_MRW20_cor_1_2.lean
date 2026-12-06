-- Prove2me | solution 1 for MRW20.cor_1_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T02:00:11.644537+00:00
-- url     : https://prove2.me/submissions/8adbefd5-61e3-49aa-949a-4075e9b79c93

import Definitions.hex_1b.hex_24.Def_Tile_ATAM_Sequence
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_2c.hex_74.Def_Tile_MRW20_Spans
import Definitions.hex_47.hex_29.Def_Tile_MRW20_Count_Cone
import Definitions.hex_0d.hex_41.Def_Tile_Geometry_Planar_SeedBounds
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46
import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
import Theorems.hex_ec.hex_8a.Thm_MRW20_lemma_3_1
import Theorems.hex_c2.hex_8d.Thm_MRW20_thm_1_1_finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.ATAM.FiniteRun
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- A run preserves its initial raw configuration. -/
theorem isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  induction run with
  | nil => exact Configuration.isSubconfiguration_refl _
  | @cons before finish placement rest enabled tail ih =>
      exact (S.canAttach_oneStep before placement.position placement.tile
        enabled).isSubconfiguration S |>.trans ih

end PlacementRun

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Replay
section

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every finite aTAM history preserves its initial configuration. -/
theorem FiniteProduces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.FiniteProduces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  change Relation.ReflTransGen S.OneStep before after at h
  induction h with
  | refl => exact Configuration.isSubconfiguration_refl before.1
  | tail _ hstep ih => exact ih.trans (hstep.isSubconfiguration S)

/-- Exact-list form of `replayPositivePath`.  A collision-free positive-bond
route at temperature one produces the specified chronological placement list,
while retaining the endpoint and off-route equations used by later physical
protocols. -/
theorem placementRunPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) :
    ∃ finish : S.State,
      S.PlacementRun current (tail.map (placementOfNode S)) finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p := by
  induction tail using List.rec generalizing current parent with
  | nil => exact ⟨current, PlacementRun.nil current, by simp, by simp⟩
  | cons child rest ih =>
      cases hchain with
      | cons hroute hchainRest =>
          have hchildFree : Configuration.Vacant current.1 child.1 :=
            hvacant child (by simp)
          have hchildInventory : child.2 ∈ S.tileSet :=
            hinventory child (by simp)
          have hattach : S.CanAttach current child.1 child.2 :=
            CanAttach.of_positiveRouteStep S htemperature current hparent
              hchildInventory hchildFree hroute
          let next := S.attachState current child.1 child.2 hattach
          have hchildAtNext : next.1 child.1 = some child.2 := by
            rw [S.attachState_val]
            exact Configuration.place_same current.1 child.1 child.2
          have hnodupParts : child.1 ∉ rest.map Prod.fst ∧
              (rest.map Prod.fst).Nodup := by
            simpa using (List.nodup_cons.mp hnodup)
          have hrestVacant : ∀ node ∈ rest,
              Configuration.Vacant next.1 node.1 := by
            intro node hnode
            have hne : node.1 ≠ child.1 := by
              intro heq
              apply hnodupParts.1
              exact List.mem_map.mpr ⟨node, hnode, heq⟩
            rw [S.attachState_val]
            unfold Configuration.Vacant
            rw [Configuration.place_of_ne current.1 child.2 hne]
            exact hvacant node (List.mem_cons_of_mem child hnode)
          have hrestInventory : ∀ node ∈ rest, node.2 ∈ S.tileSet := by
            intro node hnode
            exact hinventory node (List.mem_cons_of_mem child hnode)
          rcases ih next child hchildAtNext hchainRest hnodupParts.2
              hrestInventory hrestVacant with
            ⟨finish, hnextFinish, hrestPlaced, hrestUnchanged⟩
          have hnextSubFinish := hnextFinish.isSubconfiguration S
          refine ⟨finish, PlacementRun.cons hattach hnextFinish, ?_, ?_⟩
          · intro node hnode
            rcases List.mem_cons.mp hnode with hEq | hnode
            · subst node
              exact hnextSubFinish child.1 child.2 hchildAtNext
            · exact hrestPlaced node hnode
          · intro p hp
            have hpParts : p ≠ child.1 ∧ p ∉ rest.map Prod.fst := by
              simpa using hp
            calc
              finish.1 p = next.1 p := hrestUnchanged p hpParts.2
              _ = current.1 p := by
                rw [S.attachState_val]
                exact Configuration.place_of_ne current.1 child.2 hpParts.1

end System

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Typed
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedWord

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

end TypedPath

namespace TypedWord

variable {law : Model.InteractionLaw PortState}

end TypedWord

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

theorem head_mem (P : TypedPath d law) : P.head ∈ P.nodes := List.head_mem _

end TypedPath

namespace TypedRay

variable {law : Model.InteractionLaw PortState}

end TypedRay

/-- The core replay input `PositiveLabeledPath law parent tail` is exactly the chain
condition on `parent :: tail`. -/
theorem positiveLabeledPath_iff_isChain (law : Model.InteractionLaw PortState)
    (parent : Node d PortState) (tail : TypedWord d PortState) :
    PositiveLabeledPath law parent tail ↔
      (parent :: tail).IsChain (PositiveRouteStep law) := by
  induction tail generalizing parent with
  | nil =>
      exact ⟨fun _ => List.isChain_singleton parent, fun _ => .nil parent⟩
  | cons child rest ih =>
      rw [List.isChain_cons_cons, ← ih]
      constructor
      · intro h
        cases h with
        | cons hstep hrest => exact ⟨hstep, hrest⟩
      · rintro ⟨hstep, hrest⟩
        exact .cons hstep hrest

/-- A positive route step changes every coordinate by at most one (child side). -/
theorem PositiveRouteStep.coord_le {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : child.1 i ≤ parent.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : -1 ≤ e.step i := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- A positive route step changes every coordinate by at most one (parent side). -/
theorem PositiveRouteStep.le_coord {law : Model.InteractionLaw PortState}
    {parent child : Node d PortState} (h : PositiveRouteStep law parent child)
    (i : Fin d) : parent.1 i ≤ child.1 i + 1 := by
  rcases h with ⟨e, hpos, _⟩
  have hi := congrFun hpos i
  simp only [Position.translate_apply] at hi
  have hstep : e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Anchored
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **PATH2 (finite).** At temperature one, a path anchored at a legal state `α` is
realised by an exact chronological `PlacementRun` from `α` whose placement list is the
node list of `P`.  The final state `β` satisfies `β = α ∪ asm P`: each node is placed with
its tile and every cell off `P` is unchanged. -/
theorem anchored_placementRun (S : System d Label) (htemperature : S.TemperatureOne)
    {α : S.State} {parent : Node d (GluePort Label)}
    {P : TypedPath d S.glue.interactionLaw} (h : Anchored S α parent P) :
    ∃ β : S.State,
      S.PlacementRun α (P.nodes.map (System.placementOfNode S)) β ∧
        S.FiniteProduces α β ∧
          (∀ n ∈ P.nodes, β.1 n.1 = some n.2) ∧
            ∀ p, p ∉ P.nodes.map Prod.fst → β.1 p = α.1 p := by
  have hchain : PositiveLabeledPath S.glue.interactionLaw parent P.nodes := by
    rw [positiveLabeledPath_iff_isChain, List.isChain_cons]
    refine ⟨?_, P.chain⟩
    intro y hy
    rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
    subst y
    exact h.parent_step
  rcases System.placementRunPositivePath S htemperature α parent P.nodes
      h.parent_occupied hchain P.nodup h.inventory h.vacant with
    ⟨β, hrun, hplaced, hoff⟩
  exact ⟨β, hrun, hrun.toFiniteProduces S, hplaced, hoff⟩

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.ATAM.Paths.Pump
section

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

@[simp]
theorem Node.translate_zero (n : Node d PortState) : n.translate 0 = n := by
  ext <;> simp [Node.translate, Position.translate]

/-- Every index after `i` has the closed form of `TypedPath.pumpWord_eq`. -/
theorem pump_decomp {i j n : ℕ} (hij : i < j) (hn : i < n) :
    ∃ s r, r < j - i ∧ n = i + 1 + ((j - i) * s + r) :=
  ⟨(n - i - 1) / (j - i), (n - i - 1) % (j - i), Nat.mod_lt _ (by omega), by
    have := Nat.div_add_mod (n - i - 1) (j - i)
    omega⟩

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

theorem pumpWord_of_le {n : ℕ} (hn : n ≤ i) :
    P.pumpWord i j hij hj n = P.nodes[n]'(by omega) := by
  unfold pumpWord
  rw [dif_pos hn]

/-- Closed form of the pump word after `i`. -/
theorem pumpWord_eq (s r : ℕ) (hr : r < j - i) :
    P.pumpWord i j hij hj (i + 1 + ((j - i) * s + r)) =
      (P.nodes[i + 1 + r]'(by omega)).translate
        (s • P.pumpVector i j (by omega) hj) := by
  unfold pumpWord
  rw [dif_neg (by omega)]
  have hm : i + 1 + ((j - i) * s + r) - i - 1 = (j - i) * s + r := by omega
  have hmod : ((j - i) * s + r) % (j - i) = r := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr
  have hdiv : ((j - i) * s + r) / (j - i) = s := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  simp only [hm, hmod, hdiv]

end TypedPath

variable {Label : Type*} [DecidableEq Label]

namespace TypedPath

end TypedPath

namespace Example

end Example

end Paths

end ATAM

end Tile



end

-- source: Tile.MRW20.Definitions
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **B7 (i), finite target.**  If every typed occurrence of `P` occurs in `Q`, a conflict
with `P` is a conflict with `Q`; the witness state is unchanged. -/
theorem conflict_of_subword {β : Configuration (Position d) (TileType d (GluePort Label))}
    {w w' : TypedWord d (GluePort Label)} (hsub : ∀ n ∈ w, n ∈ w') (hc : Conflict β w) :
    Conflict β w' := by
  rcases hc with ⟨n, hn, t, ht, hne⟩
  exact ⟨n, hsub n hn, t, ht, hne⟩

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Main
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {Label : Type*} [DecidableEq Label]

/-- **Row 37, constant arithmetic** (P8-2 Step 1).  With `K = (4t)^(4t+1)(4s+6)` and the
square radius `M = K + s`, the printed threshold satisfies `2M − 1 ≤ H` (indeed `2M ≤ H`):
`(8t)^(4t+1) = 2^(4t+1)(4t)^(4t+1) ≥ 2(4t)^(4t+1)` and `5s + 6 ≥ (4s + 6) + s`. -/
theorem two_mul_radius_le_theorem11Bound (t s : ℕ) (ht : 1 ≤ t) :
    2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
  have hA : 0 < (4 * t) ^ (4 * t + 1) := pow_pos (by omega) _
  have h2 : 2 ≤ 2 ^ (4 * t + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (4 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : (8 * t) ^ (4 * t + 1) = 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) := by
    rw [show 8 * t = 2 * (4 * t) by ring, mul_pow]
  have key : 2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
    unfold theorem46Bound theorem11Bound
    rw [h8]
    have hs : s ≤ (4 * t) ^ (4 * t + 1) * s := Nat.le_mul_of_pos_left s hA
    calc 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + s)
        ≤ 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + (4 * t) ^ (4 * t + 1) * s) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left hs _)
      _ = 2 * (4 * t) ^ (4 * t + 1) * (5 * s + 6) := by ring
      _ ≤ 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) * (5 * s + 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  exact key

/-- **SL5** (P8-2 Step 4 for rays): every finite prefix of a seed-anchored ray is a
seed-anchored (producible) path. -/
theorem rayAnchored_prefixPath {d : ℕ} {S : System d Label} {parent : Node d (GluePort Label)}
    {R : TypedRay d S.glue.interactionLaw} (h : RayAnchored S S.seedState parent R) (N : ℕ) :
    SeedAnchored S parent (R.prefixPath N) where
  parent_occupied := h.parent_occupied
  parent_step := by
    have : (R.prefixPath N).head = R.node 0 := by
      rw [TypedPath.head_eq_getElem]
      simp [TypedRay.prefixPath_nodes]
    rw [this]
    exact h.parent_step
  inventory := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.inventory k
  vacant := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.vacant k

namespace Example

end Example

end MRW20

end Tile



end

-- source: Tile.MRW20.Theorem11
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- **MRW20 Theorem 1.1, finite form, conditional on Lemma 3.1 only** (mrw. 115-117). A
producible path of a temperature-one system whose horizontal or vertical extent is at least
`(8|T|)^(4|T|+1)(5|σ|+6) - 1` is pumpable or fragile. -/
theorem theorem_1_1_finite_of_shieldLemma (shieldLemma : ShieldLemmaStatement Label)
    (S : System 2 Label) (htemperature : S.TemperatureOne)
    (P : TypedPath 2 S.glue.interactionLaw) (hP : ProduciblePath S P)
    (hlarge : ExtentAtLeast P.nodes 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Pumpable S P ∨ FragilePath S P :=
  _root_.MRW20.thm_1_1_finite S htemperature P hP hlarge

end MRW20

end Tile



end

-- source: Tile.MRW20.Corollary12
section

namespace Tile

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

namespace TwoHAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Inventory singletons are leaves of finite 2HAM production. -/
theorem singleton_producible
    (H : TwoHAM.System d Label)
    (p : Position d)
    (t : TileType d (GluePort Label))
    (ht : t ∈ H.tileSet) :
    H.Producible (H.classOf (H.singletonAssembly p t ht)) :=
  .initial ⟨p, t, ht, rfl⟩

/-- Every tile in an occurring path belongs to the inventory. -/
theorem tile_mem_of_pathProducible
    (H : TwoHAM.System d Label)
    (P : TypedPath d H.glue.interactionLaw)
    (hP : H.PathProducible P) :
    ∀ z ∈ P.nodes, z.2 ∈ H.tileSet := by
  intro z hz
  rcases hP with ⟨A, _hA, α, _hclass, v, hcontains⟩
  exact α.2.1 _ _ (hcontains z hz)

/-- This raw-configuration lemma has no system parameter. -/
theorem nonoverlap_singleton_of_vacant
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    Nonoverlap α (ATAM.System.SingletonRoot.raw p t) := by
  intro q
  by_cases hqp : q = p
  · subst q
    exact Or.inl hfree
  · exact Or.inr (ATAM.System.SingletonRoot.raw_of_ne t hqp)

/-- Singleton overlay is the supplied fresh one-cell placement. -/
theorem overlay_singleton_eq_place
    (α : RawAssembly d (GluePort Label))
    (p : Position d)
    (t : TileType d (GluePort Label))
    (hfree : Configuration.Vacant α p) :
    overlay α (ATAM.System.SingletonRoot.raw p t) =
      α.place p t := by
  have hfreeVal : α p = none := hfree
  funext q
  by_cases hqp : q = p
  · subst q
    simp only [overlay, hfreeVal,
      ATAM.System.SingletonRoot.raw_root,
      Configuration.place_same]
  · change
      (match α q with
        | some candidate => some candidate
        | none => ATAM.System.SingletonRoot.raw p t q) =
      (α.place p t) q
    rw [ATAM.System.SingletonRoot.raw_of_ne t hqp,
      Configuration.place_of_ne α t hqp]
    cases α q <;> rfl

theorem singletonSeedATAM_seed_ncard
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet) :
    (H.singletonSeedATAM parent hparent).seed.support.ncard = 1 := by
  change
    (ATAM.System.SingletonRoot.raw parent.1 parent.2).support.ncard = 1
  rw [ATAM.System.SingletonRoot.raw_support, Set.ncard_singleton]

/-- One actual aTAM step transfers from an already finitely producible
predecessor. The output subtype supplies stable-union legality. -/
theorem producible_step
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {α β : (H.singletonSeedATAM parent hparent).State}
    (hα : H.Producible
      (H.classOf (H.asAssembly parent hparent α)))
    (hstep : (H.singletonSeedATAM parent hparent).OneStep α β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  rcases hstep with ⟨p, t, ht, hfree, hβ⟩
  have htH : t ∈ H.tileSet := ht
  have hsingle :
      H.Producible (H.classOf (H.singletonAssembly p t htH)) :=
    H.singleton_producible p t htH
  have hcombine : H.Combines
      (H.classOf (H.asAssembly parent hparent α))
      (H.classOf (H.singletonAssembly p t htH))
      (H.classOf (H.asAssembly parent hparent β)) := by
    refine ⟨H.asAssembly parent hparent α,
      H.singletonAssembly p t htH,
      H.asAssembly parent hparent β,
      rfl, rfl, rfl, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · change Nonoverlap α.1
        ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero]
      exact nonoverlap_singleton_of_vacant α.1 p t hfree
    · change β.1 =
        overlay α.1
          ((ATAM.System.SingletonRoot.raw p t).translate 0)
      rw [configuration_translate_zero,
        overlay_singleton_eq_place α.1 p t hfree]
      exact hβ
  exact FinitelyProducible.combine hα hsingle hcombine

/-- Transfer precisely the displayed finite history from the singleton seed. -/
theorem producible_of_finiteProduces
    (H : TwoHAM.System d Label)
    (parent : Node d (GluePort Label))
    (hparent : parent.2 ∈ H.tileSet)
    {β : (H.singletonSeedATAM parent hparent).State}
    (hβ : (H.singletonSeedATAM parent hparent).FiniteProduces
      (H.singletonSeedATAM parent hparent).seedState β) :
    H.Producible (H.classOf (H.asAssembly parent hparent β)) := by
  let S := H.singletonSeedATAM parent hparent
  change Relation.ReflTransGen S.OneStep S.seedState β at hβ
  induction hβ with
  | refl =>
      have heq :
          H.asAssembly parent hparent S.seedState =
            H.singletonAssembly parent.1 parent.2 hparent := by
        apply Subtype.ext
        rfl
      rw [heq]
      exact H.singleton_producible parent.1 parent.2 hparent
  | @tail middle finish hprefix hstep ih =>
      exact H.producible_step parent hparent ih hstep

end System

end TwoHAM

namespace ATAM

namespace Paths

namespace TypedPath

variable {d : ℕ} {PortState : Type*}
  {law : Model.InteractionLaw PortState}

theorem nodes_eq_head_cons_tailPath (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    P.nodes = P.head :: (P.tailPath hlen).nodes := by
  cases hnodes : P.nodes with
  | nil => exact (P.ne_nil hnodes).elim
  | cons z zs =>
      simp [TypedPath.head, tailPath, hnodes]

theorem head_step_tailPath (P : TypedPath d law)
    (hlen : 2 ≤ P.nodes.length) :
    PositiveRouteStep law P.head (P.tailPath hlen).head := by
  have hstep := P.chain.getElem 0 (by omega)
  rw [P.head_eq_getElem, (P.tailPath hlen).head_eq_getElem]
  simpa only [tailPath_nodes, List.getElem_drop, Nat.add_zero] using hstep

end TypedPath

end Paths

end ATAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

/-- Positive coordinate diameter requires two distinct occurrences. -/
theorem two_le_length_of_extent
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) {axis : Fin 2} {B : ℤ}
    (hB : 0 < B) (hlarge : ExtentAtLeast P.nodes axis B) :
    2 ≤ P.nodes.length := by
  cases hnodes : P.nodes with
  | nil => exact (P.ne_nil hnodes).elim
  | cons z zs =>
      cases zs with
      | nil =>
          rcases hlarge with ⟨x, hx, y, hy, hxy⟩
          simp only [hnodes, List.mem_singleton] at hx hy
          subst x
          subst y
          have hzero : B ≤ 0 := by simpa using hxy
          omega
      | cons z' zs' =>
          simp [hnodes]

/-- Removing the first unit-grid edge loses at most one unit of diameter. -/
theorem extentAtLeast_tail
    {law : Model.InteractionLaw (GluePort Label)}
    {P Q : TypedPath 2 law}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hstep : PositiveRouteStep law P.head Q.head)
    {axis : Fin 2} {A B : ℤ}
    (hlarge : ExtentAtLeast P.nodes axis B)
    (hB : 0 < B) (hbound : A + 1 ≤ B) :
    ExtentAtLeast Q.nodes axis A := by
  have hd : |Q.head.1 axis - P.head.1 axis| ≤ 1 := by
    have hforward := PositiveRouteStep.coord_le hstep axis
    have hbackward := PositiveRouteStep.le_coord hstep axis
    rw [abs_le]
    constructor <;> omega
  have replaceHead : ∀ z ∈ Q.nodes,
      B ≤ |z.1 axis - P.head.1 axis| →
      A ≤ |z.1 axis - Q.head.1 axis| := by
    intro z hz hfar
    have htriangle :
        |z.1 axis - P.head.1 axis| ≤
          |z.1 axis - Q.head.1 axis| +
            |Q.head.1 axis - P.head.1 axis| := by
      calc
        |z.1 axis - P.head.1 axis| =
            |(z.1 axis - Q.head.1 axis) +
              (Q.head.1 axis - P.head.1 axis)| := by
                congr 1
                ring
        _ ≤ |z.1 axis - Q.head.1 axis| +
              |Q.head.1 axis - P.head.1 axis| := abs_add_le _ _
    omega
  rcases hlarge with ⟨x, hx, y, hy, hxy⟩
  rw [hcons] at hx hy
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases List.mem_cons.mp hy with rfl | hy
    · have hzero : B ≤ 0 := by simpa using hxy
      omega
    · exact ⟨Q.head, Q.head_mem, y, hy, replaceHead y hy hxy⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · have hfar : B ≤ |x.1 axis - P.head.1 axis| := by
        simpa only [abs_sub_comm] using hxy
      have hnew := replaceHead x hx hfar
      exact ⟨x, hx, Q.head, Q.head_mem, by
        simpa only [abs_sub_comm] using hnew⟩
    · exact ⟨x, hx, y, hy, by omega⟩

/-- The larger bound pays for the singleton seed and deletion of the head. -/
theorem theorem11Bound_one_succ_le_corollary12Bound
    (t : ℕ) (ht : 1 ≤ t) :
    theorem11Bound t 1 + 1 ≤ corollary12Bound t := by
  have hpower : 1 ≤ (8 * t) ^ (4 * t + 1) :=
    Nat.one_le_pow _ _ (by omega)
  have hfactor : 12 ≤ 11 ^ (4 * t + 1) := by
    calc
      12 ≤ 11 ^ 2 := by norm_num
      _ ≤ 11 ^ (4 * t + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
  have hfactorization :
      (88 * t) ^ (4 * t + 1) =
        11 ^ (4 * t + 1) * (8 * t) ^ (4 * t + 1) := by
    rw [show 88 * t = 11 * (8 * t) by ring, mul_pow]
  change
    (8 * t) ^ (4 * t + 1) * 11 + 1 ≤
      (88 * t) ^ (4 * t + 1)
  rw [hfactorization]
  calc
    (8 * t) ^ (4 * t + 1) * 11 + 1
        ≤ (8 * t) ^ (4 * t + 1) * 11 +
            (8 * t) ^ (4 * t + 1) :=
          Nat.add_le_add_left hpower _
    _ = 12 * (8 * t) ^ (4 * t + 1) := by ring
    _ ≤ 11 ^ (4 * t + 1) * (8 * t) ^ (4 * t + 1) :=
      Nat.mul_le_mul_right _ hfactor

/-- The original head becomes the seed; simplicity makes the tail
seed-disjoint, and the first original bond supplies its anchor. -/
theorem produciblePath_singletonSeed
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hP : H.PathProducible P)
    (hcons : P.nodes = P.head :: Q.nodes)
    (hstep : PositiveRouteStep H.glue.interactionLaw P.head Q.head)
    (hhead : P.head.2 ∈ H.tileSet) :
    ProduciblePath (H.singletonSeedATAM P.head hhead) Q := by
  refine ⟨P.head, ?_⟩
  refine
    { parent_occupied := ?_
      parent_step := hstep
      inventory := ?_
      vacant := ?_ }
  · change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 P.head.1 =
      some P.head.2
    exact ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2
  · intro z hz
    exact H.tile_mem_of_pathProducible P hP z
      (by rw [hcons]; exact List.mem_cons_of_mem _ hz)
  · intro z hz
    change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 z.1 = none
    have hnodup := P.nodup
    rw [hcons] at hnodup
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hzpos : z.1 ∈ Q.nodes.map Prod.fst :=
      List.mem_map.mpr ⟨z, hz, rfl⟩
    have hne : z.1 ≠ P.head.1 := by
      intro heq
      exact hnodup.1 (heq ▸ hzpos)
    exact ATAM.System.SingletonRoot.raw_of_ne P.head.2 hne

/-- A ray anchor in the singleton-seed reduction is exactly the original head. -/
theorem rayAnchor_eq_head
    (H : TwoHAM.System 2 Label)
    {P : TypedPath 2 H.glue.interactionLaw}
    (hhead : P.head.2 ∈ H.tileSet)
    {parent : Node 2 (GluePort Label)}
    {R : TypedRay 2 H.glue.interactionLaw}
    (h : RayAnchored (H.singletonSeedATAM P.head hhead)
      (H.singletonSeedATAM P.head hhead).seedState parent R) :
    parent = P.head := by
  have hp := h.parent_occupied
  change ATAM.System.SingletonRoot.raw P.head.1 P.head.2 parent.1 =
    some parent.2 at hp
  have hpos : parent.1 = P.head.1 := by
    by_contra hne
    rw [ATAM.System.SingletonRoot.raw_of_ne P.head.2 hne] at hp
    contradiction
  have htile : parent.2 = P.head.2 := by
    rw [hpos, ATAM.System.SingletonRoot.raw_root] at hp
    exact (Option.some.inj hp).symm
  exact Prod.ext hpos htile

/-- Shift both pump indices after restoring the original first node.
This is equality of typed words, including the entire original prefix. -/
theorem pumpWord_cons_shift
    {law : Model.InteractionLaw (GluePort Label)}
    {P Q : TypedPath 2 law}
    (hcons : P.nodes = P.head :: Q.nodes)
    (i j : ℕ) (hij : i < j) (hj : j < Q.nodes.length) :
    ∃ hij' : i + 1 < j + 1,
      ∃ hj' : j + 1 < P.nodes.length,
        P.pumpWord (i + 1) (j + 1) hij' hj' =
          fun n =>
            match n with
            | 0 => P.head
            | r + 1 => Q.pumpWord i j hij hj r := by
  have hij' : i + 1 < j + 1 := by omega
  have hj' : j + 1 < P.nodes.length := by
    rw [hcons]
    simp only [List.length_cons]
    omega
  refine ⟨hij', hj', ?_⟩
  have hv :
      P.pumpVector (i + 1) (j + 1) (by omega) hj' =
        Q.pumpVector i j (by omega) hj := by
    simp only [TypedPath.pumpVector, hcons, List.getElem_cons_succ]
  funext n
  cases n with
  | zero =>
      change P.pumpWord (i + 1) (j + 1) hij' hj' 0 = P.head
      rw [P.pumpWord_of_le (i + 1) (j + 1) hij' hj' (by omega),
        P.head_eq_getElem]
  | succ n =>
      change P.pumpWord (i + 1) (j + 1) hij' hj' (n + 1) =
        Q.pumpWord i j hij hj n
      by_cases hn : n ≤ i
      · rw [P.pumpWord_of_le (i + 1) (j + 1) hij' hj'
            (show n + 1 ≤ i + 1 by omega),
          Q.pumpWord_of_le i j hij hj hn]
        simp only [hcons, List.getElem_cons_succ]
      · rcases pump_decomp hij (show i < n by omega) with
          ⟨s, r, hr, rfl⟩
        have hd : (j + 1) - (i + 1) = j - i := by omega
        have harg :
            i + 1 + ((j - i) * s + r) + 1 =
              (i + 1) + 1 +
                (((j + 1) - (i + 1)) * s + r) := by
          rw [hd]
          omega
        rw [harg,
          P.pumpWord_eq (i + 1) (j + 1) hij' hj' s r
            (by simpa only [hd] using hr),
          Q.pumpWord_eq i j hij hj s r hr,
          hv]
        have hidx :
            (i + 1) + 1 + r = (i + 1 + r) + 1 := by omega
        simp only [hidx, hcons, List.getElem_cons_succ]

/-- Prepend the persistent singleton seed to the aTAM pumping ray.
Each finite prefix receives a finite 2HAM occurrence witness. -/
theorem prefixPumpable_of_aTAM
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hhead : P.head.2 ∈ H.tileSet)
    (hpump : Pumpable (H.singletonSeedATAM P.head hhead) Q) :
    H.PrefixPumpable P := by
  rcases hpump with ⟨i, j, hij, hj, parent, R, hR, hanch⟩
  have hparent : parent = P.head :=
    rayAnchor_eq_head H (P := P) hhead hanch
  subst parent
  have havoid : ∀ n, (R.node n).1 ≠ P.head.1 := by
    intro n heq
    have hvac := hanch.vacant n
    change ATAM.System.SingletonRoot.raw P.head.1 P.head.2
      (R.node n).1 = none at hvac
    rw [heq, ATAM.System.SingletonRoot.raw_root] at hvac
    contradiction
  let R' : TypedRay 2 H.glue.interactionLaw :=
    prependRay P.head R havoid hanch.parent_step
  obtain ⟨hij', hj', hshift⟩ :=
    pumpWord_cons_shift (P := P) (Q := Q) hcons i j hij hj
  have hR' :
      R'.node = P.pumpWord (i + 1) (j + 1) hij' hj' := by
    calc
      R'.node =
          (fun n =>
            match n with
            | 0 => P.head
            | r + 1 => Q.pumpWord i j hij hj r) := by
              funext n
              cases n with
              | zero => rfl
              | succ n =>
                  change R.node n = Q.pumpWord i j hij hj n
                  exact congrFun hR n
      _ = P.pumpWord (i + 1) (j + 1) hij' hj' := hshift.symm
  refine ⟨i + 1, j + 1, hij', hj', R', hR', ?_⟩
  intro n
  let S := H.singletonSeedATAM P.head hhead
  have hprefix :
      Anchored S S.seedState P.head (R.prefixPath n) :=
    rayAnchored_prefixPath hanch n
  obtain ⟨β, hrun, hfin, hplaced, hoff⟩ :=
    anchored_placementRun S (by rfl) hprefix
  have hprod :
      H.Producible
        (H.classOf (H.asAssembly P.head hhead β)) :=
    H.producible_of_finiteProduces P.head hhead hfin
  refine ⟨H.classOf (H.asAssembly P.head hhead β), hprod,
    H.asAssembly P.head hhead β, rfl, 0, ?_⟩
  intro z hz
  change z ∈ (List.range (n + 1)).map R'.node at hz
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hrbound : r < n + 1 := List.mem_range.mp hr
  cases r with
  | zero =>
      have hseedLe :=
        ATAM.System.FiniteProduces.isSubconfiguration S hfin
      have hroot : β.1 P.head.1 = some P.head.2 :=
        hseedLe P.head.1 P.head.2
          (ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2)
      change β.1 (Position.translate 0 P.head.1) = some P.head.2
      simpa [Position.translate] using hroot
  | succ r =>
      have hrmem : R.node r ∈ (R.prefixPath n).nodes := by
        rw [TypedRay.prefixPath_nodes]
        exact List.mem_map.mpr
          ⟨r, List.mem_range.mpr (by omega), rfl⟩
      change β.1 (Position.translate 0 (R.node r).1) =
        some (R.node r).2
      simpa [Position.translate] using hplaced (R.node r) hrmem

/-- Lift a finite aTAM tail conflict using the same assembly and frame.
Seed persistence supplies agreement exactly at the original head. -/
theorem fragile2HAM_of_aTAM
    (H : TwoHAM.System 2 Label)
    {P Q : TypedPath 2 H.glue.interactionLaw}
    (hcons : P.nodes = P.head :: Q.nodes)
    (hhead : P.head.2 ∈ H.tileSet)
    (hfragile : FragilePath (H.singletonSeedATAM P.head hhead) Q) :
    H.Fragile2HAM P := by
  rcases hfragile with ⟨β, hfin, hc⟩
  let S := H.singletonSeedATAM P.head hhead
  have hproduced :
      H.Producible (H.classOf (H.asAssembly P.head hhead β)) :=
    H.producible_of_finiteProduces P.head hhead hfin
  have hsub : ∀ z ∈ Q.nodes, z ∈ P.nodes := by
    intro z hz
    rw [hcons]
    exact List.mem_cons_of_mem _ hz
  have hcP : Conflict β.1 P.nodes :=
    conflict_of_subword hsub hc
  have hheadβ : β.1 P.head.1 = some P.head.2 :=
    (ATAM.System.FiniteProduces.isSubconfiguration S hfin)
      P.head.1 P.head.2
      (ATAM.System.SingletonRoot.raw_root P.head.1 P.head.2)
  refine ⟨H.classOf (H.asAssembly P.head hhead β), hproduced,
    H.asAssembly P.head hhead β, rfl, 0, ?_, ?_⟩
  · simpa [Position.translate] using hheadβ
  · change Conflict β.1 (P.nodes.translate 0)
    have hmap : P.nodes.translate 0 = P.nodes := by
      unfold TypedWord.translate
      conv_rhs => rw [← List.map_id P.nodes]
      exact List.map_congr_left (fun n _ => Node.translate_zero n)
    rw [hmap]
    exact hcP

/-- MRW20 Corollary 1.2, standard finite-prefix 2HAM semantics,
conditional on the compiled Shield lemma interface. -/
theorem corollary_1_2_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (P : TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      ExtentAtLeast P.nodes 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      ExtentAtLeast P.nodes 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.PrefixPumpable P ∨ H.Fragile2HAM P := by
  have hhead : P.head.2 ∈ H.tileSet :=
    H.tile_mem_of_pathProducible P hP P.head P.head_mem
  have ht : 1 ≤ H.tileSet.card :=
    Finset.card_pos.mpr ⟨P.head.2, hhead⟩
  have hconstNat :
      theorem11Bound H.tileSet.card 1 + 1 ≤ corollary12Bound H.tileSet.card :=
    theorem11Bound_one_succ_le_corollary12Bound H.tileSet.card ht
  have hmainPos : 0 < theorem11Bound H.tileSet.card 1 := by
    have hkey := two_mul_radius_le_theorem11Bound H.tileSet.card 1 ht
    omega
  have hBnat : 1 < corollary12Bound H.tileSet.card := by omega
  have hB : (0 : ℤ) < (corollary12Bound H.tileSet.card : ℤ) - 1 := by
    have hcast : (1 : ℤ) < corollary12Bound H.tileSet.card := by exact_mod_cast hBnat
    omega
  have hlen : 2 ≤ P.nodes.length := by
    rcases hlarge with hx | hy
    · exact two_le_length_of_extent P hB hx
    · exact two_le_length_of_extent P hB hy
  let Q : TypedPath 2 H.glue.interactionLaw := P.tailPath hlen
  have hcons : P.nodes = P.head :: Q.nodes :=
    P.nodes_eq_head_cons_tailPath hlen
  have hstep : PositiveRouteStep H.glue.interactionLaw P.head Q.head :=
    P.head_step_tailPath hlen
  have hconst :
      ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) + 1 ≤
        (corollary12Bound H.tileSet.card : ℤ) - 1 := by
    have hcast : (theorem11Bound H.tileSet.card 1 : ℤ) + 1 ≤
        corollary12Bound H.tileSet.card := by exact_mod_cast hconstNat
    omega
  have hlargeQ :
      ExtentAtLeast Q.nodes 0 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) := by
    rcases hlarge with hx | hy
    · exact Or.inl
        (extentAtLeast_tail (P := P) (Q := Q) hcons hstep hx hB hconst)
    · exact Or.inr
        (extentAtLeast_tail (P := P) (Q := Q) hcons hstep hy hB hconst)
  let S := H.singletonSeedATAM P.head hhead
  have htemp : S.TemperatureOne := rfl
  have hQ : ProduciblePath S Q :=
    produciblePath_singletonSeed H (P := P) (Q := Q)
      hP hcons hstep hhead
  have hseedCard : S.seed.support.ncard = 1 :=
    H.singletonSeedATAM_seed_ncard P.head hhead
  have hlargeS :
      ExtentAtLeast Q.nodes 0
          ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1
          ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) := by
    rw [hseedCard]
    change
      ExtentAtLeast Q.nodes 0 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1) ∨
      ExtentAtLeast Q.nodes 1 ((theorem11Bound H.tileSet.card 1 : ℤ) - 1)
    exact hlargeQ
  rcases theorem_1_1_finite_of_shieldLemma
      shieldLemma S htemp Q hQ hlargeS with hpump | hfragile
  · exact Or.inl
      (prefixPumpable_of_aTAM H (P := P) (Q := Q) hcons hhead hpump)
  · exact Or.inr
      (fragile2HAM_of_aTAM H (P := P) (Q := Q) hcons hhead hfragile)

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (P : Tile.ATAM.Paths.TypedPath 2 H.glue.interactionLaw)
    (hP : H.PathProducible P)
    (hlarge :
      Tile.MRW20.ExtentAtLeast P.nodes 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.ExtentAtLeast P.nodes 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.PrefixPumpable P ∨ H.Fragile2HAM P :=
  Tile.MRW20.corollary_1_2_of_shieldLemma MRW20.lemma_3_1 H P hP hlarge
