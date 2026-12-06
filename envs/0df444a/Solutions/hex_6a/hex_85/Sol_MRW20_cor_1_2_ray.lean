-- Prove2me | solution 1 for MRW20.cor_1_2_ray
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-14T02:02:01.396717+00:00
-- url     : https://prove2.me/submissions/4d96e732-bfb7-428f-955c-298572f0f3d4

import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_14.hex_9f.Def_Tile_ATAM_Transport2D
import Definitions.hex_47.hex_58.Def_Tile_MRW20_Transport
import Definitions.hex_e8.hex_a0.Def_Tile_TwoHAM_Basic
import Definitions.hex_63.hex_5d.Def_Tile_MRW20_Main
import Definitions.hex_ac.hex_a9.Def_Tile_MRW20_Theorem46
import Definitions.hex_b9.hex_1b.Def_Tile_MRW20_Corollary12
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Theorems.hex_ec.hex_8a.Thm_MRW20_lemma_3_1
import Theorems.hex_88.hex_c4.Thm_MRW20_cor_1_2

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.MRW20.Transport
section

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D

open ATAM.Transport2D.LatticeSymmetry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A ray extent witness is already a witness in one finite prefix (P8-2 Step 10). -/
theorem RayExtentAtLeast.prefixPath {PortState : Type*} {law : Model.InteractionLaw PortState}
    {R : TypedRay d law} {i : Fin d} {H : ℤ} (h : RayExtentAtLeast R i H) :
    ∃ N, ExtentAtLeast (R.prefixPath N).nodes i H := by
  rcases h with ⟨u, v, h⟩
  refine ⟨max u v, R.node u, ?_, R.node v, ?_, h⟩ <;>
    simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
  · exact ⟨u, by omega, rfl⟩
  · exact ⟨v, by omega, rfl⟩

namespace Example

open ATAM.Paths.Example

end Example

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

end System

end TwoHAM

namespace ATAM

namespace Paths

namespace TypedPath

variable {d : ℕ} {PortState : Type*}
  {law : Model.InteractionLaw PortState}

end TypedPath

end Paths

end ATAM

namespace MRW20

variable {Label : Type*} [DecidableEq Label]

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
    H.PrefixPumpable P ∨ H.Fragile2HAM P :=
  _root_.MRW20.cor_1_2 H P hP hlarge

/-- A prefix conflict is a ray conflict with unchanged representative,
translation vector, and root at ray node zero. -/
theorem rayFragile2HAM_of_prefix
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (k : ℕ)
    (hfragile : H.Fragile2HAM (R.prefixPath k)) :
    H.RayFragile2HAM R := by
  rcases hfragile with ⟨A, hA, α, hclass, v, hroot, hc⟩
  have hhead : (R.prefixPath k).head = R.node 0 := by
    rw [TypedPath.head_eq_getElem]
    simp [TypedRay.prefixPath_nodes]
  refine ⟨A, hA, α, hclass, v, ?_, ?_⟩
  · simpa only [hhead] using hroot
  · rcases hc with ⟨z, hz, t, ht, hne⟩
    change z ∈ (R.prefixPath k).nodes.map (Node.translate v) at hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [TypedRay.prefixPath_nodes] at hw
    rcases List.mem_map.mp hw with ⟨n, hn, rfl⟩
    exact ⟨n, t, ht, hne⟩

/-- The ray-source corollary follows from one prefix containing both
extent witnesses; the production meaning remains finite-prefix production. -/
theorem corollary_1_2_ray_of_shieldLemma
    (shieldLemma : ShieldLemmaStatement Label)
    (H : TwoHAM.System 2 Label)
    (R : TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      RayExtentAtLeast R 0 ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R := by
  obtain ⟨k, hk⟩ :
      ∃ k,
        ExtentAtLeast (R.prefixPath k).nodes 0
            ((corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        ExtentAtLeast (R.prefixPath k).nodes 1
            ((corollary12Bound H.tileSet.card : ℤ) - 1) := by
    rcases hlarge with hx | hy
    · obtain ⟨k, hk⟩ := hx.prefixPath
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := hy.prefixPath
      exact ⟨k, Or.inr hk⟩
  rcases corollary_1_2_of_shieldLemma
      shieldLemma H (R.prefixPath k) (hR k) hk with hpump | hfragile
  · exact Or.inl ⟨k, hpump⟩
  · exact Or.inr (rayFragile2HAM_of_prefix H R k hfragile)

end MRW20

end Tile



end

theorem solution.{u} {Label : Type u} [DecidableEq Label]
    (H : Tile.TwoHAM.System 2 Label)
    (R : Tile.ATAM.Paths.TypedRay 2 H.glue.interactionLaw)
    (hR : H.PrefixRayProducible R)
    (hlarge :
      Tile.MRW20.RayExtentAtLeast R 0 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1) ∨
        Tile.MRW20.RayExtentAtLeast R 1 ((Tile.MRW20.corollary12Bound H.tileSet.card : ℤ) - 1)) :
    H.RayPrefixPumpable R ∨ H.RayFragile2HAM R :=
  Tile.MRW20.corollary_1_2_ray_of_shieldLemma MRW20.lemma_3_1 H R hR hlarge
