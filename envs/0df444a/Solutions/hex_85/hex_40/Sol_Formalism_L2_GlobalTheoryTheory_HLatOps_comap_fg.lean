-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.comap_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:19:40.379266+00:00
-- url     : https://prove2.me/submissions/f4403382-0687-4f9f-a412-2fef1a3cc873

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_d5.hex_20.Thm_P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_map_comap_eq__ec8a9d336e89

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (f : W →ₗ[K] V) (hf : Function.Injective f)
    {L : Submodule (𝓞 K) V} (hL : L.FG) : (L.comap (f.restrictScalars (𝓞 K))).FG := by
  apply Submodule.fg_of_fg_map_injective (f.restrictScalars (𝓞 K)) hf
  rw [map_comap_eq']
  have hN : IsNoetherian (𝓞 K) L := isNoetherian_of_fg_of_noetherian L hL
  exact isNoetherian_submodule.mp hN _ inf_le_left
end Formalism.L2.GlobalTheoryTheory.HLatOps
