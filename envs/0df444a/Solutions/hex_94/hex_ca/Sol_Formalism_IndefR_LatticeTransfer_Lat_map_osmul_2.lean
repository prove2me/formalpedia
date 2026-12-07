-- Prove2me | solution 2 for Formalism.IndefR.LatticeTransfer.Lat.map_osmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:03.884513+00:00
-- url     : https://prove2.me/submissions/c0ce0720-5abe-4fd4-9dcd-982a35d24595

import Mathlib
import Definitions.hex_90.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransfer
import Definitions.hex_f9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_MemSpanOfSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer Formalism.IndefR.LatticeTransfer.Lat
open Formalism.IndefR.TransferLatticeStatement Formalism.HN Formalism.IndefR.LatticeTransfer
variable {K : Type} [Field K] [NumberField K]
  {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]
theorem solution {W : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (p : V →ₗ[K] W) (d : 𝓞 K) (a : V) : p (d • a) = d • p a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
