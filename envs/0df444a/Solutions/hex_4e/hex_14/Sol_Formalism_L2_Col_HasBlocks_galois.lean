-- Prove2me | solution 1 for Formalism.L2.Col.HasBlocks.galois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:46:04.195987+00:00
-- url     : https://prove2.me/submissions/89a7dd5d-6266-4d26-9195-97968484b5c1

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_8e.hex_9b.Thm_Formalism_L2_Col_HasBlocks_map_of_fixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V Pl : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.L2.Col
namespace HasBlocks
theorem _root_.solution {K L : Type} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) {n : ℕ} {q : Pl → ℕ}
    {t : ℕ} {bl : List (Pl → K)} {x : Pl × ℕ → L}
    (h : HasBlocks n q t (bl.map fun ν P => algebraMap K L (ν P)) x) :
    HasBlocks n q t (bl.map fun ν P => algebraMap K L (ν P)) fun i => σ (x i) := by
  refine HasBlocks.map_of_fixed (σ : L →+* L) ?_ h
  intro ν hν P
  obtain ⟨ν', _, rfl⟩ := List.mem_map.1 hν
  exact σ.commutes (ν' P)
end HasBlocks
end Formalism.L2.Col
