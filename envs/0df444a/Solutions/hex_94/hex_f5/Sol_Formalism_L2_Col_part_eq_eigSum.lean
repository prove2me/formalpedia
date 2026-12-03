-- Prove2me | solution 1 for Formalism.L2.Col.part_eq_eigSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:46.822698+00:00
-- url     : https://prove2.me/submissions/9a4ab6fc-8fed-405c-b5f3-dc4b364863db

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_7f.hex_e3.Thm_Formalism_L2_Col_W_pt_eq_eigAt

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
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}
variable [IsLocalRing O]
namespace Formalism.L2.Col
theorem _root_.solution (hc : PairComm op) (𝔪 : Ideal (hAlg O op)) :
    part (hAlg O op) 𝔪 = eigSum op fun x => ∃ ψ : hAlg O op →ₐ[O] O, sysOf ψ = x ∧ cls ψ = 𝔪 := by
  apply le_antisymm
  · refine iSup₂_le fun ψ hψ => ?_
    rw [W_pt_eq_eigAt hc]
    exact eigAt_le_eigSum ⟨ψ, rfl, hψ⟩
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨ψ, rfl, hψ⟩ := hx
    rw [← W_pt_eq_eigAt hc]
    exact le_iSup₂_of_le (f := fun (ψ : hAlg O op →ₐ[O] O) (_ : cls ψ = 𝔪) => W (hAlg O op) (pt ψ))
      ψ hψ le_rfl
end Formalism.L2.Col
