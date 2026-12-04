-- Prove2me | solution 1 for Formalism.IndefR.Eqv.map_res_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:16:26.831471+00:00
-- url     : https://prove2.me/submissions/bbf9daf9-ed22-476e-bc23-9220cc092e9a

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Theorems.hex_c8.hex_ff.Thm_Formalism_IndefR_Eqv_natCast_kP_eq_zero_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (PP : Formalism.L2.DIV.Pl D.host.E) (M : ℕ) (hP : ((M : 𝓞 D.host.E)) ∈ PP.asIdeal)
    (S : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)) :
    (RingHom.mapMatrix (Formalism.L2.DIV.resS D.host.F PP)) (1 + M • S) = 1 := by
  rw [map_add, map_one, map_nsmul, ← Nat.cast_smul_eq_nsmul (Formalism.L2.DIV.kP PP), natCast_kP_eq_zero_of_mem PP M hP, zero_smul,
    add_zero]
end Formalism.IndefR.Eqv
