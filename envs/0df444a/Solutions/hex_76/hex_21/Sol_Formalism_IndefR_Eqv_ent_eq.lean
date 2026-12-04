-- Prove2me | solution 1 for Formalism.IndefR.Eqv.ent_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:25:47.95347+00:00
-- url     : https://prove2.me/submissions/ab75141f-7d06-46ec-b18d-e63575832093

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Theorems.hex_d3.hex_04.Thm_Formalism_IndefR_Eqv_conj_entry
import Theorems.hex_b3.hex_d1.Thm_Formalism_DoubleCosetMeasures_P_GeneralLinearIntegersOpenCompact_conj_entry
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
theorem _root_.solution (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) (hgi : Stabs Λ g⁻¹)
    (M : ℕ) (j : Fin V.rank) (z : Fin V.rank → Lev.EAf D)
    (hgz : (g.val - 1) *ᵥ (fun i => β.val i j) = (M : Lev.EAf D) • z) (i : Fin V.rank)
    (hs : ((β⁻¹).val *ᵥ z) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    (yOf hF g hg hgi).val i j = (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)) i j +
      (M : Formalism.L2.Herm.intAf D.host.F D.host.E) * ⟨_, hs⟩ := by
  apply Subtype.ext
  have ht := conj_entry hF g M j z hgz i
  refine ht.trans ?_
  rw [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rfl
  · rfl
end Formalism.IndefR.Eqv
