-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ColDictPf.vpi_nontrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:53.386604+00:00
-- url     : https://prove2.me/submissions/1d57bdaf-9131-469e-b1e9-12c107c2aa5e

import Mathlib
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValC
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8a.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictValCPf
import Definitions.hex_e9.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ColDictPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace TensorProduct ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.ColDict
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {F : Formalism.L2.Forms.Forms0 D u} {Tr : Transport X u F}
  (G : TrFacts X Tr)
namespace Formalism.L2.SG.Pf.ColDictPf
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) : Nontrivial (X.Vpi u) := by
  have hloc : ∀ v, ∃ x : X.Vloc u v, x ≠ 0 := fun v => by
    have := (X.piLoc_type u v).1
    exact exists_ne 0
  choose x hx using hloc
  refine ⟨⟨X.tensU u x, 0, fun h => ?_⟩⟩
  have h1 := X.tensU_inner u x x
  rw [h, inner_zero_left] at h1
  exact (Finset.prod_ne_zero_iff.2 (fun v _ => inner_self_ne_zero.2 (hx v))) h1.symm
end Formalism.L2.SG.Pf.ColDictPf
