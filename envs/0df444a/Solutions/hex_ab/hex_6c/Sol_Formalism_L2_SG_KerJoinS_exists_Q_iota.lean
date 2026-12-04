-- Prove2me | solution 1 for Formalism.L2.SG.KerJoinS.exists_Q_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:32:19.912158+00:00
-- url     : https://prove2.me/submissions/16859fdc-c48a-478f-8d46-05af3a8897d3

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.ProjRows
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KerJoinS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.KerJoinS
theorem _root_.solution {D : D7} (hon : (D.what₂.V0 D.what₂.mu0).map (D.what₂.iota D.what₂.mu0) = ⊤) (x : D.what₂.EE) :
    ∃ q ∈ D.what₂.Qsp D.what₂.mu0, D.what₂.iota D.what₂.mu0 q = x := by
  have hx : x ∈ (D.what₂.V0 D.what₂.mu0).map (D.what₂.iota D.what₂.mu0) := by
    rw [hon]; exact Submodule.mem_top
  obtain ⟨p, hp, rfl⟩ := hx
  have hU : (D.what₂.Usp D.what₂.mu0).starProjection p ∈ D.what₂.Usp D.what₂.mu0 :=
    (D.what₂.Usp D.what₂.mu0).starProjection_apply_mem p
  have hU1 : (D.what₂.Usp D.what₂.mu0).starProjection p ∈ D.what₂.V0 D.what₂.mu0 := (Submodule.mem_inf.mp hU).1
  have hU2 : D.what₂.iota D.what₂.mu0 ((D.what₂.Usp D.what₂.mu0).starProjection p) = 0 :=
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp hU).2
  refine ⟨p - (D.what₂.Usp D.what₂.mu0).starProjection p, ?_, ?_⟩
  · show _ ∈ D.what₂.V0 D.what₂.mu0 ⊓ (D.what₂.Usp D.what₂.mu0)ᗮ
    exact Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ hp hU1,
      (D.what₂.Usp D.what₂.mu0).sub_starProjection_mem_orthogonal p⟩
  · rw [map_sub, hU2, sub_zero]
end Formalism.L2.SG.KerJoinS
