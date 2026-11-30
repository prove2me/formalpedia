-- Prove2me | solution 1 for Formalism.L2.Pj.tauEmb_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:10:07.716739+00:00
-- url     : https://prove2.me/submissions/7ecf821d-fe90-4ee8-8fa1-93bbe8b79b75

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Theorems.hex_45.hex_b3.Thm_Formalism_FrobeniusOrbits_galE_mem_Psi_iff
import Theorems.hex_a1.hex_ce.Thm_Formalism_HC_HostAx_galE_mem_Psi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (t : D.what₂.Tau) :
    DV.tauEmb D t D.host.sqrtMinusD = D.host.φ₀ D.host.sqrtMinusD := by
  have h1 : D.host.galE
      (D.host.sigmaOf ((D.eTau t : D.R.Psi) : D.R.GG)) =
      ((D.eTau t : D.R.Psi) : D.R.GG) :=
    MulEquiv.apply_symm_apply _ _
  have hmem := (D.eTau t).2
  rw [← h1] at hmem
  exact congrArg D.host.φ₀ ((D.host.galE_mem_Psi_iff _).1 hmem)
end Formalism.L2.Pj
