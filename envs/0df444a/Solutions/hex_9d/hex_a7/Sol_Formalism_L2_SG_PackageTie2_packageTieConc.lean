-- Prove2me | solution 1 for Formalism.L2.SG.PackageTie2.packageTieConc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:51:12.370679+00:00
-- url     : https://prove2.me/submissions/af345cfc-d10e-4888-bbd6-6451a3d70517

import Mathlib
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PackageTie2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
namespace Formalism.L2.SG.PackageTie2
theorem _root_.solution (D : D7) (L : SizeData₂ D) : ParametersTermRelations D L := by
  intro hb hIso X Y hF hI u u' _ hDu hDu' hKE hAC hId hdeg hNT hSz
  obtain ⟨hI⟩ := hI
  obtain ⟨ι, _, G, de, T, du, du', ⟨_, hdu, hdu', hDs⟩, hK0⟩ := hSz
  have h1 : L.hsSq u u' = ‖(Y.tO u u').K0‖ ^ 2 := by
    rw [hNT hDu hDu' hKE hAC hId hdeg]
    exact hIso D.s (sOf hF) hI u u'
  rw [h1]
  rw [hDs, hdu, hdu'] at hK0
  have hbpow : L.sc.b ^ (-(6 : ℝ)) = (L.sc.b ^ 6)⁻¹ := by
    rw [Real.rpow_neg hb, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hbpow]
  exact hK0.trans_eq (by ring)
end Formalism.L2.SG.PackageTie2
