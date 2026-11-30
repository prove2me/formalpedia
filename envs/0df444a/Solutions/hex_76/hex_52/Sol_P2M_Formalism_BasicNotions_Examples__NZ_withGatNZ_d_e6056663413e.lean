-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_withGatNZ_d_e6056663413e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:53:38.244439+00:00
-- url     : https://prove2.me/submissions/eb7ffbb4-a974-4b1f-bdb5-cbbf8165696a

import Definitions.hex_3a.hex_f8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevL
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Definitions.hex_b6.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevM
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField Formalism.MainNotions.Inhab
variable (D : D7) (h1 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = Fintype.card ((D.mem u).C.cls 0))
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (u w h) : ((withGatNZ D h1 rOf eOf bs).gat u w h).d = Fintype.card ((D.mem u).C.cls 0) := by
  classical
  exact gatNZ_d _ _ _ _ _ _
end Formalism.BasicNotions.Examples₂.NZ
