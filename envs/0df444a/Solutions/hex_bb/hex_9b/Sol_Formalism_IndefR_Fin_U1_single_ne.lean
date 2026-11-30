-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.single_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:53:23.117766+00:00
-- url     : https://prove2.me/submissions/b5e476dc-093c-4617-bc67-3790a878e1c2

import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_eb.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSplitIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
attribute [local instance] Classical.propDecidable
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution {v w : HeightOneSpectrum (𝓞 F)} (t : v.adicCompletion F) (h : w ≠ v) : single v t w = 0 := by
  show Pi.single v t w = 0
  exact Pi.single_eq_of_ne h t
end Formalism.IndefR.Fin.U1
