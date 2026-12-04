-- Prove2me | solution 1 for Formalism.L2.G.finite_classSet_stepQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:03:45.103902+00:00
-- url     : https://prove2.me/submissions/993def51-6553-495f-ab1d-1df2e207d444

import Definitions.hex_00.hex_1c.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevFinIdxPI
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
import Theorems.hex_30.hex_5e.Thm_Formalism_L2_G_levFinIdx_stepQ
import Theorems.hex_4e.hex_fc.Thm_Formalism_L2_G_finite_classSet_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.G
theorem _root_.solution {R : Ranks} (sp : Spaces R F E) {gp : Fin 2 → ℕ} {T f i : ℕ} (hi : i ≤ R.m)
    {Q : Finset (HeightOneSpectrum (𝓞 F))} (lev : Formalism.L2.Herm.StepLevelQ sp.cm (sp.X i) gp T f Q)
    (hg : ∀ a, gp a ≠ 0) (hT : T ≠ 0) (hloc : LocIdxFin lev) :
    Finite (ClassSet (Formalism.L2.Herm.UFin sp.cm (sp.X i)) (lev.U.subgroupOf (Formalism.L2.Herm.UAf sp.cm (sp.X i)))) :=
  finite_classSet_step sp hi lev (levFinIdx_stepQ lev hg hT hloc)
end Formalism.L2.G
