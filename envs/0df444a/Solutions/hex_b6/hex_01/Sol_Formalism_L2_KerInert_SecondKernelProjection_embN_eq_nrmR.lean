-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelProjection.embN_eq_nrmR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:13:04.505482+00:00
-- url     : https://prove2.me/submissions/079a2f8a-8223-4135-adc9-32c56e2d00c1

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
open Formalism.BasicNotions Formalism.MainNotions.G.CmpJ Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m}
  {G : GAtP p}
namespace Formalism.L2.KerInert.SecondKernelProjection
theorem _root_.solution (S : StepIn M i hi G) (β : S.Ch) (x : (M.lat i).V) : S.embN β x = nrmR S β (M.emb i x) := rfl
end Formalism.L2.KerInert.SecondKernelProjection
