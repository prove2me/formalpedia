-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.Core.actE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:06.621746+00:00
-- url     : https://prove2.me/submissions/b6b4d251-0658-4020-9075-a55730bc9345

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
import Theorems.hex_5f.hex_fc.Thm_Formalism_L2_G_Cmp_castGL_symm_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
open Formalism.MainNotions.G.CmpJ.StepIn
namespace Formalism.MainNotions.G.CmpJ.StepIn
namespace Core
theorem _root_.solution {e : D.what₂.LL →+* G.Kf} {β : S.Ch} (H : S.Core e β) (a : S.cmpt β) (γ : ((S.charts.gat β).lev a).Γ) :
    ∃ g : GL (Fin (G.P.m + 1)) D.host.E, ∀ v, ((S.charts.gat β).lev a).act v γ = Matrix.GeneralLinearGroup.map ((S.loc β).iw v) g := by
  refine ⟨(castGL (S.loc β).rk D.host.E).symm ((S.loc β).B⁻¹ * (S.loc β).gamI a γ * (S.loc β).B), fun v => ?_⟩
  have h1 : ((S.charts.gat β).lev a).act v γ = bc ((S.loc β).iw v)
      ((castGL (S.loc β).rk D.host.E).symm ((S.loc β).B⁻¹ * (S.loc β).gamI a γ * (S.loc β).B)) := by
    rw [← castGL_symm_bc, ← H.actB a v γ, MulEquiv.symm_apply_apply]
    rfl
  rw [h1]
  apply Units.ext
  ext a b
  rfl
end Core
end Formalism.MainNotions.G.CmpJ.StepIn
