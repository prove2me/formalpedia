-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.clsOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:41:11.078889+00:00
-- url     : https://prove2.me/submissions/39d45bb2-fdd0-4646-9c22-539540c16220

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_cf.hex_a8.Thm_Formalism_MainNotions_G_KAat_isLatTup_of_bases
import Theorems.hex_19.hex_74.Thm_Formalism_MainNotions_G_KAat_IsCG_cls_eq
import Theorems.hex_98.hex_73.Thm_Formalism_MainNotions_G_KAat_cg_spec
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
variable {S} {e : D.what₂.LL →+* G.Kf}
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (H : ∀ β, S.Core e β) {a : G.comp} {L : G.P.Tup} {c : C.cls i} {γ₀ : GL (Fin (D.R.N i)) D.host.E}
    (h : IsCG S a L c γ₀) : clsOf H a L = c := by
  obtain ⟨β, a0, hc, g, κ₀, ha, hL, hγ, hpt⟩ := id h
  exact (cg_spec H a L (isLatTup_of_bases L g hL)).cls_eq H h
end Formalism.MainNotions.G.KAat
