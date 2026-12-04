-- Prove2me | solution 1 for Formalism.IndefR.FWT.formsExistAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:46:28.166988+00:00
-- url     : https://prove2.me/submissions/2bbc1616-d75b-4856-9983-dfe15ade7588

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_4c.hex_1b.Thm_Formalism_IndefR_FWT_hasB_nTop
import Theorems.hex_17.hex_34.Thm_Formalism_IndefR_FWT_rhoTie_topN
import Theorems.hex_fe.hex_4c.Thm_Formalism_IndefR_FWT_chiW_topN
import Theorems.hex_9a.hex_86.Thm_Formalism_IndefR_FWT_barTie_tieN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
namespace Formalism.IndefR.FWT
theorem _root_.solution (h : TieIn T R κ v₀) (hc : ChiVal R) : FormsExistAll T R κ v₀ :=
  ⟨tieN T R κ v₀ _ h (hasB_nTop T h.laws κ), rhoTie_topN T R κ v₀ _, barTie_tieN T R κ v₀ _ h _, chiW_topN T R κ v₀ _ hc⟩
end Formalism.IndefR.FWT
