-- Prove2me | solution 1 for Formalism.IndefR.FWT.FWTie.jK_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:16.949867+00:00
-- url     : https://prove2.me/submissions/b78442f6-5635-44c5-a374-3fa4dee4e7ce

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_c4.hex_26.Thm_Formalism_IndefR_FWT_FWTie_jEvExists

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
variable {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace Formalism.IndefR.FWT
namespace FWTie
theorem _root_.solution (t : FWTie T R κ v₀) (ht : t.Evaluates) (h : EvInj T R v₀) {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ}
    (hσ : GoodEmb T.Q.c (res T σ)) (hV : T.V ((i : ℕ) + 1) (res T σ) = Wc D i) : t.jK i σ = jTop T R κ v₀ i σ :=
  LinearMap.ext fun f => h i σ hσ ((ht i σ hσ hV f).trans (jTop_good T R κ v₀ hσ hV (t.jEvExists ht i σ hσ hV) f).symm)
end FWTie
end Formalism.IndefR.FWT
