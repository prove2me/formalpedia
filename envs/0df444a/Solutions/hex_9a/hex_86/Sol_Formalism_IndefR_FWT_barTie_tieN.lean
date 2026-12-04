-- Prove2me | solution 1 for Formalism.IndefR.FWT.barTie_tieN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:35.423156+00:00
-- url     : https://prove2.me/submissions/fbcd42fd-cd93-42d8-95db-d17df2e2ed62

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_61.hex_3d.Thm_Formalism_IndefR_FWT_top_lift_vanishes_off_good_embeddings
import Theorems.hex_3d.hex_f7.Thm_Formalism_IndefR_FWT_jTop_bar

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
theorem _root_.solution (hl : TieIn T R κ v₀) (hb : ∀ i, HasB T.Q.c.F (Cu T κ i) (n i)) :
    BarTie (tieN T R κ v₀ n hl hb) := fun i σ hσ hV => by
  refine ⟨fun h => ?_, fun h => jL_eq_zero T R κ v₀ (n i) (top_lift_vanishes_off_good_embeddings T R κ v₀ hσ hV h)⟩
  obtain ⟨v, hv, h1⟩ := jTop_bar T R κ v₀ hσ hV h
  exact ⟨v, hv, fun f => (congrArg (evAt R i σ v) (jL_crdOr T R κ v₀ (hb i) σ f)).trans (h1 f)⟩
end Formalism.IndefR.FWT
