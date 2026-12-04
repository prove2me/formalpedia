-- Prove2me | solution 1 for Formalism.IndefR.FWT.top_lift_vanishes_off_good_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:45:29.439226+00:00
-- url     : https://prove2.me/submissions/64b61b20-25b7-4ee4-b498-f14c69d8201f

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist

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
variable (T : CoreJ D)
variable [Algebra T.Q.c.F D.what₂.LL]
variable (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace Formalism.IndefR.FWT
theorem _root_.solution {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (hσ : ¬ GoodEmb T.Q.c (res T σ))
    (hV : T.V ((i : ℕ) + 1) (resC T σ) = Wc D i) (h : ¬ JEvBarAt T R κ i σ hV) : jTop T R κ v₀ i σ = 0 := by
  rw [jTop, if_neg hσ, dif_neg fun h' => h h'.choose_spec]
end Formalism.IndefR.FWT
