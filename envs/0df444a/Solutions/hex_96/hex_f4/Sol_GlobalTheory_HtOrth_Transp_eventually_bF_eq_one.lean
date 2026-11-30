-- Prove2me | solution 1 for GlobalTheory.HtOrth.Transp.eventually_bF_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:45.112288+00:00
-- url     : https://prove2.me/submissions/4f604250-910e-4ed2-9384-ad029ebd0844

import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicVectorSizeSeenOrthogonalSummandLe
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_AdelicU_eventually_absFin_le_one
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HtOrth GlobalTheory.HtOrth.Transp
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal
variable {D : D7}
namespace GlobalTheory.HtOrth.Transp
theorem _root_.solution {m n : ℕ} (Y : Matrix (Fin m) (Fin n) (AE D)) :
    ∀ᶠ v in Filter.cofinite, bF Y v = 1 := by
  have h : ∀ᶠ v in Filter.cofinite, ∀ p : Fin m × Fin n,
      absFin D.host.F v (compFin D.host.F D.host.E v (Y p.1 p.2)) ≤ 1 :=
    Filter.eventually_all.2 fun p => eventually_absFin_le_one D.host.F (Y p.1 p.2)
  refine h.mono fun v hv => ?_
  unfold bF
  exact max_eq_left (Finset.sup_le fun p _ => hv p)
end GlobalTheory.HtOrth.Transp
