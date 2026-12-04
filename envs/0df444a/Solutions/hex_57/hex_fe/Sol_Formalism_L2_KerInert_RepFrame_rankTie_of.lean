-- Prove2me | solution 1 for Formalism.L2.KerInert.RepFrame.rankTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:18:45.050288+00:00
-- url     : https://prove2.me/submissions/1770b759-a112-4dba-afd7-eb96a68658c8

import Definitions.hex_32.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepFrame
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Theorems.hex_81.hex_be.Thm_Formalism_L2_KerInert_RepFrame_rank_of_locBasis
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (D : D7)
    (large₂ : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj j).m + 1) → D.host.E))
    (Lg' : ∀ j, X.Lt j → X.Lt (j + 1) → Submodule (𝓞 D.host.E) (Fin ((X.Pj (j + 1)).m + 1) → D.host.E))
namespace Formalism.L2.KerInert.RepFrame
theorem _root_.solution (hadm : ∀ j (L0 : X.Lt j), L0 ∈ Formalism.L2.G.Pend.repOf X.Lv hfin j → ∀ La' : X.Lt (j + 1),
      (X.Pj (j + 1)).IsLatTup La'.2 → Formalism.MainNotions.TaylorLogMetric.admitted D _ _ (large₂ j L0 La') (Lg' j L0 La')) :
    RankTie X hfin D large₂ Lg' :=
  fun j L0 hL0 La' hLa' _ b hb =>
    rank_of_locBasis _ _ (hadm j L0 hL0 La' hLa').2.2.1 (hadm j L0 hL0 La' hLa').2.2.2 b hb
end Formalism.L2.KerInert.RepFrame
