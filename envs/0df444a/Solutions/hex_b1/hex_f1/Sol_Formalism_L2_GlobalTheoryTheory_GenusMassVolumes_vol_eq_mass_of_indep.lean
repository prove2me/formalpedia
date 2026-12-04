-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.vol_eq_mass_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:28.03125+00:00
-- url     : https://prove2.me/submissions/bd36fdfe-c776-4b9e-9769-1d962747405c

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_1a.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardinalityOfBand
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Theorems.hex_26.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_vol_eq_of_indep
import Theorems.hex_3b.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_stdPos_sigOK
import Theorems.hex_d7.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_stdPos_rank
import Theorems.hex_30.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_stdPos_sig
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_of_class_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (n : ℕ) (hT : VolTie D) (hI : VolSigIndep D) (hC : ClassItemsAt D n)
    (W : HSpace D.host.E) (P Q : ℕ) (hW : W.SigOK) (hs : ∀ τ, W.sig τ = (P, Q)) (hrk : W.rank = n) :
    D.vol W = massI D n := by
  rw [vol_eq_of_indep D hT hI W (stdPos D n) P Q n 0 hW (stdPos_sigOK D n) hs (stdPos_sig D n)
    (by rw [hrk, stdPos_rank])]
  exact volume_mass_of_class_data D n hT hC.1 hC.2.1 hC.2.2 (stdPos D n) (stdPos_sigOK D n)
    (fun τ => by rw [stdPos_sig, stdPos_rank]) (stdPos_rank D n)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
