-- Prove2me | solution 1 for GlobalTheory.SerStd.SeriesRatS.untw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:29:31.434578+00:00
-- url     : https://prove2.me/submissions/92db2af9-6521-4bba-8b90-305e6e4b80fc

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRatConstMul
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SerStd
namespace GlobalTheory.SerStd
namespace SeriesRatS
theorem _root_.solution (h : SeriesRatS) : UntwRatS := by
  intro D G _ _ Pl0 T0 A T _ R F κ v₀ a b c d e f g i hV hp hs gR cR cL hF u hu
  obtain ⟨ph, h1, h2⟩ := h D G Pl0 T0 A T R F κ v₀ a b c d e f g i hV hp hs gR cR cL hF u hu
  exact ⟨ph, h1, fun C hC s hs f hf w hw => (h2 C hC s hs f hf w hw).1⟩
end SeriesRatS
end GlobalTheory.SerStd
