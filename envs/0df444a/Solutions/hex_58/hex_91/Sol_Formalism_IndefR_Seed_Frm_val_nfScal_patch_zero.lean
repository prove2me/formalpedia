-- Prove2me | solution 1 for Formalism.IndefR.Seed.Frm.val_nfScal_patch_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:48.456222+00:00
-- url     : https://prove2.me/submissions/0ebac9fa-2b60-49ab-9688-97f17a57935f

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Theorems.hex_21.hex_99.Thm_Formalism_IndefR_Seed_Frm_nfScal_patch_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Seed.Frm
theorem _root_.solution (κ : ℕ → ℕ → D.host.E) (s : ℕ → D.host.E) (PP : Pl D.host.E)
    (hT : ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) (i : ℕ) :
    PP.valuation D.host.E (nfScal (patchK κ) (patchS s) 0 i) = 1 := by
  rw [nfScal_patch_zero]
  split_ifs
  · exact map_one _
  · rw [Valuation.map_neg, ← map_natCast (algebraMap (𝓞 D.host.E) D.host.E),
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    first
      | exact le_antisymm (PP.intValuation_le_one _)
          (not_lt.mp fun h => hT (Ideal.dvd_span_singleton.mp ((PP.intValuation_lt_one_iff_dvd _).mp h)))
      | exact le_antisymm (PP.intValuation_le_one _) (not_lt.mp fun h => hT ((PP.intValuation_lt_one_iff_mem _).mp h))
      | exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff PP _).mpr hT
end Formalism.IndefR.Seed.Frm
