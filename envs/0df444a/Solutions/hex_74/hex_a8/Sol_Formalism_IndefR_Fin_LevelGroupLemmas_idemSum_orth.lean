-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemSum_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:53:12.395738+00:00
-- url     : https://prove2.me/submissions/c6a7d8b6-0d13-4c8a-833f-0a8a0851a02c

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_66.hex_b3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemAt_eps
import Theorems.hex_44.hex_fa.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemSum_below_inj
import Theorems.hex_90.hex_9d.Thm_Formalism_IndefR_Fin_phiE_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) (he : e = ∑ PP ∈ P, es PP)
    (hc : e * cA D e = 0) {PP PP' : Formalism.L2.DIV.Pl D.host.E} (hPP : PP ∈ P) (hPP' : PP' ∈ P) (hne : PP ≠ PP') :
    es PP * es PP' = 0 := by
  have hv : belowPl PP ≠ belowPl PP' := fun hv => hne (idemSum_below_inj hes he hc hPP hPP' hv)
  calc es PP * es PP' = (es PP * phiE (belowPl PP) 1) * (es PP' * phiE (belowPl PP') 1) := by
        rw [idemAt_eps (hes PP hPP), idemAt_eps (hes PP' hPP')]
    _ = es PP * es PP' * (phiE (belowPl PP) 1 * phiE (belowPl PP') 1) := by ring
    _ = 0 := by rw [phiE_orth hv, mul_zero]
end Formalism.IndefR.Fin.LevelGroupLemmas
