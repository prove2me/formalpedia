-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.eps_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:33:53.304788+00:00
-- url     : https://prove2.me/submissions/14357dbd-801d-4ac7-9a08-84d331d739af

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_b3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idemAt_eps
import Theorems.hex_60.hex_57.Thm_Formalism_IndefR_Fin_below_of_idemAt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
    (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) (he : e = ∑ PP ∈ P, es PP) {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hv : ∀ PP ∈ P, belowPl PP ≠ v) :
    (e + cA D e) * algebraMap (AF D.host.F) (AE D) (sA v 1) = 0 := by
  rw [he, map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_eq_zero fun PP hPP => ?_
  have h1 : es PP * phiE (belowPl PP) 1 = es PP := idemAt_eps (hes PP hPP)
  have h2 : es PP + cA D (es PP) = phiE (D := D) (belowPl PP) 1 := below_of_idemAt (hes PP hPP)
  have h3 : phiE (D := D) (belowPl PP) 1 * phiE v 1 = 0 := phiE_orth (hv PP hPP)
  change (es PP + cA D (es PP)) * phiE v 1 = 0
  rw [h2, h3]
end Formalism.IndefR.Fin.LevelGroupLemmas
