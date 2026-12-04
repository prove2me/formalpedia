-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.two_not_mem_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:56:39.52049+00:00
-- url     : https://prove2.me/submissions/c83113a1-a77a-40fd-b440-f69bd9ce807f

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Theorems.hex_d2.hex_20.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_algebraMap_AE_eq_zero
import Theorems.hex_41.hex_7e.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sA_one_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a3.hex_3f.Thm_Formalism_IndefR_Fin_placeIdem_eq
import Theorems.hex_2f.hex_7e.Thm_Formalism_IndefR_Fin_twoSplitIdem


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
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)}
    (hin : ∀ e, IsSplitIdem D e → e * algebraMap (AF D.host.F) (AE D) (sA v 1) = 0) : (2 : 𝓞 D.host.F) ∉ v.asIdeal := by
  intro h2
  obtain ⟨e, ε, hs, hε, hse⟩ := twoSplitIdem D v h2
  rw [placeIdem_eq hε] at hse
  have h0 := hin e hs
  rw [← hse] at h0
  have he0 : e = 0 := by
    have : e * (e + cA D e) = e := by rw [mul_add, hs.1, hs.2.1, add_zero]
    rw [← this, h0]
  rw [he0, map_zero, add_zero] at hse
  exact sA_one_ne_zero v (algebraMap_AE_eq_zero hse.symm)
end Formalism.IndefR.Fin.LevelGroupLemmas
