-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemSum_conj_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:05:17.112516+00:00
-- url     : https://prove2.me/submissions/427315ae-4f56-4e3f-a0a8-ddaee233bbc1

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Theorems.hex_8c.hex_a4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_idem_sum_zero
import Theorems.hex_45.hex_e7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isIdem_cA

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
    (hc : e * cA D e = 0) : ∀ PP ∈ P, ∀ PP' ∈ P, es PP * cA D (es PP') = 0 := by
  intro PP hPP PP' hPP'
  have hsum : ∑ x ∈ P ×ˢ P, es x.1 * cA D (es x.2) = 0 := by
    rw [Finset.sum_product]
    show ∑ x ∈ P, ∑ y ∈ P, es x * cA D (es y) = 0
    rw [← Finset.sum_mul_sum, ← map_sum, ← he, hc]
  refine idem_sum_zero (K := D.host.F) (P ×ˢ P) (fun x => es x.1 * cA D (es x.2)) ?_ hsum (PP, PP')
    (Finset.mem_product.2 ⟨hPP, hPP'⟩)
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  have h1 := (hes a ha).1.1
  have h2 := isIdem_cA (hes b hb).1.1
  show (es a * cA D (es b)) * (es a * cA D (es b)) = es a * cA D (es b)
  calc (es a * cA D (es b)) * (es a * cA D (es b)) = (es a * es a) * (cA D (es b) * cA D (es b)) := by ring
    _ = _ := by rw [h1, h2]
end Formalism.IndefR.Fin.LevelGroupLemmas
