-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.gIdx_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:21:07.001896+00:00
-- url     : https://prove2.me/submissions/5b703198-2323-45ce-b7d9-48f75a1dd3cc

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_6b.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_of_le
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_swap
import Theorems.hex_a6.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_add
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_gIdx_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {W : Type} [AddCommGroup W]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution (Λ : AddSubgroup W) (M a : W →+ W) (hM : Function.Injective M)
    (hc : ∀ x, a (M x) = M (a x)) (h2 : Λ.map a ≤ Λ) (i2 : (Λ.map a).relIndex Λ ≠ 0)
    (h3 : Λ.map (a.comp M) ≤ Λ) (i3 : (Λ.map (a.comp M)).relIndex Λ ≠ 0) :
    gIdx (Λ.map M) Λ =
      Real.log (((Λ.map a).relIndex Λ : ℕ) : ℝ) - Real.log (((Λ.map (a.comp M)).relIndex Λ : ℕ) : ℝ) := by
  have hcomm : Λ.map (a.comp M) = (Λ.map a).map M := by
    rw [AddSubgroup.map_map]
    congr 1
    ext x
    simp [hc]
  have hsub : Λ.map (a.comp M) ≤ Λ.map M := by
    rw [hcomm]
    exact AddSubgroup.map_mono h2
  have iB : (Λ.map (a.comp M)).relIndex (Λ.map M) = (Λ.map a).relIndex Λ := by
    rw [hcomm]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hM
  have h3' : (Λ.map a).map M ≤ Λ := by
    rw [← hcomm]
    exact h3
  rw [gIdx_add (B := Λ.map (a.comp M))
    (by rw [AddSubgroup.relIndex_eq_one.mpr hsub]; exact one_ne_zero) (by rw [iB]; exact i2) i3
    (by rw [AddSubgroup.relIndex_eq_one.mpr h3]; exact one_ne_zero)]
  rw [hcomm, gIdx_map M hM, gIdx_of_le h2, gIdx_swap, gIdx_of_le h3']
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
