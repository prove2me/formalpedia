-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:38:23.676194+00:00
-- url     : https://prove2.me/submissions/8d894728-7f6b-440b-abdb-769f7529ea6f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_Per_weierstrass_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]
namespace GlobalTheory.NL.WDiv
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [IsFractionRing O L] (S : Finset O) (hS : ∀ μ ∈ S, ¬ IsUnit (μ - 1))
    (ev : O → (PowerSeries O →ₐ[O] PowerSeries L))
    (hev : ∀ μ ∈ S, ∃ w : PowerSeries L, IsUnit w ∧
      ev μ PowerSeries.X = PowerSeries.C (algebraMap O L (μ - 1)) + PowerSeries.X * w)
    (k : ℕ) (a : PowerSeries O) (ha : ∀ μ ∈ S, PowerSeries.X ^ k ∣ ev μ a) :
    (∏ μ ∈ S, (1 + PowerSeries.X - PowerSeries.C μ)) ^ k ∣ a := by
  have h := (GlobalTheory.Per.weierstrass_test O L ↥S (fun μ => μ.1 - 1) (fun _ => k)
    (fun μ ν h => Subtype.ext (sub_left_injective h)) (fun μ => hS μ.1 μ.2) (fun μ => ev μ.1)
    (fun μ => hev μ.1 μ.2) a).1 (fun μ => ha μ.1 μ.2)
  rw [Finset.prod_pow, Finset.prod_coe_sort S (fun μ => PowerSeries.X - PowerSeries.C (μ - 1))] at h
  convert h using 3 with μ
  rw [map_sub, map_one]; ring
end GlobalTheory.NL.WDiv
