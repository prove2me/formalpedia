-- Prove2me | solution 1 for GlobalTheory.SumWCompare.petOrth_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:35:32.130825+00:00
-- url     : https://prove2.me/submissions/7b249d31-0f92-43df-8a9c-1c56fa57539c

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_ab.hex_b9.Thm_GlobalTheory_SumWCompare_exists_haar
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_1b.hex_1e.Thm_GlobalTheory_FundDomDiscrete_exists_fundDom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
namespace GlobalTheory.SumWCompare
theorem _root_.solution {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (T T' : MMap M) :
    GoodReductionModelReading.PetOrth M T T' ↔ ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), μ.IsHaarMeasure →
      IsFundamentalDomain (GQ V) 𝓕 μ → IsMultIP M μ 𝓕 T T' 0 :=
  ⟨fun h μ 𝓕 hμ h𝓕 => (h.2 μ hμ).2 𝓕 h𝓕, fun h => ⟨exists_haar V, fun μ hμ =>
    ⟨GlobalTheory.FundDomDiscrete.exists_fundDom D V μ hμ, fun 𝓕 h𝓕 => h μ 𝓕 hμ h𝓕⟩⟩⟩
end GlobalTheory.SumWCompare
