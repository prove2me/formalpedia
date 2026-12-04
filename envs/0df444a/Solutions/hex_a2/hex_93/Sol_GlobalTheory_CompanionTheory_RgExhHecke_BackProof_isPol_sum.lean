-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isPol_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:52:46.665586+00:00
-- url     : https://prove2.me/submissions/ae15aa43-9f97-4763-8822-3c41c8f60b78

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_41.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_add
import Theorems.hex_43.hex_35.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_const
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsPol_add
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution {ι : Type*} (s : Finset ι) (F : ι → ℂ → Module.End ℂ M) (h : ∀ i, IsPol (F i)) :
    IsPol fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPol_const 0
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
