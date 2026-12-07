-- Prove2me | solution 1 for GlobalTheory.CrysPrism.sd_sub_sdSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:28:37.910923+00:00
-- url     : https://prove2.me/submissions/4bdc810d-22ba-4d1f-ac1e-5ca183bbe83b

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_73.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerSeriesSubringEqGeneratorSet
import Theorems.hex_6e.hex_71.Thm_GlobalTheory_CrysPrism_sdSet_zero
import Theorems.hex_04.hex_1e.Thm_GlobalTheory_CrysPrism_sdSet_one
import Theorems.hex_7a.hex_9b.Thm_GlobalTheory_CrysPrism_sdSet_neg
import Theorems.hex_6a.hex_de.Thm_GlobalTheory_CrysPrism_sdSet_add
import Theorems.hex_cf.hex_22.Thm_GlobalTheory_CrysPrism_sdSet_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (t : Wq l a →ₐ[ℤ_[l]] O) (e : ℕ)
namespace GlobalTheory.CrysPrism
theorem _root_.solution : ∀ F ∈ Sd t K e, F ∈ SdSet t K e := by
  let S : Subring (ZMod a → K⟦X⟧) :=
    { carrier := SdSet t K e
      zero_mem' := sdSet_zero t e
      one_mem' := sdSet_one t e
      add_mem' := fun hF hG => sdSet_add t e hF hG
      mul_mem' := fun hF hG => sdSet_mul t e hF hG
      neg_mem' := fun hF => sdSet_neg t e hF }
  intro F hF
  exact (Subring.closure_le.2 (fun x hx => hx) : Sd t K e ≤ S) hF
end GlobalTheory.CrysPrism
