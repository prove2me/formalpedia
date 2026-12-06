-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.dProd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:55:50.025318+00:00
-- url     : https://prove2.me/submissions/ff18a14c-7788-4ddf-8a65-d871d97ff018

import Mathlib
import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Theorems.hex_01.hex_f8.Thm_GlobalTheory_ThK_Dbl_euler_half
import Theorems.hex_6c.hex_76.Thm_ReciprocityTheory_Cheb_summable_absNorm_rpow_ideal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Classical
theorem solution : DProd := by
  intro F E _ _ _ _ _ n T
  choose d h1 h2 using fun i => euler_half (ι := {v : Pl F // v ∉ T}) (fun v => Ideal.absNorm v.1.asIdeal)
    (fun v => NumberField.HeightOneSpectrum.one_lt_absNorm v.1)
    (fun s hs => (ReciprocityTheory.Cheb.summable_absNorm_rpow_ideal F hs).comp_injective
      (HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective))
    (fun v => (if Nonempty (E →ₐ[F] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v.1) then 1 else -1) ^ (n - (i + 1)))
    (fun v => by split_ifs <;> simp) i
  exact ⟨fun z => ∏ i ∈ Finset.range n, d i z, DifferentiableOn.fun_finsetProd fun i _ => h1 i, fun z hz =>
    ⟨Finset.prod_ne_zero_iff.2 fun i _ => (h2 i z hz).1, hasProd_prod fun i _ => (h2 i z hz).2⟩⟩
