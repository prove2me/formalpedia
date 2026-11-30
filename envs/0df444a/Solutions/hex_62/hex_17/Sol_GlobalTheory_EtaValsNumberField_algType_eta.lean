-- Prove2me | solution 1 for GlobalTheory.EtaValsNumberField.algType_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:47:37.452588+00:00
-- url     : https://prove2.me/submissions/fa1ac825-80fd-43a6-b180-f93b61496798

import Mathlib
import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_13.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_AlgValsFinMain
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNumberFieldValuesInEtaCharHalfTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
noncomputable section
open GlobalTheory GlobalTheory.EtaValsNumberField
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.EtaValsNumberField
theorem _root_.solution : ∃ m : (H.E →+* ℂ) → ℤ, ∀ k : H.Eˣ,
    (∏ g, (embPsi H g (k : H.E) / ((‖embPsi H g (k : H.E)‖ : ℝ) : ℂ)) ^ (1 : ℤ)) *
      ∏ φ : H.E →+* ℂ, ((‖φ (k : H.E)‖ : ℝ) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) = ∏ φ : H.E →+* ℂ, φ (k : H.E) ^ m φ := by
  set bij := embEquiv H
  let g : R.Psi ⊕ R.Psi → ℤ := fun x => Sum.elim (fun _ => 1) (fun _ => 0) x
  refine ⟨fun ψ => g (bij.symm ψ), fun k => ?_⟩
  have hR : ∏ ψ : H.E →+* ℂ, ψ (k : H.E) ^ g (bij.symm ψ) = ∏ x : R.Psi ⊕ R.Psi, (bij x) (k : H.E) ^ g x :=
    (Fintype.prod_equiv bij _ _ fun x => by rw [Equiv.symm_apply_apply]).symm
  have hL : ∏ ψ : H.E →+* ℂ, ((‖ψ (k : H.E)‖ : ℝ) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) =
      ∏ x : R.Psi ⊕ R.Psi, ((‖bij x (k : H.E)‖ : ℝ) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) :=
    (Fintype.prod_equiv bij _ _ fun x => rfl).symm
  rw [hR, hL, Fintype.prod_sum_type, Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  set z := embPsi H τ (k : H.E) with hzdef
  have hz : z ≠ 0 := (map_ne_zero _).2 k.ne_zero
  have hn : (((‖z‖ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  show (z / ((‖z‖ : ℝ) : ℂ)) ^ (1 : ℤ) * ((((‖z‖ : ℝ) : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) *
    (((‖starRingEnd ℂ z‖ : ℝ) : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ)) = z ^ (1 : ℤ) * (starRingEnd ℂ z) ^ (0 : ℤ)
  rw [Complex.norm_conj, ← Complex.cpow_add _ _ hn]
  norm_num
  rw [div_mul_cancel₀ _ hn]
end GlobalTheory.EtaValsNumberField
