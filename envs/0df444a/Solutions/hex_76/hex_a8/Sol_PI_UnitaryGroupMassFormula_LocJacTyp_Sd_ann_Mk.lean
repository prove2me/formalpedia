-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.ann_Mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:33:00.515644+00:00
-- url     : https://prove2.me/submissions/5e8bbbf8-2eb2-48ee-9b0b-a1ecd6a90ed2

import Mathlib
import Definitions.hex_5c.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_DiagonalPhaseFirstVector
import Definitions.hex_7a.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_IsCompactDbox
import Theorems.hex_11.hex_44.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_coe_Mk
import Theorems.hex_a6.hex_9d.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_ann_obox
import Theorems.hex_d9.hex_ed.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_chi_smul
import Theorems.hex_f6.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_piu_ne
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution (ι : Type) [Fintype ι] (k : ℕ) :
    ann (chi (E := E) v ψ ι) (Mk (E := E) v ι k) =
      (fun y => (piu v ^ k)⁻¹ • y) ⁻¹' Dbox (E := E) v ψ ι := by
  have hpk : piu v ^ k ≠ 0 := pow_ne_zero k (piu_ne v)
  rw [← ann_obox]
  ext y
  simp only [Set.mem_preimage, ann, Set.mem_setOf_eq, coe_Mk]
  constructor
  · intro hy x hx
    have := hy ((piu v ^ k)⁻¹ • x) (by simpa [smul_smul, mul_inv_cancel₀ hpk] using hx)
    rwa [chi_smul] at this
  · intro hy x hx
    have := hy (piu v ^ k • x) hx
    rwa [chi_smul, smul_smul, mul_inv_cancel₀ hpk, one_smul] at this
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
