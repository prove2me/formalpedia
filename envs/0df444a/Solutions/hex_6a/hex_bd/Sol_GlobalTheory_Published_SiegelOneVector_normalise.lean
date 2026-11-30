-- Prove2me | solution 1 for GlobalTheory.Published.SiegelOneVector.normalise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:25:20.234409+00:00
-- url     : https://prove2.me/submissions/60391c1c-75c9-4909-975b-bd25296cb207

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_d6.hex_e0.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_59.hex_07.Thm_GlobalTheory_Mem_VolFin_finVol
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_Mem_Vol_fundamentalDomain_adelicUnitary
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelOneVector
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.Published.SiegelOneVector
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (μ : Measure (HA (AF F) σ J))
    (𝓕 : Set (HA (AF F) σ J)) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ) :
    μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤ ∧ ((μ 𝓕)⁻¹ • μ).IsHaarMeasure ∧
      IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 ((μ 𝓕)⁻¹ • μ) ∧ ((μ 𝓕)⁻¹ • μ) 𝓕 = 1 := by
  have h0 : μ 𝓕 ≠ 0 := ((GlobalTheory.Mem.Vol.fundamentalDomain_adelicUnitary F E σ M J μ hμ).2 𝓕 𝓕 h𝓕 h𝓕).2
  have h1 : μ 𝓕 ≠ ⊤ := (GlobalTheory.Mem.VolFin.finVol F E σ hCM M J hJ μ hμ 𝓕 h𝓕).ne
  refine ⟨h0, h1, Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0),
    h𝓕.mono Measure.smul_absolutelyContinuous, ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
end GlobalTheory.Published.SiegelOneVector
