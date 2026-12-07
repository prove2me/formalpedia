-- Prove2me | solution 1 for GlobalTheory.T.local_unitary_integral_ideles_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:30.722097+00:00
-- url     : https://prove2.me/submissions/20757a0c-aee2-4719-b0da-d792b972dfff

import Mathlib
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIntegralIdelesFactor
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIntegralIdelesFactorStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cf.hex_43.Thm_GlobalTheory_ThK_EulerUnr_integral_KAt_idelesAt_snd
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} {X : Spc F E n} (K : Subgroup (UA σ X.J)), IsClosed (K : Set (UA σ X.J)) → ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))), IsNormK K (evFin F v) μK → ∀ (μE : Measure (idelesAt E (evFin F v))), IsNormE E v μE → ∀ (g : UA σ X.J × (AE F E)ˣ → ℝ) (r : idelesAt E (evFin F v) → ℝ), (∀ k ∈ KAt K (evFin F v), ∀ (l : (AE F E)ˣ) (hl : l ∈ idelesAt E (evFin F v)), g (k, l) = r ⟨l, hl⟩) → ∫ q, g q ∂((μK.map Subtype.val).prod (μE.map Subtype.val)) = ∫ l, r l ∂μE := by
  first | exact @GlobalTheory.ThK.EulerUnr.integral_KAt_idelesAt_snd | exact GlobalTheory.ThK.EulerUnr.integral_KAt_idelesAt_snd | (intros; apply GlobalTheory.ThK.EulerUnr.integral_KAt_idelesAt_snd <;> assumption)
end _root_.GlobalTheory.T
