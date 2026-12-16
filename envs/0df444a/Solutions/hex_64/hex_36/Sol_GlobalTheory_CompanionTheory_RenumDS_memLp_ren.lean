-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RenumDS.memLp_ren
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:40.660657+00:00
-- url     : https://prove2.me/submissions/f845ea92-4350-4983-8022-4a42254d2d60

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_CompanionTheory_RenumDS_continuous_ujRen
import Theorems.hex_1b.hex_ec.Thm_GlobalTheory_CompanionTheory_RenumDS_continuous_ujRen_symm
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_ff.hex_50.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_smul_def
import Theorems.hex_db.hex_fa.Thm_Formalism_L2_SG_Pf_G9_smul_def
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_Orb_HasOrbInt_smul_measure
import Theorems.hex_84.hex_04.Thm_GlobalTheory_Orb_IsCharFn_smul_measure
import Theorems.hex_b3.hex_d1.Thm_GlobalTheory_Orb_IsPseudoCoeff_smul_measure
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
open MeasureTheory
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RenumDS
theorem _root_.solution (ε : Fin n → Bool) (r : Equiv.Perm (Fin n)) {f : Formalism.REAL.UJ (ε ∘ r) → ℂ}
    (h : MemLp f 2 (Formalism.REAL.muG (ε ∘ r))) : MemLp (f ∘ ujRen ε r) 2 (Formalism.REAL.muG ε) := by
  let e := ujRen ε r
  have he := continuous_ujRen ε r
  have hes := continuous_ujRen_symm ε r
  let hm : Formalism.REAL.UJ ε ≃ₜ Formalism.REAL.UJ (ε ∘ r) := ⟨e.toEquiv, he, hes⟩
  haveI hH : (Measure.map e (Formalism.REAL.muG ε)).IsHaarMeasure := MulEquiv.isHaarMeasure_map (Formalism.REAL.muG ε) e he hes
  have hs := Measure.isMulLeftInvariant_eq_smul (Measure.map e (Formalism.REAL.muG ε)) (Formalism.REAL.muG (ε ∘ r))
  have h1 : MemLp f 2 (Measure.map e (Formalism.REAL.muG ε)) := by
    rw [hs, ENNReal.smul_def]
    exact h.smul_measure ENNReal.coe_ne_top
  exact (hm.measurableEmbedding.memLp_map_measure_iff).1 h1
end GlobalTheory.CompanionTheory.RenumDS
