-- Prove2me | solution 1 for GlobalTheory.GLHaar.muG_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:51.397114+00:00
-- url     : https://prove2.me/submissions/50a00bcf-134c-470f-a641-916edf5d1206

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_c4.hex_2c.Thm_GlobalTheory_GLHaar_isOpenEmbedding_jG
import Theorems.hex_54.hex_4d.Thm_GlobalTheory_GLHaar_dL_jG_ne
import Theorems.hex_13.hex_66.Thm_GlobalTheory_GLHaar_measurable_rho
import Theorems.hex_4f.hex_c9.Thm_GlobalTheory_GLHaar_mE
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [MeasurableSpace (glG E a)] [BorelSpace (glG E a)] (ν : Measure (Lie E a)) [hν : ν.IsAddHaarMeasure]
namespace GlobalTheory.GLHaar
theorem _root_.solution : (muG ν : Measure (glG E a)).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  rw [muG, mE.comap_apply]
  intro h0
  rw [withDensity_apply_eq_zero' measurable_rho.aemeasurable] at h0
  have he : {x | rho x ≠ 0} ∩ jG '' U = jG '' U := by
    refine Set.inter_eq_right.2 ?_
    rintro _ ⟨y, _, rfl⟩
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 (dL_jG_ne y)))).ne'
  rw [he] at h0
  exact (isOpenEmbedding_jG.isOpenMap U hU).measure_ne_zero ν (hne.image _) h0
end GlobalTheory.GLHaar
