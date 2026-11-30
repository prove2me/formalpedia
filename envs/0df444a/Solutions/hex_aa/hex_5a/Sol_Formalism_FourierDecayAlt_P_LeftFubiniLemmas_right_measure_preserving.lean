-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.right_measure_preserving
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:13.659136+00:00
-- url     : https://prove2.me/submissions/1e0f5eeb-aa31-4722-bad6-97ff97929ef6

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_fc.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightCosetActionMeasurePreserving
import Theorems.hex_f2.hex_9f.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psiL_meas
import Theorems.hex_41.hex_c7.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_unipotent_measure_left_invariant
import Theorems.hex_6f.hex_fa.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_right_coset_action_measure_preserving
import Theorems.hex_a8.hex_ef.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rcAct_cont
import Theorems.hex_82.hex_cb.Thm_Formalism_FourierDecayAlt_P_B5_haar_ae
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_c5.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_muN
import Theorems.hex_b1.hex_8e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_det_norm_one
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_95.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_cont
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_49.hex_da.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution : RightMP := by
  intro k p ρ z' μj μ0' hH h1 hμ0
  have : IsFiniteMeasure μj := ⟨by rw [h1]; exact ENNReal.one_lt_top⟩
  have := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_muN (k := k) ρ
  have := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_muN (k := k) (p + ρ)
  have := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_RC (k := k) p ρ
  have : SigmaFinite (volume : Measure (G.UT p → ℂ)) := by rw [MeasureTheory.volume_pi]; infer_instance
  have : IsFiniteMeasure μ0' := by rw [hμ0]; infer_instance

  have s1 := measurePreserving_prodAssoc μj (D.muN k ρ) ((U.muRC k p ρ).prod (volume : Measure (G.UT p → ℂ)))

  set g : Mt k ρ → Mt k ρ × (U.RC k p ρ × (G.UT p → ℂ)) → U.RC k p ρ × ((G.UT p → ℂ) × Mt k ρ) :=
    fun h' w => (rcAct (Matrix.of h') w.2.1, (w.2.2, w.1)) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have : BorelSpace ((G.UT p → ℂ) × (Fin p → ℝ)) := Prod.borelSpace
    have : BorelSpace (U.RC k p ρ) := Prod.borelSpace
    have : BorelSpace (U.RC k p ρ × (G.UT p → ℂ)) := Prod.borelSpace
    have : BorelSpace (Mt k ρ × (U.RC k p ρ × (G.UT p → ℂ))) := Prod.borelSpace
    have : BorelSpace (Mt k ρ × (Mt k ρ × (U.RC k p ρ × (G.UT p → ℂ)))) := Prod.borelSpace
    have : BorelSpace ((G.UT p → ℂ) × Mt k ρ) := Prod.borelSpace
    have : BorelSpace (U.RC k p ρ × ((G.UT p → ℂ) × Mt k ρ)) := Prod.borelSpace
    have hc : Continuous (Function.uncurry g) := by
      refine Continuous.prodMk ?_ ?_
      · exact rcAct_cont.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      · exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd)
    exact hc.measurable
  have hae : ∀ᵐ h' ∂μj, Measure.map (g h') ((D.muN k ρ).prod ((U.muRC k p ρ).prod volume)) =
      (U.muRC k p ρ).prod ((volume : Measure (G.UT p → ℂ)).prod (D.muN k ρ)) := by
    filter_upwards [Formalism.FourierDecayAlt.P.B5.haar_ae hH] with h' hh'
    have hdet : ‖(Matrix.of h' : B.Mat k ρ).det‖ = 1 :=
      Formalism.FourierDecayAlt.P.HermitianFormFactor.det_norm_one (Formalism.FourierDecayAlt.P.Ux3.hpk_det k ρ) hh'.1
    have a1 := Measure.measurePreserving_swap (μ := D.muN k ρ) (ν := (U.muRC k p ρ).prod (volume : Measure (G.UT p → ℂ)))
    have a2 := measurePreserving_prodAssoc (U.muRC k p ρ) (volume : Measure (G.UT p → ℂ)) (D.muN k ρ)
    have a3 := (right_coset_action_measure_preserving k p ρ (Matrix.of h') hdet).prod
      (MeasurePreserving.id ((volume : Measure (G.UT p → ℂ)).prod (D.muN k ρ)))
    exact (a3.comp (a2.comp a1)).map_eq
  have s2 := (MeasurePreserving.id μj).skew_product hgm hae

  have hlev : MeasurePreserving (Formalism.FourierDecayAlt.P.PBM.levMt (k := k) p ρ rfl) μj μ0' :=
    ⟨(Formalism.FourierDecayAlt.P.PBM.levMt_cont p ρ rfl).measurable, hμ0.symm⟩
  have hN : MeasurePreserving (psiL k p ρ)
      ((U.muRC k p ρ).prod ((volume : Measure (G.UT p → ℂ)).prod (D.muN k ρ))) (D.muN k (p + ρ)) :=
    ⟨psiL_meas p ρ, (unipotent_measure_left_invariant k p ρ).symm⟩
  have s3 := hlev.prod hN
  exact s3.comp (s2.comp s1)
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
