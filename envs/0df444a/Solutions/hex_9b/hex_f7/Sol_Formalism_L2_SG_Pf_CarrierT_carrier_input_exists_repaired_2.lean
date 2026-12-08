-- Prove2me | solution 2 for Formalism.L2.SG.Pf.CarrierT.carrier_input_exists_repaired
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:19:18.777246+00:00
-- url     : https://prove2.me/submissions/3f70530d-1101-4580-8f09-5f3b57cae5dc

import Mathlib
import Definitions.hex_b1.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsBuilt
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_d0.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopPSD
import Definitions.hex_14.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsRepaired
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_86.Thm_Formalism_FourierDecayAlt_P_level_form_sesquilinear_moderate
import Theorems.hex_15.hex_a7.Thm_Formalism_FourierDecayAlt_P_levels_of_built_setting
import Theorems.hex_c0.hex_f0.Thm_Formalism_FourierDecayAlt_P_positive_density_moderate_growth
import Theorems.hex_49.hex_8e.Thm_Formalism_FourierDecayAlt_P_radial_measure_is_haar
import Theorems.hex_fe.hex_e7.Thm_Formalism_FourierDecayAlt_P_radial_module_form
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_real_inputs_closed_model_place_two
import Theorems.hex_aa.hex_5e.Thm_Formalism_FourierDecayAlt_P_slices_finite_regularity_built
import Theorems.hex_d3.hex_b0.Thm_Formalism_FourierDecayAlt_P_theorem_P_module_moderate_growth
import Theorems.hex_e7.hex_d4.Thm_Formalism_FourierDecayAlt_P_top_positive_semidefinite
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_30.hex_86.Thm_Formalism_L2_SG_Pf_CarrierT_isBuilt_of_builtPlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierT
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCMT2
namespace Formalism.L2.SG.Pf.CarrierT
theorem _root_.solution (hPA : Formalism.FourierDecayAlt.P5.ThmPActual)
    (hLEM : Formalism.FourierDecayAlt.MA.LemmaEModel) (hMP : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2)
    (hBB : Formalism.FourierDecayAlt.KB.BuiltBounds2) (Cb : ℝ) :
    ∃ C₆ Cc C₄ : ℝ, 0 < C₆ ∧ 1 ≤ C₄ ∧ ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (sc : ℝ)
      (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (FdN FdN' : Set X.B.I.Ginf)
      (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
      (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (jn CA : ℝ)
      (G0 : Formalism.FourierDecayAlt.Sz.Glob (InfinitePlace D.host.E)) (de de' : ℕ → ℝ) (l : ℕ),
      CarrierDataBound X u u' sc i0 i0' FdN FdN' νq jn CA G0 de de' l C₆ Cc Cb →
      CarrierInput X u u' sc i0 i0' FdN FdN' νq δ M C₄ jn CA G0 de de' l := by
  obtain ⟨C₆, Cc, C₄, hC6, hC4, hmain⟩ := Formalism.FourierDecayAlt.P.real_inputs_closed_model_place_two hPA Formalism.FourierDecayAlt.P.radial_module_form
    Formalism.FourierDecayAlt.P.positive_density_moderate_growth Formalism.FourierDecayAlt.P.level_form_sesquilinear_moderate Formalism.FourierDecayAlt.P.theorem_P_module_moderate_growth
    Formalism.FourierDecayAlt.P.radial_measure_is_haar hLEM Formalism.FourierDecayAlt.P.levels_of_built_setting Formalism.FourierDecayAlt.P.slices_finite_regularity_built hMP Formalism.FourierDecayAlt.P.top_positive_semidefinite
    hBB Cb
  refine ⟨C₆, Cc, C₄, hC6, hC4, fun D X u u' sc i0 i0' FdN FdN' νq δ M jn CA G0 de de' l hD => ?_⟩
  haveI : IsCMField D.host.E := instCMT2 D
  obtain ⟨Wp, Wq, i1, i2, i3, i4, i5, i6, S, p, f, χ, A₀, c, τ, Q, Qi, eP, eQ, hCA, hG, hde, hde', hl,
    hComp, hB, hSB, hc, hcut, hVt, hBF, hBase, hTop, hVJ, hE⟩ := hD
  letI := i1; letI := i2; letI := i3; letI := i4; letI := i5; letI := i6
  obtain ⟨L, j, lam, Cm, σ, hM, hRI⟩ := hmain D.host.E Wp Wq S p f χ A₀ c _
    (VtPt X u u' sc i0 i0' FdN FdN' νq) hB hSB hc hcut hVt
  refine ⟨Wp, Wq, i1, i2, i3, i4, i6, S, Formalism.FourierDecayAlt.KB.plT S p, f, χ, Formalism.FourierDecayAlt.KB.plν S p, Formalism.FourierDecayAlt.KB.plm S p,
    Formalism.FourierDecayAlt.KB.plTop S p, A₀, τ, Q, Qi, eP, eQ, hCA, hG, hde, hde', hl, hComp, isBuilt_of_builtPlace hB, hBF, hBase, hTop,
    hVJ, ?_⟩
  unfold Formalism.L2.SG.DataInst.dOf
  rw [← hE L j lam Cm σ hM]
  exact hRI _ _ _ _
end Formalism.L2.SG.Pf.CarrierT
