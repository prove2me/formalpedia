-- Prove2me | solution 1 for GlobalTheory.DblDatum.vol_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:31.617528+00:00
-- url     : https://prove2.me/submissions/f42d9edd-f28e-4cfa-9e35-0916ef9796af

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeCartanInvolutionStatement
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDoubledSpaceStatement
import Definitions.hex_ca.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSettingStatement
import Definitions.hex_ff.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitianStatement
import Definitions.hex_dd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPolarizedDataIntegralStatement
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
import Definitions.hex_68.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicUnitaryIntegralConverges
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingSeesawPolynomialData
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_4f.hex_79.Thm_GlobalTheory_DefDoubling_countable_ratU
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_53.hex_14.Thm_GlobalTheory_ThK_DefCovol_of_compact_cover
import Theorems.hex_52.hex_69.Thm_GlobalTheory_ThK_DefDcoset_cocompact_of_aniso
import Theorems.hex_68.hex_39.Thm_GlobalTheory_ThK_LiftContDef_cocompact_of_aniso
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_69.hex_8d.Thm_GlobalTheory_UnitaryAdelicTop_lcsc_UA
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU
import Theorems.hex_63.hex_68.Thm_GlobalTheory_UnitaryVol_isHermND_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblDatum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.DblDatum
theorem _root_.solution (hK : KP) {M : Model σ X W} {r s : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hM : M.IsGood B.ψ)
    (han : ∀ x, form σ X.J x x = 0 → x = 0) : (M.μ M.dom).toReal ≠ 0 := by
  have hσ := GlobalTheory.SiegelSet.sigma_sigma hB.cm
  obtain ⟨C, hC, hcov⟩ := LiftContDef.cocompact_of_aniso hK.siegelSetUnitary hB.cm X.J (one_ne_zero : (1 : E) ≠ 0)
    (by rw [one_smul]; exact GlobalTheory.UnitaryVol.isHermND_map hσ hX) han
  obtain ⟨hTG, h2, h3, h4⟩ := GlobalTheory.UnitaryAdelicTop.lcsc_UA F E σ n X.J
  haveI : BorelSpace (UA σ X.J) := ⟨rfl⟩
  haveI := hM.haar
  haveI := GlobalTheory.UnitaryVol.countable_ratU σ X.J
  have h5 := (GlobalTheory.ThK.DefCovol.of_compact_cover (ratU σ X.J) C hC hcov M.μ M.dom hM.dom).1
  haveI : SMulInvariantMeasure (ratU σ X.J) (UA σ X.J) M.μ :=
    ⟨fun c s _ => measure_preimage_mul M.μ (c : UA σ X.J) s⟩
  haveI : MeasurableConstSMul (ratU σ X.J) (UA σ X.J) := ⟨fun c => measurable_const_mul (c : UA σ X.J)⟩
  have h6 : M.μ M.dom ≠ 0 := hM.dom.measure_ne_zero (NeZero.ne _)
  exact ENNReal.toReal_ne_zero.2 ⟨h6, h5.ne⟩
end GlobalTheory.DblDatum
