-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SigL.sig_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:08:33.836007+00:00
-- url     : https://prove2.me/submissions/4d607fda-45f5-484f-afa4-cec9027cb884

import Mathlib
import Definitions.hex_de.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetBox
import Definitions.hex_27.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOne
import Definitions.hex_dc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharLeftRightMatrixMulAdeleTensor
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Theorems.hex_98.hex_b5.Thm_GlobalTheory_CompanionTheory_SigL_ip_smul
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_CompanionTheory_SigL_continuous_ip
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_top_mx
import Theorems.hex_0f.hex_c3.Thm_GlobalTheory_CompanionTheory_SigL_measurable_toX
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SigL
variable {D : D7} {a b c r t : ℕ}
namespace GlobalTheory.CompanionTheory.SigL
theorem _root_.solution (S : Finset (Pl D)) {e : AE D} (he : e * e = e) (hc : cA D e = e) (V : HSp D)
    [BorelSpace (XS D V.rank r t e)] (b₀ : HermE D r) (fib : Measure (Mx D V.rank r))
    (μt : Measure (Mx D V.rank t)) [SFinite fib] [SFinite μt] (hs : fib {x | ip V x x ≠ rat b₀.1} = 0) :
    sig S he (fib.prod μt) {z | ip V z.1.1 z.1.1 = e • rat b₀.1}ᶜ = 0 := by
  obtain ⟨-, -, -, w1, -⟩ := top_mx (D := D) r r
  have hcl : IsClosed {z : XS D V.rank r t e | ip V z.1.1 z.1.1 = e • rat b₀.1} :=
    isClosed_eq ((continuous_ip V).comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have oX : OpensMeasurableSpace (XS D V.rank r t e) := BorelSpace.opensMeasurable
  have hm := measurable_toX (a := V.rank) (r := r) (t := t) he
  have hAc := hcl.measurableSet.compl
  unfold sig
  rw [Measure.map_apply hm hAc, Measure.restrict_apply (hm hAc)]
  have h0 : (fib.prod μt) ({x | ip V x x ≠ rat b₀.1} ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, hs, zero_mul]
  refine measure_mono_null ?_ h0
  rintro z ⟨hz, -⟩
  refine ⟨fun h => hz ?_, trivial⟩
  change ip V (e • z.1) (e • z.1) = e • rat b₀.1
  rw [ip_smul V he hc, h]
end GlobalTheory.CompanionTheory.SigL
