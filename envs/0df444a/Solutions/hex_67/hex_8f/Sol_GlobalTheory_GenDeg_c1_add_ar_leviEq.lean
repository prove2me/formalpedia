-- Prove2me | solution 1 for GlobalTheory.GenDeg.c1_add_ar_leviEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:35.686584+00:00
-- url     : https://prove2.me/submissions/56e7ea15-45cc-4410-898e-1eb995ea3f76

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsSumToVolumeProportionalStatement
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralConstantFlagDegree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_69.Thm_GlobalTheory_Mean4O_Cauchy_leviAt_add
import Theorems.hex_5e.hex_49.Thm_GlobalTheory_Mean4O_Cauchy_loc_fun
import Theorems.hex_61.hex_72.Thm_GlobalTheory_Mean4O_Cauchy_loc_pot
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_08.hex_df.Thm_GlobalTheory_ShellMass_leviAt_add
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.GenDeg
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
namespace GlobalTheory.GenDeg
theorem _root_.solution {e : ℕ} {M : Man e} (K : Calc M) (v : K.V) (f : M.Fun) (hf : M.Smooth f) (σ : Fin (M.n + 1))
    {P : LocPot (M.X σ)} (hP : IsPotential (M.A σ) P) (hv : LeviEq (M.A σ) (K.c1 v σ) P) :
    LeviEq (M.A σ) (K.c1 (v + K.ar f) σ) (P + LocPot.ofFun (f σ)) := by
  intro j y hy w
  have l := fun x => Cauchy.loc_pot (K.firstChern_isPotential x σ)
  rw [K.isOneCochain_add _ _ σ j y hy w, Cauchy.leviAt_add (l _) (l _) j hy, K.c1_ar f hf σ j y hy w, hv j y hy w,
    Cauchy.leviAt_add (Cauchy.loc_pot hP) (Cauchy.loc_fun (hf σ)) j hy]
end GlobalTheory.GenDeg
