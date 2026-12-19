-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__isProj_c283be77be79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T12:56:31.439233+00:00
-- url     : https://prove2.me/submissions/2c29161f-c743-4af2-9108-a769c1df0ff5

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_f3.hex_22.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_self_of_mem_f86f2d5ddbc4
import Theorems.hex_77.hex_97.Thm_P2M_UpperTheory_TNZ_Isotypic__proj_mem_9ecdca249e3e
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_26.hex_0e.Thm_Formalism_HermitianLattices_Ext_L3_U0_proj_mem
import Theorems.hex_9f.hex_73.Thm_Formalism_IndefR_Cx_proj_mem
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_2a.hex_54.Thm_GlobalTheory_ZH_GradedCharts_proj_mem
import Theorems.hex_96.hex_45.Thm_PI_ScRefExists_WF_proj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
variable [Fintype Γ]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution (R : Γ →* Module.End ℂ V) (χ : Γ →* ℂˣ) : LinearMap.IsProj (eigSub R χ) (proj R χ) :=
  ⟨proj_mem R χ, fun _ hv => proj_self_of_mem R χ hv⟩
end UpperTheory.TNZ.Isotypic₂
