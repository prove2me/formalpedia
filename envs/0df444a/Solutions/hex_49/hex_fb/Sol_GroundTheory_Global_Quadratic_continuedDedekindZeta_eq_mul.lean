-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.continuedDedekindZeta_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:35:12.94348+00:00
-- url     : https://prove2.me/submissions/282c0ff6-0a67-4714-8d3a-b64a4ad26f18

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_2f.hex_ef.Thm_GroundTheory_Global_Quadratic_kronecker_ne_one
import Theorems.hex_c2.hex_01.Thm_GroundTheory_Global_Quadratic_dedekindZeta_eq_mul
import Theorems.hex_ac.hex_d3.Thm_GroundTheory_Global_DirichletHecke_isPreconnected_compl_of_countable
import Theorems.hex_e3.hex_cd.Thm_GroundTheory_Global_continuedDedekindZeta_eq
import Theorems.hex_56.hex_1c.Thm_GroundTheory_Global_differentiableOn_continuedDedekindZeta
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution {s : ℂ} (hs : s ≠ 1) :
    continuedDedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction (kronecker K) s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    DirichletHecke.isPreconnected_compl_of_countable (Set.countable_singleton 1)
  have hf : AnalyticOnNhd ℂ (continuedDedekindZeta K) {1}ᶜ :=
    (differentiableOn_continuedDedekindZeta K).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun z ↦ riemannZeta z * DirichletCharacter.LFunction (kronecker K) z)
      {1}ᶜ :=
    (DifferentiableOn.mul (fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (DirichletCharacter.differentiable_LFunction (kronecker_ne_one K)).differentiableOn).analyticOnNhd
      hU
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hpc (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
    ?_ hs
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  rw [continuedDedekindZeta_eq K hz, dedekindZeta_eq_mul K hz]
end GroundTheory.Global.Quadratic
