-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.LinkVecCoef_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:38:42.807142+00:00
-- url     : https://prove2.me/submissions/1ba2bf01-bf16-48e3-b859-6a56ed68272c

import Mathlib
import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkEquationAllPlaces
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Theorems.hex_34.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_algCoef_const_mul
import Theorems.hex_9e.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_algCoef_Iop
import Theorems.hex_70.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_chi_mem_Qbar
import Theorems.hex_21.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_La_index_finite
import Theorems.hex_82.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_ec.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_relative_determinant_norm_one
import Theorems.hex_c9.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_standard_basis_ok_link
import Theorems.hex_e9.hex_e5.Thm_Formalism_L2_Ker_Base_first_coordinate_admissible
import Theorems.hex_1d.hex_2e.Thm_Formalism_L2_Ker_Base_isAdmissible_flagPair_of_unitriangular_left_automorphism
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_33.hex_19.Thm_Formalism_L2_Ker_Base_thHalf_mem
import Theorems.hex_d7.hex_4d.Thm_Formalism_L2_Ker_Base_thMoved_mem
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_b9.hex_c9.Thm_Formalism_L2_Ker_mem_ThSp_of
import Theorems.hex_cb.hex_25.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_stdL_isSD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
theorem _root_.solution (h0 : ZeroAlg) (hT : TransAlg) : LinkVecCoef := by
  intro D cc hcc δ hδ B χ hχ N N' L L' hA
  have hδ0 : δ ≠ 0 := base_linkage_nonempty D cc δ B
  have hS : B.StdOK := standard_basis_ok_link D cc hcc δ hδ B
  have hL : B.LatAll := B.latAll hcc hδ hδ0
  have hA0 : admitted D N N' (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') := Base.first_coordinate_admissible hA
  have hA1 : admitted D N N' L (Formalism.MainNotions.StandardLatticesGL3.stdL D N') := Base.isAdmissible_flagPair_of_unitriangular_left_automorphism hA

  have z0 : AlgCoef D (B.thZero N N') := h0 D cc hcc δ hδ B N N' hA.1 hA.2.1
  have z0T := B.thZeroMem hS N N'
  have z0m : B.thZero N N' ∈ Th D (tor0 D cc δ) (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') :=
    mem_ThSp_of D B.tor _ _ z0T
  have z0s : ∀ m : ℕ, ContDiff ℂ m (B.thZero N N') := fun m => z0T.1.contDiff

  haveI := IO.La_index_finite cc hcc δ (Formalism.MainNotions.StandardLatticesGL3.stdL D N) L (Formalism.MainNotions.StandardLatticesGL3.stdL D N') (Formalism.MainNotions.StandardLatticesGL3.stdL D N') hA0 hA1
  have h1 : AlgCoef D (B.thHalf N N' L) :=
    algCoef_Iop _ _ _ _ z0s fun x hx => hT D cc hcc δ hδ N N' _ _ _ _ hA0 hA1 _ z0m z0 x hx
  have h1T := B.thHalf_mem hS hL hA
  have h1m : B.thHalf N N' L ∈ Th D (tor0 D cc δ) L (Formalism.MainNotions.StandardLatticesGL3.stdL D N') := mem_ThSp_of D B.tor _ _ h1T
  have h1s : ∀ m : ℕ, ContDiff ℂ m (B.thHalf N N' L) := fun m => h1T.1.contDiff

  haveI := IO.La_index_finite cc hcc δ L L (Formalism.MainNotions.StandardLatticesGL3.stdL D N') L' hA1 hA
  have h2 : AlgCoef D (B.thMoved N N' L L') :=
    algCoef_Iop _ _ _ _ h1s fun x hx => hT D cc hcc δ hδ N N' _ _ _ _ hA1 hA _ h1m h1 x hx
  have h2s : ∀ m : ℕ, ContDiff ℂ m (B.thMoved N N' L L') := fun m => (B.thMoved_mem hL z0T hA).1.contDiff

  have hd := relative_determinant_norm_one D
  have c1 := chi_mem_Qbar χ hχ (hd N _ L hA.1 (Formalism.MainNotions.GlobalTheoryTheory.Inhab.stdL_isSD D N) hA.2.2.1)
  have c2 := chi_mem_Qbar χ hχ (hd N' _ L' hA.2.1 (Formalism.MainNotions.GlobalTheoryTheory.Inhab.stdL_isSD D N') hA.2.2.2)
  have hc : Base.chiFac χ N N' L L' ∈ Qbar := mul_mem (zpow_mem c1 _) (zpow_mem c2 _)
  exact algCoef_const_mul _ hc _ h2s h2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB
