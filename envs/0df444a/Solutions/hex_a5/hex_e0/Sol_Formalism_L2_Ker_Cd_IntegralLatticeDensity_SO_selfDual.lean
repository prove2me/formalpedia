-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO.selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:18:25.178657+00:00
-- url     : https://prove2.me/submissions/dd401380-fb56-42c6-9a5a-e6bfc2563248

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_8f.hex_77.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_Family
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdOKP
import Theorems.hex_ef.hex_67.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_selfDual_img
import Theorems.hex_84.hex_7a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_reix_pow
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_reix_isom
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_48.hex_bd.Thm_Formalism_L2_Ker_Cd_Base_areaOK
import Theorems.hex_1b.hex_b3.Thm_Formalism_L2_Ker_Cd_Base_isomOK
import Theorems.hex_56.hex_80.Thm_Formalism_L2_Ker_Cd_Base_lat0OK
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_9b.hex_ee.Thm_Formalism_L2_Ker_Cd_Inhab_Adm_std
import Theorems.hex_d1.hex_08.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_6f.hex_57.Thm_Formalism_L2_Th1_H_Cay_selfDual_img
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_43.hex_1e.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_Adm_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    IsSelfDual (stdH B.L (Fin 4 × D.what₂.Tau))
      (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) := by
  have h := ((B.latAll hcc hδ (base_linkage_nonempty D cc δ B)).1 2 2 _ _
    (Formalism.L2.Ker.Cd.Inhab.Adm_std D 2 2 even_two even_two)).1
  rw [show TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ) = _ from B.areaOK, show TaylorLogMetric.La D B.tor _ _ = _ from B.lat0OK 2 2] at h
  have h2 := selfDual_img _ _ (reix D.what₂.Tau) (reix_isom B.L D.what₂.Tau) _ h
  rw [reix_pow] at h2
  exact selfDual_img _ _ B.gC B.isomOK _ h2
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.SO
