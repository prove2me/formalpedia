-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.open_decomposition_of_G0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:44.963503+00:00
-- url     : https://prove2.me/submissions/1e8bdff0-080a-4e26-98c9-c5c2d8c923b0

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_97.hex_64.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_exp_one
import Theorems.hex_e7.hex_ce.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_exp_of_mem
import Theorems.hex_b5.hex_ee.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_isClopen_exp
import Theorems.hex_8e.hex_22.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_cLoc_uu
import Theorems.hex_ba.hex_e8.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_gd_fin
import Theorems.hex_fd.hex_1a.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_gd_mem
import Theorems.hex_af.hex_bc.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_isOpen_G0
import Theorems.hex_d5.hex_47.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7a.hex_af.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_mul_of_mem_unipotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : jumpWindows.G0 → C0 := by
  intro hG E _ _ _ k S
  have hGk := hG E k
  obtain ⟨-, -, hinf1, hloc, hlocne, -, -, -, -, -, -, -, hcont, -⟩ := hGk
  refine ⟨ExponentialDecomposition.isOpen_G0 hG S, fun w _ => by rw [map_one]; exact ExponentialDecomposition.exp_one _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro u g hu
    constructor
    · intro h w hw
      rw [← h w hw, map_mul, Iwasawa.iwasawaExponent_mul_of_mem_unipotent _ _ (ExponentialDecomposition.cLoc_uu hu w)]
    · intro h w hw
      rw [map_mul, Iwasawa.iwasawaExponent_mul_of_mem_unipotent _ _ (ExponentialDecomposition.cLoc_uu hu w)]
      exact h w hw
  · intro g hg
    classical
    exact ExponentialDecomposition.decomp hG S (ExponentialDecomposition.gd_fin g).toFinset g hg fun w _ hwT =>
      ExponentialDecomposition.gd_mem (not_not.1 fun h => hwT ((ExponentialDecomposition.gd_fin g).mem_toFinset.2 h))
  · intro g
    refine (ExponentialDecomposition.gd_fin g).subset fun w hw => ?_
    intro h
    exact hw (ExponentialDecomposition.exp_of_mem _ _ (ExponentialDecomposition.gd_mem h))
  · intro w l
    exact (ExponentialDecomposition.isClopen_exp _ k l).preimage (hcont w)
  · intro w g
    refine ⟨g * (fl k w (cLoc w g))⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [map_mul, map_inv, hloc, mul_inv_cancel]
    · group
    · rw [map_mul, map_inv, hinf1, inv_one, mul_one]
    · intro v hv
      rw [map_mul, map_inv, hlocne w v _ hv, inv_one, mul_one]
end PositivityTheory.AdelicQuotientData
