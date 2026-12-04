-- Prove2me | solution 1 for GlobalTheory.SplitPlace.hecke_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:04.092865+00:00
-- url     : https://prove2.me/submissions/6e100c9e-d3bc-4748-b97e-f2b4944c4c24

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_b3.hex_fe.Thm_GlobalTheory_SplitPlace_det_inv_eq
import Theorems.hex_69.hex_40.Thm_GlobalTheory_SplitPlace_map_rel
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_da.hex_4f.Thm_GlobalTheory_SplitPlace_fin_cA
import Theorems.hex_d4.hex_8d.Thm_GlobalTheory_SplitPlace_cA_incA
import Theorems.hex_c4.hex_d2.Thm_GlobalTheory_SplitPlace_cf_mem
import Theorems.hex_8f.hex_05.Thm_GlobalTheory_SplitPlace_adj_mem
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_SplitPlace_suppAt_conj
import Theorems.hex_44.hex_e4.Thm_GlobalTheory_SplitPlace_lower_iff
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_e9.hex_a2.Thm_Formalism_L2_Theta_mt_rel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
namespace GlobalTheory.SplitPlace
theorem _root_.solution {e : Formalism.L2.Theta.AE D} (he : e * e = e) {V : HSp D} {ϖ : D.host.E} {k : ℕ} {α : GA D V}
    (h : IsHeckeElt V e ϖ k α) : IsHeckeElt V (cA D e) (star ϖ) k α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, u, u', hu, hu', h4, h5⟩ := h
  refine ⟨(GfC V).inv_mem h0, suppAt_conj (suppAt_inv h1), ?_, ?_, cA D u, cA D u', ?_, ?_, ?_, ?_⟩
  · rw [fin_cA]; exact adj_mem V _ _ h2
  · rw [lower_iff (by rw [← map_mul, he]), ← cA_incA, fin_cA, fin_cA, ← map_mul]
    exact adj_mem V _ _ ((lower_iff he V _ α).1 h3)
  · rw [fin_cA]; exact cf_mem hu
  · rw [fin_cA]; exact cf_mem hu'
  · rw [← map_mul, ← map_mul, h4]
  · have hJ : (V.gram.map (incA D)).det * incA D (V.gram.det)⁻¹ = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, mul_inv_cancel₀ (gram_det_ne V), map_one]
    have h8 : (mt V α⁻¹).det = cA D (mt V α).det :=
      det_inv_eq (cA D) hJ (mt_rel V α) (by rw [← mt_mul, mul_inv_cancel, mt_one])
    rw [h8]
    exact map_rel (cA D) h5
end GlobalTheory.SplitPlace
