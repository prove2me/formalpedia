-- Prove2me | solution 1 for GlobalTheory.RedPt0Pend.mem_dual_tilde_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:39:20.073022+00:00
-- url     : https://prove2.me/submissions/b265eff0-92e8-47be-80aa-47108a850da9

import Mathlib
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_e5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FnOfMapInjective
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ClassLatticeSelfDual
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsLocBasisClsP
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoMTSOfGaInv
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PtCoMemIntSpan
import Definitions.hex_17.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPtEmbOfCoordInt
import Definitions.hex_4b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralPendingObjectSymmetricFormsLevel
import Theorems.hex_0e.hex_2f.Thm_P2M_GlobalTheory_RedPt0Pend_hform_add_left__ad5dddd1d183
import Theorems.hex_d3.hex_22.Thm_P2M_GlobalTheory_RedPt0Pend_hform_add_right__392c00c68ee2
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_07.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_iXc
import Theorems.hex_81.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_iXc_zc
import Theorems.hex_cf.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_leftB
import Theorems.hex_8b.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_smul_rightB
import Theorems.hex_60.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_zc_iXc
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_9c.hex_19.Thm_GlobalTheory_ClassLatticeSelfDual_classLattice_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
open GlobalTheory GlobalTheory.RedPt0Pend
open Matrix Formalism.L2.GlobalTheoryTheory.Br Formalism.UG
set_option maxHeartbeats 1000000
namespace GlobalTheory.RedPt0Pend
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (Tf : FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (a : Fin (D.R.N D.R.m - 1) → D.host.E) (t : D.host.E) :
    iXc D a + (t / ((D.mem u).A.T : D.host.E)) • Tf.til.z0 ∈
      dualSet (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl)
        ((Tf.clsP.lat c).map ((iXc D).restrictScalars (𝓞 D.host.E)) ⊔ Submodule.span (𝓞 D.host.E) {Tf.til.z0}) ↔
      a ∈ Tf.clsP.lat c ∧ t ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
  have hT : ((D.mem u).A.T : D.host.E) ≠ 0 := Nat.cast_ne_zero.mpr (D.mem u).A.T_prime.ne_zero
  obtain ⟨b, hb⟩ := Tf.til.lastCoordinateUniformizerVector_spans_orthogonal_line
  have hzz := Tf.til.hermitianForm_lastCoordinateUniformizerVector_self
  have o1 : ∀ x, hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) (iXc D x) Tf.til.z0 = 0 := fun x => by
    rw [hb, hform_smul_rightB, hform_iXc_zc, mul_zero]
  have o2 : ∀ x, hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) Tf.til.z0 (iXc D x) = 0 := fun x => by
    rw [hb, hform_smul_leftB, hform_zc_iXc, mul_zero]
  have p1 : ∀ x, hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) (iXc D x)
      (iXc D a + (t / ((D.mem u).A.T : D.host.E)) • Tf.til.z0) = hform (sigD D : D.host.E →+* D.host.E) (gramP D) x a := fun x => by
    rw [hform_add_right', hform_smul_rightB, o1, mul_zero, add_zero, hform_iXc]
  have p2 : hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) Tf.til.z0
      (iXc D a + (t / ((D.mem u).A.T : D.host.E)) • Tf.til.z0) = t := by
    rw [hform_add_right', hform_smul_rightB, o2, zero_add, hzz, div_mul_cancel₀ _ hT]
  have hSD := (GlobalTheory.ClassLatticeSelfDual.classLattice_selfDual D u Tf.clsP c).2 a
  constructor
  · intro h
    refine ⟨hSD.2 fun x hx => ?_, ?_⟩
    · rw [← p1]
      exact h _ (Submodule.mem_sup_left ⟨x, hx, rfl⟩)
    · rw [← p2]
      exact h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rintro ⟨ha, ht⟩ y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    have er : r • Tf.til.z0 = (r : D.host.E) • Tf.til.z0 := (algebraMap_smul D.host.E r _).symm
    have ex : ((iXc D).restrictScalars (𝓞 D.host.E)) x = iXc D x := rfl
    rw [hform_add_left', er, ex, hform_smul_leftB, p1, p2]
    refine add_mem (hSD.1 ha x hx) (mul_mem ?_ ht)
    exact ⟨⟨_, r.2.map (sigD D : D.host.E →+* D.host.E).toIntAlgHom⟩, rfl⟩
end GlobalTheory.RedPt0Pend
