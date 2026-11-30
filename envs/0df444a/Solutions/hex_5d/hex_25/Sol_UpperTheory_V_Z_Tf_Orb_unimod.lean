-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:39:36.872121+00:00
-- url     : https://prove2.me/submissions/6bb07352-3a48-407d-8db0-463c6a427552

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_42.hex_18.Def_GroundTheory_LocalFields_Unramified
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_Unimod
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel PositivityTheory.Rg.Tf.Loc
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution :
    UpperTheory.V.Z.Tf.Orb.GLTop → UpperTheory.V.Z.Tf.Orb.Unimod := by
  intro hG E _ _ _ _ n _ _ μ hμ
  obtain ⟨h1, h2, h3, ⟨K, hKo, hKc⟩, -⟩ := hG E n
  have hr := GroundTheory.Automorphic.Measures.isMulRightInvariant_GL E n μ
  refine ⟨hr, ⟨?_⟩⟩
  have : IsFiniteMeasureOnCompacts μ.inv := ⟨fun C hC => by
    rw [Measure.inv_apply]
    exact hC.inv.measure_lt_top⟩
  have e := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have h4 := congrArg (fun ν : Measure (GL (Fin n) E) => ν K) e
  have h0 : μ K ≠ 0 := hKo.measure_ne_zero μ ⟨1, K.one_mem⟩
  have ht : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  simp only [Measure.inv_apply, inv_coe_set, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h4
  have h5 : ((μ.inv.haarScalarFactor μ : NNReal) : ENNReal) = 1 :=
    (ENNReal.mul_left_inj h0 ht).1 (by rw [one_mul]; exact h4.symm)
  rw [e, ENNReal.coe_eq_one.1 h5, one_smul]
end UpperTheory.V.Z.Tf.Orb
