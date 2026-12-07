-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.struct_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:45:59.029644+00:00
-- url     : https://prove2.me/submissions/e82743f1-7ad1-4bf8-8cd2-a799aaa8b2d9

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_e0.hex_d7.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PStruct
import Theorems.hex_ec.hex_4e.Thm_CompanionTheory_Rg_BcB_G3_StructP_card_fac
import Theorems.hex_44.hex_9e.Thm_CompanionTheory_Rg_BcB_G3_StructP_fac_roots
import Theorems.hex_57.hex_0a.Thm_CompanionTheory_Rg_BcB_G3_StructP_rho_injective
import Theorems.hex_3d.hex_56.Thm_CompanionTheory_Rg_BcB_G3_StructP_rho_comm
import Theorems.hex_20.hex_75.Thm_CompanionTheory_Rg_BcB_G3_StructP_rho_span
import Theorems.hex_50.hex_c6.Thm_CompanionTheory_Rg_BcB_G3_StructP_rho_adj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory.Rg.BcB.G3.StructP
namespace CompanionTheory.Rg.BcB.G3
theorem _root_.solution (h1 : FactorField) : Struct := by
  intro E _ _ _ s d hs0 hcs hd n δ hP
  obtain ⟨hPm, hPn, hPs, hPr⟩ := hP
  have hdata : ∀ Q : Fac (δ * thE E n δ).val.charpoly, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra (maximalRealSubfield E) K) (j : K →+* AdjoinRoot Q.1) (σ : AdjoinRoot Q.1 →+* AdjoinRoot Q.1),
      NumberField.IsTotallyReal K ∧ Module.finrank (maximalRealSubfield E) K = Q.1.natDegree ∧
      (∀ x : (maximalRealSubfield E), j (algebraMap (maximalRealSubfield E) K x) =
        AdjoinRoot.of Q.1 (algebraMap (maximalRealSubfield E) E x)) ∧
      (∀ x : E, σ (AdjoinRoot.of Q.1 x) = AdjoinRoot.of Q.1 (IsCMField.complexConj E x)) ∧
      σ (AdjoinRoot.root Q.1) * AdjoinRoot.root Q.1 = 1 ∧ (∀ a, σ (j a) = j a) ∧
      ∀ z, ∃ a b, z = j a + AdjoinRoot.of Q.1 s * j b :=
    fun Q => h1 E s d hs0 hcs hd Q.1 (fac_monic Q) (fac_roots hPm hPr Q)
  choose K hKf hKn hKa j σ hKr hKdeg hj hσ hσr hσj hspan using hdata
  refine ⟨Fac (δ * thE E n δ).val.charpoly, inferInstance, K, hKf, hKn, hKa, rho _ j hPs hj, card_fac hPs, hKr, ?_, ?_⟩
  · simp_rw [hKdeg]
    rw [← Polynomial.natDegree_prod_of_monic _ _ (fun Q _ => fac_monic Q), prod_fac hPm hPs, hPn]
  · refine ⟨rho_injective _ j hPs hj, ?_, ?_, ?_, ?_⟩
    · show rho _ j hPs hj (algebraMap _ _ d) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply (maximalRealSubfield E) E (Matrix (Fin n) (Fin n) E), hd,
        Algebra.algebraMap_eq_smul_one]
    · intro a
      exact rho_adj _ j hPs hj (IsCMField.complexConj E).toRingEquiv.toRingHom
        (fun x => IsCMField.complexConj_apply_apply E x) δ rfl σ hσ hσr hσj a
    · intro a
      exact rho_comm _ j hPs hj a
    · intro x hx
      exact rho_span _ j hPs hj s hspan x hx
end CompanionTheory.Rg.BcB.G3
