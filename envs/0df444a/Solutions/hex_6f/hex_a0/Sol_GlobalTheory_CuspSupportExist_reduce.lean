-- Prove2me | solution 1 for GlobalTheory.CuspSupportExist.reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:28:56.859005+00:00
-- url     : https://prove2.me/submissions/1918d318-bd11-47ec-8587-4ac54e11f19d

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportStatement
import Definitions.hex_8d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivialStatement
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleTensorOfJacquetSubquotientStatement
import Definitions.hex_37.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotientStatement
import Definitions.hex_b4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlocksLtOfParabolicUnipotentRadicalNeBotStatement
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PiExteriorTensorIsSubquotientOfForallStatement
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientParIndProductsFlattenedStatement
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Theorems.hex_11.hex_9b.Thm_GlobalTheory_CuspSupportExist_L_jacq
import Theorems.hex_58.hex_1d.Thm_GlobalTheory_CuspSupportExist_L_tens
import Theorems.hex_09.hex_41.Thm_GlobalTheory_CuspSupportExist_L_ind
import Theorems.hex_20.hex_b6.Thm_GlobalTheory_CuspSupportExist_L_lt
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.CuspSupportExist
namespace GlobalTheory.CuspSupportExist
theorem _root_.solution (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) (hGL : GlobalTheory.Published.GeometricLemma) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (π : Irr k n) (hc : ¬ IsCuspidal π.π) :
    ∃ (s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n) (σ : ∀ a, Irr k (d a)),
      (∀ a, d a < n) ∧ IsSubquotient π.π (multiProd e fun a => (σ a).π) := by
  obtain ⟨s, d, e, hne, hns⟩ : ∃ (s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n),
      unipRad k e ≠ ⊥ ∧ ¬ Subsingleton (Jacquet π.π (unipRad k e)) := by
    by_contra h
    push_neg at h
    exact hc ⟨π.smooth, fun s d e hne => h s d e hne⟩
  obtain ⟨Y, _, _, τ, hτi, hτs, hτq, φ, hφ⟩ := L_jacq hBZ k n π s d e hns
  obtain ⟨σ, hσ⟩ := L_tens hGL k n π s d e Y τ hτi hτq
  exact ⟨s, d, e, σ, L_lt k n s d e hne, (IsSubquotient.of_injective φ hφ).trans
    (L_ind k _ _ _ e _ _ τ _ (isSmooth_piTensor fun a => (σ a).smooth) hσ)⟩
end GlobalTheory.CuspSupportExist
