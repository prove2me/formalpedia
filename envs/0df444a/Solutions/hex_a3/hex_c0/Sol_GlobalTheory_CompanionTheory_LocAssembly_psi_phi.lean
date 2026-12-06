-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocAssembly.psi_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:28:20.795279+00:00
-- url     : https://prove2.me/submissions/03b30058-c46f-4304-b704-f9f6424fb95b

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
import Theorems.hex_01.hex_1f.Thm_GlobalTheory_CompanionTheory_LocAssembly_phi_C
import Theorems.hex_a3.hex_3b.Thm_GlobalTheory_CompanionTheory_LocAssembly_phi_X
import Theorems.hex_11.hex_d2.Thm_GlobalTheory_CompanionTheory_LocAssembly_psiB_alpha
import Theorems.hex_aa.hex_14.Thm_GlobalTheory_CompanionTheory_LocAssembly_psi_tmul
import Theorems.hex_7c.hex_fb.Thm_GlobalTheory_CompanionTheory_LocAssembly_psi_inclBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {k : Type} [CommRing k] [Algebra (maximalRealSubfield E) k]
  {K : Type} [Field K] [Algebra E K]
variable (j : K ≃+* k ⊗[maximalRealSubfield E] E) {r : ℕ} (Q : SelfRecip E r)
variable (hj1 : ∀ e : E, j (algebraMap E K e) = (1 : k) ⊗ₜ e)
include hj1
namespace GlobalTheory.CompanionTheory.LocAssembly
theorem _root_.solution (g : K[X]) : psi j Q hj1 (phi j Q g) = AdjoinRoot.mk _ g := by
  have : (psi j Q hj1).comp (phi j Q) = AdjoinRoot.mk (Q.1.map (algebraMap E K)) := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · rw [RingHom.comp_apply, phi_C, psi_inclBase, RingEquiv.symm_apply_apply]
      rfl
    · rw [RingHom.comp_apply, phi_X, psi_tmul, psiB_alpha]
      have h2 : j.symm ((1 : k) ⊗ₜ[maximalRealSubfield E] (1 : E)) = 1 := by
        rw [RingEquiv.symm_apply_eq, map_one]; rfl
      rw [h2, map_one, one_mul]
      exact AdjoinRoot.mk_X.symm
  exact DFunLike.congr_fun this g
end GlobalTheory.CompanionTheory.LocAssembly
