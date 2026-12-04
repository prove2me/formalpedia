-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZDerivJac.exists_irr_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:06:58.407328+00:00
-- url     : https://prove2.me/submissions/122707c1-a1b7-4f41-ab6f-e44c8d7975d3

import Mathlib
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_8b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIrreducibleTensorDecompositionStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_d1.hex_ed.Thm_GlobalTheory_ProdSubquot_exists_irreducible_of_pred
import Theorems.hex_df.hex_df.Thm_GlobalTheory_ProdSubquot_subquot_dichotomy
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZDerivJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZDerivJac
theorem _root_.solution {n t : ℕ} {X W : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
    (T : Representation ℂ (Levi k fun a => Fin (dd n t a)) X) (hT : HasFiniteLength T)
    (A : Representation ℂ (GL (Fin n) k) W) (hA : A.IsIrreducible)
    (h : IsSubquotient A (T.comp (iota n t) : Representation ℂ (GL (Fin n) k) X)) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ (Levi k fun a => Fin (dd n t a)) Y),
      τ.IsIrreducible ∧ IsSubquotient τ T ∧
        IsSubquotient A (τ.comp (iota n t) : Representation ℂ (GL (Fin n) k) Y) := by
  refine GlobalTheory.ProdSubquot.exists_irreducible_of_pred _ _ T
    (fun Y _ _ σ => IsSubquotient A (σ.comp (iota n t) : Representation ℂ (GL (Fin n) k) Y)) hT ?_ ?_ ?_ h
  · intro Y Y' _ _ _ _ σ σ' f hf' h
    exact h.trans (GlobalTheory.LocGL.SupportUnique.isSubquotient_comp (.of_injective f hf') _)
  · intro Y _ _ σ h
    obtain ⟨R, f, hf⟩ := h
    have := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible hA
    have : Nontrivial R.toSubmodule := hf.nontrivial
    exact R.toSubmodule.injective_subtype.nontrivial
  · intro B C hCB h
    let i : Representation.IntertwiningMap (C.toRepresentation.comp (iota n t) : Representation ℂ (GL (Fin n) k) _)
        (B.toRepresentation.comp (iota n t) : Representation ℂ (GL (Fin n) k) _) :=
      ⟨Submodule.inclusion hCB, fun _ => rfl⟩
    let q : Representation.IntertwiningMap (B.toRepresentation.comp (iota n t) : Representation ℂ (GL (Fin n) k) _)
        ((subQuot B C).comp (iota n t) : Representation ℂ (GL (Fin n) k) _) :=
      ⟨Submodule.mkQ _, fun _ => rfl⟩
    exact GlobalTheory.ProdSubquot.subquot_dichotomy _ _ _ _ _ _ _ _ _ i q hA (fun b hb =>
      ⟨⟨b.1, (Submodule.Quotient.mk_eq_zero (C.toSubmodule.comap B.toSubmodule.subtype)).1 hb⟩,
        Subtype.ext rfl⟩) h
end GlobalTheory.CompanionTheory.BZDerivJac
