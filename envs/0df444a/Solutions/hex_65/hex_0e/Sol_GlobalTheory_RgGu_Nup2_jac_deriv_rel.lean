-- Prove2me | solution 1 for GlobalTheory.RgGu.Nup2.jac_deriv_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:12:33.800581+00:00
-- url     : https://prove2.me/submissions/ba5b2c1e-8d6a-45eb-bf46-57257e88bc0d

import Mathlib
import Definitions.hex_f8.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_67.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_DerivSub
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_5d.Thm_GlobalTheory_CompanionTheory_BZDerivJac_delta_mulSingle
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_CompanionTheory_BZDerivJac_exists_jac_deriv
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8b.hex_b9.Thm_GlobalTheory_SmGL_jac_mk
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZDerivJac
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Nup2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace GlobalTheory.RgGu.Nup2
theorem _root_.solution (ψ : AddChar k Circle) (n j : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V) :
    ∃ L : Jacquet π (unipRad k (stdBlocks (dd n (j + 1)) (dd_sum n j))) →ₗ[ℂ]
        TwJacquet (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1,
      Function.Surjective L ∧ ∀ g x,
        L (((jac (stdBlocks (dd n (j + 1)) (dd_sum n j)) π).comp (iota n (j + 1)) :
          Representation ℂ (GL (Fin n) k) _) g x) =
        twist (GlobalTheory.BZMir.deriv k ψ j π) (detChar (Fin n) (absPow k (-(((j : ℂ) + 1) / 2)))) g (L x) := by
  obtain ⟨L, hL, hLe⟩ := exists_jac_deriv ψ n j π
  refine ⟨L, hL, fun g x => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twist_apply]
  have h1 := congrArg (fun c : ℂˣ => (c : ℂ) • GlobalTheory.BZMir.deriv k ψ j π g (L (Submodule.Quotient.mk v)))
    (delta_mulSingle n j g)
  refine Eq.trans ?_ h1
  have h2 := hLe g v
  have h3 : (jac (stdBlocks (dd n (j + 1)) (dd_sum n j)) π).comp (iota n (j + 1)) g (Submodule.Quotient.mk v) =
      (((deltaHalf k (fun a => Fin (dd n (j + 1) a))
        (Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g))⁻¹ : ℂˣ) : ℂ) •
      Submodule.Quotient.mk (π (leviEmb k (stdBlocks (dd n (j + 1)) (dd_sum n j))
        (Pi.mulSingle (M := fun a => GL (Fin (dd n (j + 1) a)) k) (0 : Fin 2) g)) v) :=
    jac_mk _ π _ v
  rw [h3, map_smul, h2]
end GlobalTheory.RgGu.Nup2
