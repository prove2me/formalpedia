-- Prove2me | solution 1 for GlobalTheory.RgGu.perm_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:37:32.571835+00:00
-- url     : https://prove2.me/submissions/f07a5e7f-9692-465f-b265-32b2ac0848fe

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_7f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSupportRealisedByProductStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankExtensionBoundStatement
import Definitions.hex_ac.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocalStatement
import Definitions.hex_c0.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSwapProductGenericStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_25.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_ExistsEquivOfMapUnivEq
import Theorems.hex_ee.hex_05.Thm_GlobalTheory_RgGu_perm_abs
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_43.hex_d9.Thm_GlobalTheory_T_cuspidal_swap_product_generic
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RgGu
namespace GlobalTheory.RgGu
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k → GlobalTheory.BZMir.Leib.WhitHeredity k → GlobalTheory.BZSeg.WhitRankIrr k → GlobalTheory.BZSeg.CuspGeneric k → ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ {h N : ℕ} (x : Fin h → IrrGL k), (∀ a, (x a).IsCusp) → ∀ (hd : ∑ a, (x a).1 = N) (τ : Equiv.Perm (Fin h)) (hd' : ∑ a, (x (τ a)).1 = N) {W : Type} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin N) k) W), IsSmooth σ → σ.IsIrreducible → IsGenericFor ψ σ → IsSubquotient σ (prodIrr x hd) → IsSubquotient σ (prodIrr (fun a => x (τ a)) hd') := by
  intro k _ _ _ _ hA hG hH hW hC ψ hc h1 h N x hx hd τ hd' W _ _ σ hs hi hg hσ
  let P : (Fin h → IrrGL k) → Prop := fun y =>
    (∀ a, (y a).IsCusp) ∧ ∃ e : ∑ a, (y a).1 = N, IsSubquotient σ (prodIrr y e)
  have step : ∀ (y : Fin h → IrrGL k) (j : ℕ) (hj : j + 1 < h), P y →
      P fun a => y (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ a) := by
    rintro y j hj ⟨c, e, H⟩
    have e' : ∑ a, (y (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ a)).1 = N :=
      (Equiv.sum_comp (Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) fun a => (y a).1).trans e
    exact ⟨fun a => c _, e', @GlobalTheory.T.cuspidal_swap_product_generic k _ _ _ _ hA hG hH hW hC ψ hc h1 h N y c e j hj e' W _ _ σ hs hi hg H⟩
  obtain ⟨-, e, H⟩ := perm_abs P step x ⟨hx, hd, hσ⟩ τ
  exact H
end GlobalTheory.RgGu
