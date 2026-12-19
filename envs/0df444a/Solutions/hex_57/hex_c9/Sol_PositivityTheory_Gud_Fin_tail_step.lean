-- Prove2me | solution 1 for PositivityTheory.Gud.Fin.tail_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:04:07.832846+00:00
-- url     : https://prove2.me/submissions/1b4c3580-ad02-4be1-9b78-979e8be67f22

import Mathlib
import Definitions.hex_88.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_CongrProd
import Definitions.hex_cf.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PNueq
import Definitions.hex_ec.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PReorder
import Definitions.hex_3e.hex_04.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PComb
import Definitions.hex_58.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenUnitCCOf
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_b6.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalExpBoundHolds
import Definitions.hex_2a.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_GenericUnitaryDualGLHolds
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_5e.hex_b2.Thm_PositivityTheory_Gud_Pf_perm_ofFn
import Theorems.hex_ef.hex_e3.Thm_PositivityTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Fin
open PositivityTheory.Gud.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Gud.Fin
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin N) k) V} {h : ℕ}
    (X : Fin h → IrrGL k) (hd : ∑ j, (X j).1 = N) (φ : π.Equiv (prodIrr X hd)) (F : List (IrrGL k))
    (hF : List.Perm F (List.ofFn X))
    (hR : ∀ (σ : Equiv.Perm (Fin h)) (hd' : ∑ j, (X (σ j)).1 = N),
      Nonempty ((prodIrr X hd).Equiv (prodIrr (fun j => X (σ j)) hd'))) :
    ∃ (h' : ℕ) (x : Fin h' → IrrGL k) (hd : ∑ a, (x a).1 = N), List.ofFn x = F ∧ Nonempty (π.Equiv (prodIrr x hd)) := by
  obtain ⟨y, hy, σ, rfl⟩ := perm_ofFn X F hF
  have hd' : ∑ j, (X (σ j)).1 = N := by
    rw [Equiv.sum_comp σ (fun j => (X j).1)]
    exact hd
  exact ⟨h, fun j => X (σ j), hd', hy, ⟨φ.trans (hR σ hd').some⟩⟩
end PositivityTheory.Gud.Fin
