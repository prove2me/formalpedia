-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.props.avg_twKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:30:37.281385+00:00
-- url     : https://prove2.me/submissions/d32fe678-099f-4663-8470-fe5dc3ede399

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Definitions.hex_0c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPsdIsotropicRadicalStatement
import Definitions.hex_93.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_TwistedKernels_TwKerColElStable
import Theorems.hex_0d.hex_9b.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_twKer_colEl_stable
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_e9.hex_92.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_avgData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.props
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.U.Atom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.props
theorem _root_.solution (hB : Lv ψ h π s B) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) {z : V}
    (hz : z ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2))) :
    avg ψ h π ξ A z ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) := by
  obtain ⟨p, hp, -⟩ := exists_avgData h π ψ hB.cont hB.smooth ξ hA z ⊤ isOpen_univ
  rw [avg_eq h π ψ hp]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_)
  exact twKer_colEl_stable hB t hz
end PositivityTheory.RgUd.Form.LeviSmoothness.props
