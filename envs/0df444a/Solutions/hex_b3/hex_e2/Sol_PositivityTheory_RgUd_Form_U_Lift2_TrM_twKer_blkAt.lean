-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.twKer_blkAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:20.329749+00:00
-- url     : https://prove2.me/submissions/f171f0e7-afc5-43cd-955c-ab8071c9a5e3

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_5c.hex_8e.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_lvlChar_congr
import Theorems.hex_62.hex_0d.Thm_PositivityTheory_RgUd_Form_U_Lift2_TrM_conj_derUnip
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Lift2.TrM
theorem _root_.solution (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (m : ℕ) (h' : m + 1 ≤ N) (g : GL (Fin (m + 1)) k) (y : V)
    (hy : y ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2))) :
    π (blkAt k (m + 1) N h' g) y ∈ twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) := by
  have hle : twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2)) ≤
      (twKer π (derUnip k N (m + 2)) (lvlChar k ψ N (m + 2))).comap (π (blkAt k (m + 1) N h' g)) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨⟨u, hu⟩, v, rfl⟩
    obtain ⟨hm, he⟩ := conj_derUnip m N h' g u hu
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨⟨_, hm⟩, π (blkAt k (m + 1) N h' g) v, ?_⟩
    rw [lvlChar_congr ψ N (m + 2) ⟨_, hm⟩ ⟨u, hu⟩ (fun r c hr => he r c (by omega)), map_sub, map_smul]
    congr 1
    show π (blkAt k (m + 1) N h' g) (π u v) =
      π (blkAt k (m + 1) N h' g * u * (blkAt k (m + 1) N h' g)⁻¹) (π (blkAt k (m + 1) N h' g) v)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  exact hle hy
end PositivityTheory.RgUd.Form.U.Lift2.TrM
