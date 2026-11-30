-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.sum_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:34.150609+00:00
-- url     : https://prove2.me/submissions/63fbb3d9-35e2-4f5c-bdfc-a55b000fa6e6

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
namespace PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Avg
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}
private theorem sum_transversal_add_eq_sum_of_periodic {G M : Type*} [AddCommGroup G] [AddCommMonoid M] (A H : AddSubgroup G)
    (T : Finset G) (hTA : ∀ t ∈ T, t ∈ A) (hu : ∀ a ∈ A, ∃! t, t ∈ T ∧ a - t ∈ H) (f : G → M)
    (hf : ∀ x y, y ∈ H → f (x + y) = f x) (a : G) (ha : a ∈ A) :
    ∑ t ∈ T, f (t + a) = ∑ t ∈ T, f t := by
  classical
  have key : ∀ x ∈ A, ∃ t, t ∈ T ∧ x - t ∈ H := fun x hx => (hu x hx).exists
  choose! r hrT hrH using key
  have hfr : ∀ x ∈ A, f x = f (r x) := by
    intro x hx
    have := hf (r x) (x - r x) (hrH x hx)
    rw [add_sub_cancel] at this
    exact this
  have huniq : ∀ x ∈ A, ∀ t ∈ T, x - t ∈ H → r x = t := by
    intro x hx t ht hxt
    exact (hu x hx).unique ⟨hrT x hx, hrH x hx⟩ ⟨ht, hxt⟩
  refine Finset.sum_nbij' (fun t => r (t + a)) (fun t => r (t - a)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact hrT _ (A.add_mem (hTA t ht) ha)
  · intro t ht
    exact hrT _ (A.sub_mem (hTA t ht) ha)
  · intro t ht
    have hx : t + a ∈ A := A.add_mem (hTA t ht) ha
    apply huniq _ (A.sub_mem (hTA _ (hrT _ hx)) ha) t ht
    have := H.neg_mem (hrH _ hx)
    convert this using 1
    abel
  · intro t ht
    have hx : t - a ∈ A := A.sub_mem (hTA t ht) ha
    apply huniq _ (A.add_mem (hTA _ (hrT _ hx)) ha) t ht
    have := H.neg_mem (hrH _ hx)
    convert this using 1
    abel
  · intro t ht
    exact hfr _ (A.add_mem (hTA t ht) ha)
end Avg
section Ball
end Ball
section Scal
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin N) k) V}
end Scal
end PositivityTheory.RgUd.Form.U.Shell
end
end

set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)} (hT : IsTr A H T) {v : V}
    (hv : FixH h π H v) {a : Fin (m + 1) → k} (ha : a ∈ A) :
    ∑ t ∈ T, π (colEl k m N h (t + a)) v = ∑ t ∈ T, π (colEl k m N h t) v := by
  apply sum_transversal_add_eq_sum_of_periodic A H T hT.2.2.1 hT.2.2.2 (fun x => π (colEl k m N h x) v) _ a ha
  intro x y hy
  beta_reduce
  rw [pi_colEl_add, hv y hy]
end PositivityTheory.RgUd.Form.U.Shell
