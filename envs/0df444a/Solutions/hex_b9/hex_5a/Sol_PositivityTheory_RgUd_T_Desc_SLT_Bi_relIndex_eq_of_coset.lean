-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_eq_of_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:24:58.126505+00:00
-- url     : https://prove2.me/submissions/5f660ee2-173b-4b6c-b0f5-67946e6cae93

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (H K : Subgroup (GL (Fin n) k)) (A N : AddSubgroup (Matrix (Fin n) (Fin n) k))
    (h1 : ∀ h ∈ H, h.val - 1 ∈ A) (h2 : ∀ a ∈ A, ∃ h ∈ H, h.val = 1 + a)
    (h3 : ∀ h ∈ H, ∀ x ∈ N, h.val * x ∈ N) (h4 : ∀ h, h ∈ K ↔ h.val - 1 ∈ N) :
    K.relIndex H = N.relIndex A := by
  let e : H ≃ A :=
    { toFun := fun x => ⟨(x : GL (Fin n) k).val - 1, h1 x x.2⟩
      invFun := fun a => ⟨(h2 a a.2).choose, (h2 a a.2).choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Units.ext
        rw [(h2 _ (h1 x x.2)).choose_spec.2]
        abel
      right_inv := fun a => by
        apply Subtype.ext
        change (h2 a a.2).choose.val - 1 = a
        rw [(h2 a a.2).choose_spec.2]
        abel }
  have key : ∀ x y : H, x⁻¹ * y ∈ K.subgroupOf H ↔ -(e x) + e y ∈ N.addSubgroupOf A := by
    intro x y
    rw [Subgroup.mem_subgroupOf, AddSubgroup.mem_addSubgroupOf, h4]
    have hx : (x : GL (Fin n) k) ∈ H := x.2
    have hinv : (x : GL (Fin n) k)⁻¹ ∈ H := H.inv_mem x.2
    change ((x : GL (Fin n) k)⁻¹ * (y : GL (Fin n) k)).val - 1 ∈ N ↔
      -((x : GL (Fin n) k).val - 1) + ((y : GL (Fin n) k).val - 1) ∈ N
    have h6 : -((x : GL (Fin n) k).val - 1) + ((y : GL (Fin n) k).val - 1) =
        (y : GL (Fin n) k).val - (x : GL (Fin n) k).val := by abel
    have h5 : ((x : GL (Fin n) k)⁻¹ * (y : GL (Fin n) k)).val - 1 =
        ((x : GL (Fin n) k)⁻¹).val * ((y : GL (Fin n) k).val - (x : GL (Fin n) k).val) := by
      rw [Units.val_mul, mul_sub, Units.inv_mul]
    rw [h5, h6]
    constructor
    · intro hN
      have := h3 _ hx _ hN
      rwa [← mul_assoc, Units.mul_inv, one_mul] at this
    · intro hN
      exact h3 _ hinv _ hN
  change Nat.card (H ⧸ K.subgroupOf H) = Nat.card (A ⧸ N.addSubgroupOf A)
  exact Nat.card_congr (Quotient.congr e fun x y => by
    rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    exact key x y)
end PositivityTheory.RgUd.T.Desc.SLT.Bi
