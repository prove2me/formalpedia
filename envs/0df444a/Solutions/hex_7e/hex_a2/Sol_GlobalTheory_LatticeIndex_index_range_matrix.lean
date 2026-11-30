-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.index_range_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:01:09.952702+00:00
-- url     : https://prove2.me/submissions/043a129b-b919-4b17-bf47-a29f4cc570be

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (m : Matrix (Fin n) (Fin n) (𝓞 E)) (hm : m.det ≠ 0) :
    (LinearMap.range m.mulVecLin).toAddSubgroup.index = (Algebra.norm ℤ m.det).natAbs := by
  classical
  have hinj : Function.Injective m.mulVecLin := by
    intro x y hxy
    have h0 : m.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hm h0)
  let N : Submodule ℤ (Fin n → 𝓞 E) := (LinearMap.range m.mulVecLin).restrictScalars ℤ
  let e : (Fin n → 𝓞 E) ≃+ N := AddEquiv.ofBijective
    ((m.mulVecLin.restrictScalars ℤ).codRestrict N (fun x => ⟨x, rfl⟩)).toAddMonoidHom
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have h1 := Submodule.natAbs_det_equiv N e
  have h2 : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → 𝓞 E) →+ N) =
      m.mulVecLin.restrictScalars ℤ := by
    ext x
    rfl
  have h3 : LinearMap.det m.mulVecLin = m.det := LinearMap.det_toLin' m
  rw [h2, LinearMap.det_restrictScalars, h3] at h1
  rw [AddSubgroup.index_eq_card, h1]
  rfl
end GlobalTheory.LatticeIndex
