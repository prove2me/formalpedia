-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_le_forall_torsion_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:27:59.871398+00:00
-- url     : https://prove2.me/submissions/d1f4f167-e5cf-46d9-93d2-34e45acbf0ac

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
import Theorems.hex_45.hex_a1.Thm_GroundTheory_Global_Elliptic_isAlgebraic_of_nsmul_eq_zero
import Theorems.hex_bb.hex_4a.Thm_GroundTheory_Arith_Abelian_finite_torsionBy_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {K : Type*} [Field K] [Algebra K ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L₀ : IntermediateField K ℂ) [FiniteDimensional K L₀]
    (A : WeierstrassCurve L₀) [A.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    ∃ M : IntermediateField K ℂ, FiniteDimensional K M ∧ L₀ ≤ M ∧
      ∀ (x y : ℂ) (h : (A.baseChange ℂ).toAffine.Nonsingular x y),
        m • (Point.some x y h : (A.baseChange ℂ).toAffine.Point) = 0 → x ∈ M ∧ y ∈ M := by
  classical
  set T := AddSubgroup.torsionBy (A.baseChange ℂ).toAffine.Point (m : ℤ)
  have : Finite T := finite_torsionBy_natCast (A.baseChange ℂ) hm
  let c : (A.baseChange ℂ).toAffine.Point → Set ℂ := fun P ↦
    match P with
    | .zero => ∅
    | .some x y _ => {x, y}
  have hc : ∀ P, (c P).Finite := fun P ↦ by
    rcases P with _ | ⟨x, y, h⟩
    · exact Set.finite_empty
    · exact (Set.finite_singleton y).insert x
  set S : Set ℂ := ⋃ P : T, c P.1
  have hSfin : S.Finite := Set.finite_iUnion fun P ↦ hc P.1
  have hcoord : ∀ z ∈ S, IsIntegral K z := by
    intro z hz
    obtain ⟨⟨P, hP⟩, hzP⟩ := Set.mem_iUnion.1 hz
    have hP' : m • P = 0 := (mem_torsionBy_natCast_iff _ m P).1 hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd hzP (Set.notMem_empty z)
    · obtain ⟨hx, hy⟩ := isAlgebraic_of_nsmul_eq_zero A hm h hP'
      have hz' : z = x ∨ z = y := hzP
      rcases hz' with rfl | rfl
      · exact isIntegral_trans (R := K) (A := L₀) _ hx.isIntegral
      · exact isIntegral_trans (R := K) (A := L₀) _ hy.isIntegral
  have : Finite S := hSfin.to_subtype
  have : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin hcoord
  refine ⟨L₀ ⊔ IntermediateField.adjoin K S, inferInstance, le_sup_left, fun x y h hP ↦ ?_⟩
  have hPT : (Point.some x y h : (A.baseChange ℂ).toAffine.Point) ∈ T :=
    (mem_torsionBy_natCast_iff _ m _).2 hP
  have hx : x ∈ S := Set.mem_iUnion.2 ⟨⟨_, hPT⟩, Set.mem_insert x _⟩
  have hy : y ∈ S := Set.mem_iUnion.2 ⟨⟨_, hPT⟩, Set.mem_insert_of_mem x rfl⟩
  exact ⟨le_sup_right (a := L₀) (IntermediateField.subset_adjoin K S hx),
    le_sup_right (a := L₀) (IntermediateField.subset_adjoin K S hy)⟩
end GroundTheory.Global.Elliptic
