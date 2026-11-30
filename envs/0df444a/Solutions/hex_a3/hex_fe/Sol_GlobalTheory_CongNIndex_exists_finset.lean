-- Prove2me | solution 1 for GlobalTheory.CongNIndex.exists_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:53:24.077847+00:00
-- url     : https://prove2.me/submissions/b7f13f08-1c4b-4315-a543-667df4c0fb4e

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets
import Theorems.hex_12.hex_39.Thm_GlobalTheory_CongNIndex_finite_quot
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CongNIndex
theorem _root_.solution (N : ℕ) (hN : 0 < N) :
    ∃ S : Finset (AfE F E)ˣ, ∀ k ∈ intU F E, ∃ s ∈ S, s⁻¹ * k ∈ congN F E N := by
  classical
  haveI := finite_quot F E N hN
  let I := Ideal.span {(N : RInt F E)}
  let f : (AfE F E)ˣ → (RInt F E ⧸ I)ˣ := fun k =>
    if h : k ∈ intU F E then Units.map (Ideal.Quotient.mk I).toMonoidHom (toU F E ⟨k, h⟩) else 1
  let g : (RInt F E ⧸ I)ˣ → (AfE F E)ˣ := fun q =>
    if h : ∃ k ∈ intU F E, f k = q then h.choose else 1
  refine ⟨(Set.finite_range g).toFinset, fun k hk => ?_⟩
  have hex : ∃ k' ∈ intU F E, f k' = f k := ⟨k, hk, rfl⟩
  have hg : g (f k) = hex.choose := dif_pos hex
  obtain ⟨hs, hfs⟩ := hex.choose_spec
  refine ⟨g (f k), (Set.finite_range g).mem_toFinset.2 ⟨_, rfl⟩, ?_⟩
  rw [hg]
  set s := hex.choose
  refine ⟨(toU F E ⟨s, hs⟩)⁻¹ * toU F E ⟨k, hk⟩, ?_, ?_⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    have h1 : f s = _ := dif_pos hs
    have h2 : f k = _ := dif_pos hk
    rw [← h1, ← h2, hfs]
  · ext
    simp only [map_mul, map_inv, Units.val_mul]
    rfl
end GlobalTheory.CongNIndex
