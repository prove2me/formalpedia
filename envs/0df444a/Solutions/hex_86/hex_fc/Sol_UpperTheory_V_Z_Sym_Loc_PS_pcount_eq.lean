-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.pcount_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:36:25.698381+00:00
-- url     : https://prove2.me/submissions/67356d87-1229-4987-8fcc-4f211b3fdc7b

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_36.hex_cd.Thm_UpperTheory_V_Z_Sym_Loc_PS_gs_fin
import Theorems.hex_7c.hex_63.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_ml
import Theorems.hex_e5.hex_70.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ex
import Theorems.hex_ac.hex_29.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_ml
import Theorems.hex_19.hex_37.Thm_UpperTheory_V_Z_Sym_Loc_PS_gen_uniq
import Theorems.hex_4e.hex_de.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_C_of_sq
import Theorems.hex_53.hex_58.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_qU
import Theorems.hex_59.hex_7b.Thm_UpperTheory_V_Z_Sym_Loc_PS_qU_mem
import Theorems.hex_d2.hex_d1.Thm_UpperTheory_V_Z_Sym_Loc_PS_qU_val
import Theorems.hex_88.hex_60.Thm_UpperTheory_V_Z_Sym_Loc_PS_sc_mem
import Theorems.hex_2c.hex_b3.Thm_UpperTheory_V_Z_Sym_Loc_wCard
import Theorems.hex_f5.hex_7b.Thm_UpperTheory_isLattice_iff_fixedPoint_quadraticTorus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) (t : Kˣ) (a b : (Etau K τ)ˣ)
    (h1 : ∀ y : (Etau K τ)ˣ, ∃ z, ∃ c ∈ Cint O τ, y = a * c * z ^ 2 ∨ y = b * c * z ^ 2)
    (h2 : ∀ z : (Etau K τ)ˣ, z ^ 2 * a * b⁻¹ ∈ Cint O τ → z ∈ Cint O τ) :
    pcount O τ t = ((Gs O τ t a ∪ Gs O τ t b).ncard : ℂ) := by
  letI := quoAct τ
  have hs : ∀ (z : (Etau K τ)ˣ) (S : Set (Etau K τ)), z • S = ml (qU z) S := fun z S => by
    rw [ml, qU_val]; rfl
  have hf : ∀ (z : (Etau K τ)ˣ) (S : Set (Etau K τ)), IsFixP O τ t S → IsFixP O τ t (z • S) := fun z S h => by
    rw [hs]; exact fix_ml _ (by simpa [nU_qU] using h)
  have hC : ∀ a, ∀ z ∈ Cint O τ, ∀ S ∈ Gs O τ t a, z • S ∈ Gs O τ t a := by
    rintro a z hz S ⟨h, c, hc, hg⟩
    refine ⟨hf z S h, _, mul_mem (qU_mem hz) hc, ?_⟩
    rw [hs, mul_left_comm]; exact gen_ml hg _
  have hE : ∀ a c z S, c ∈ Cint O τ → IsFixP O τ t S → Gen O τ S (a * c * z ^ 2) → z⁻¹ • S ∈ Gs O τ t a := by
    intro a c z S hc h hg
    refine ⟨hf _ S h, c * sc τ (nU z), mul_mem hc (sc_mem _), ?_⟩
    rw [hs]
    convert gen_ml hg (qU z⁻¹) using 1
    rw [qU, inv_inv]
    apply mul_left_cancel (a := z ^ 2)
    rw [← mul_assoc (z ^ 2) (_ * _) (_ * _ * _), ← mul_assoc (z ^ 2) (z⁻¹ ^ 2), ← mul_pow, mul_inv_cancel, one_pow, one_mul]
    ac_rfl
  have hU : ∀ a b z S, S ∈ Gs O τ t a → z • S ∈ Gs O τ t b → z ^ 2 * a * b⁻¹ ∈ Cint O τ := by
    rintro a b z S ⟨-, c, hc, hg⟩ ⟨-, c', hc', hg'⟩
    rw [hs] at hg'
    have := mul_mem (mul_mem (mul_mem hc' (gen_uniq hg' (gen_ml hg (qU z)))) (inv_mem hc)) (sc_mem (nU z))
    convert this using 1
    rw [qU, map_inv, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    abel
  rw [← wCard _ _ (Cint O τ) {S | IsFixP O τ t S} _ hf ?_ ((gs_fin L hτ t a).union (gs_fin L hτ t b)) ?_ ?_ ?_]
  · unfold pcount
    congr 1
  · rintro S (h | h) <;> exact h.1
  · rintro z hz S (h | h)
    · exact Or.inl (hC _ z hz S h)
    · exact Or.inr (hC _ z hz S h)
  · intro S h
    obtain ⟨y, hy⟩ := gen_ex L hτ ((UpperTheory.isLattice_iff_fixedPoint_quadraticTorus O K Δ τ L hτ S).1 t h)
    obtain ⟨z, c, hc, rfl | rfl⟩ := h1 y
    · exact ⟨_, Or.inl (hE _ _ _ _ hc h hy)⟩
    · exact ⟨_, Or.inr (hE _ _ _ _ hc h hy)⟩
  · intro z S h h'
    refine ⟨z, ?_, rfl⟩
    rcases h with h | h <;> rcases h' with h' | h'
    · exact mem_C_of_sq (by simpa using hU _ _ _ _ h h')
    · exact h2 z (hU _ _ _ _ h h')
    · refine inv_mem_iff.1 (h2 z⁻¹ ?_)
      convert inv_mem (hU _ _ _ _ h h') using 1
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow]
      abel
    · exact mem_C_of_sq (by simpa using hU _ _ _ _ h h')
end UpperTheory.V.Z.Sym.Loc.PS
