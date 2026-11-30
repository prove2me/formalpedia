-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.exists_efh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:30.43382+00:00
-- url     : https://prove2.me/submissions/cd1c3d4f-fb2a-4c3f-bf84-0db481890f85

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
import Theorems.hex_6c.hex_97.Thm_UpperTheory_V_Z_Sym_Loc_CP_exists_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution {s : K} {β : Etau K τ} (hD : τ ^ 2 - 4 ≠ 0) (h2 : (2 : K) ≠ 0) (hs : s ≠ 0) (hβ : IsUnit β) {y₁ y₂ : Etau K τ}
    (hg : (y₂ * star y₁).im ≠ 0) : ∃ e f h, psi s β e y₁ = 0 ∧ psi s β e y₂ = y₁ ∧ psi s β f y₁ = y₂ ∧ psi s β f y₂ = 0 ∧
      psi s β h y₁ = -y₁ ∧ psi s β h y₂ = y₂ := by
  have n1 : (y₁ * star y₁).im = 0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_im]
  have n2 : (y₂ * star y₂).im = 0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.algebraMap_im]
  have h12 : (y₁ * star y₂).im = -(y₂ * star y₁).im := by
    rw [← im_star, star_mul, star_star]
  have hstar : ∀ (k : K) (x : Etau K τ), star (k • x) = k • star x := by
    intro k x; ext <;> simp <;> ring
  set G := (y₂ * star y₁).im with hG
  obtain ⟨e, he⟩ := exists_psi hD hs hβ y₁ ((2 * G)⁻¹ • y₁)
  obtain ⟨f, hf⟩ := exists_psi hD hs hβ y₂ ((-(2 * G))⁻¹ • y₂)
  obtain ⟨h, hh⟩ := exists_psi hD hs hβ y₁ (G⁻¹ • y₂)
  refine ⟨e, f, h, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [he, hf, hh, hstar, mul_smul_comm, im_smul, smul_eq_mul, n1, n2, h12, ← hG, zero_smul,
      mul_zero, zero_add, add_zero, smul_smul, ← add_smul]
  all_goals (ext <;> simp <;> field_simp <;> ring)
end UpperTheory.V.Z.Sym.Loc.CP
