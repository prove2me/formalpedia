-- Prove2me | solution 1 for GlobalTheory.MixedSignature.exists_bound_orthonormal_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:27.444215+00:00
-- url     : https://prove2.me/submissions/1eac75a3-a70f-4be1-b7a7-36ae4803417a

import Mathlib
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightedSupDriftOnOrthonormalFrames
import Definitions.hex_5e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundOrthonormalFrame
import Theorems.hex_dc.hex_a7.Thm_GlobalTheory_MixedSignature_reduce
import Theorems.hex_f1.hex_99.Thm_GlobalTheory_MixedSignature_exists_stab_of_basisType
import Theorems.hex_e6.hex_0f.Thm_GlobalTheory_MixedSignature_det_ne_of_gram
import Theorems.hex_bb.hex_f9.Thm_GlobalTheory_MixedSignature_finite_types
import Theorems.hex_9f.hex_d0.Thm_GlobalTheory_MixedSignature_norm_lact_le
import Theorems.hex_cf.hex_d7.Thm_GlobalTheory_FlagMahler_Qy_smul_le
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_FlagMahler_col_map_eq
import Theorems.hex_03.hex_84.Thm_GlobalTheory_FlagMahler_comb_bound
import Theorems.hex_20.hex_4f.Thm_GlobalTheory_FlagMahler_comp_le_Qy
import Theorems.hex_45.hex_f4.Thm_GlobalTheory_FlagMahler_det_ne_of_gram
import Theorems.hex_55.hex_51.Thm_GlobalTheory_FlagMahler_finite_int_sq
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_FlagMahler_finite_types
import Theorems.hex_86.hex_dd.Thm_GlobalTheory_FlagMahler_inv_lact
import Theorems.hex_53.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_phi_mem
import Theorems.hex_dd.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_phi_phi
import Theorems.hex_4c.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralBasisReduction_reduce
import Theorems.hex_9a.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_Am_posDef
import Theorems.hex_89.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_Ly_injective
import Theorems.hex_b5.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_Ly_surjective
import Theorems.hex_09.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_ipB_apply
import Theorems.hex_7e.hex_50.Thm_ReciprocityTheory_ChartRestriction_G_FD_QuadraticLatticeForms_quad_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MixedSignature
open ReciprocityTheory.ChartRestriction.G.FD NumberField Module Complex
open Matrix hiding col gram
open scoped ComplexConjugate
open QuadraticLatticeForms (ip ipB ipB_apply Ly Am Qy Ly_injective Ly_surjective quad_int Am_posDef)
open HermitianLatticeMaps (phi phi_f phi_zsum phi_mem phi_phi smul_coe coe_expand mulQ mulQ_apply)
open GlobalTheory.FlagMahler (col_map_eq inv_lact comp_le_Qy comb_bound Qy_smul_le finite_int_sq)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
  {G : Matrix (Fin r) (Fin r) E} {p : X.Ψ → ℕ}
namespace GlobalTheory.MixedSignature
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (p : X.Ψ → ℕ) (hG : G.det ≠ 0)
    {den : 𝓞 E} (hden : den ≠ 0)
    (hint : ∀ x ∈ X.Λ, ∀ y ∈ X.Λ, IsIntegral ℤ ((den : E) * herm G x y)) (ε : ℝ) (hm : 0 < ε) :
    ∃ R : ℝ, ∀ x, Orth X G p x → MinGe X ε x →
      ∃ γ : GL (Fin r) E, IsUStab G X.Λ γ ∧ ∀ τ a b, ‖lact γ x τ a b‖ ≤ R := by
  classical
  set n := finrank ℤ X.Λ with hn
  set C : ℝ := 2 ^ (n * (n - 1)) * |(traceGram X G (RealPlaceEmbeddings.zb X)).det| / ε ^ (n - 1) with hC
  have hfin := finite_types X (ι := Fin n) p hden hint C (9 ^ n / ε) (by positivity)
  have : Nonempty (Basis (Fin n) ℤ X.Λ) := ⟨RealPlaceEmbeddings.zb X⟩
  set rep := Function.invFun (basisType X G (ι := Fin n)) with hrep
  obtain ⟨R, hR⟩ := (hfin.image fun t => bound X G C (rep t)).bddAbove
  refine ⟨R, fun x hx hmin => ?_⟩
  have hw : Normal X G p (mat x) := fun τ => ⟨det_ne_of_gram (hx τ), hx τ⟩
  obtain ⟨f, hf, hr⟩ := reduce X hw hm hmin
  have hty : basisType X G f = basisType X G (rep (basisType X G f)) :=
    (Function.invFun_eq ⟨f, rfl⟩).symm
  obtain ⟨γ, hγ, -, hγi⟩ := exists_stab_of_basisType X hty
  refine ⟨γ, hγ, fun τ a b => (norm_lact_le X hG hw hf hγi hγ τ a b).trans (hR ?_)⟩
  refine ⟨basisType X G f, ⟨f, ⟨_, hw, hf, fun v i => ?_⟩, rfl⟩, rfl⟩
  refine (hr v i).trans (le_of_eq ?_)
  ring
end GlobalTheory.MixedSignature
