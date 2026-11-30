-- Prove2me | solution 1 for GlobalTheory.MixedSignature.det_gram_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:41.562381+00:00
-- url     : https://prove2.me/submissions/8eea88ba-ee39-4216-a5bd-ae83159a4c23

import Mathlib
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightedSupDriftOnOrthonormalFrames
import Definitions.hex_5e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundOrthonormalFrame
import Theorems.hex_dd.hex_26.Thm_GlobalTheory_MixedSignature_signInv_comp
import Theorems.hex_e3.hex_bd.Thm_GlobalTheory_MixedSignature_traceGram_eq
import Theorems.hex_cf.hex_d7.Thm_GlobalTheory_FlagMahler_Qy_smul_le
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_FlagMahler_col_map_eq
import Theorems.hex_03.hex_84.Thm_GlobalTheory_FlagMahler_comb_bound
import Theorems.hex_20.hex_4f.Thm_GlobalTheory_FlagMahler_comp_le_Qy
import Theorems.hex_55.hex_51.Thm_GlobalTheory_FlagMahler_finite_int_sq
import Theorems.hex_86.hex_dd.Thm_GlobalTheory_FlagMahler_inv_lact
import Theorems.hex_53.hex_2f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_phi_mem
import Theorems.hex_dd.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianLatticeMaps_phi_phi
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
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.MixedSignature
theorem _root_.solution {y : X.Ψ → Matrix (Fin r) (Fin r) ℂ} (hy : Normal X G p y) (g : Basis ι ℤ X.Λ) :
    (Am X y g).det ≤ |(traceGram X G g).det| := by
  set T := LinearMap.toMatrix (frameBasis X hy g) (frameBasis X hy g) (signInv X p) with hTdef
  have hT : T * T = 1 := by
    rw [hTdef, ← LinearMap.toMatrix_comp, signInv_comp, LinearMap.toMatrix_id]
  have hT2 : |T.det| * |T.det| = 1 := by rw [← abs_mul, ← det_mul, hT, det_one, abs_one]
  have habs : |T.det| = 1 := by
    rcases mul_self_eq_one_iff.mp hT2 with h | h
    · exact h
    · linarith [abs_nonneg T.det]
  rw [traceGram_eq X hy g, det_mul, abs_mul, ← hTdef, habs, mul_one]
  exact le_abs_self _
end GlobalTheory.MixedSignature
