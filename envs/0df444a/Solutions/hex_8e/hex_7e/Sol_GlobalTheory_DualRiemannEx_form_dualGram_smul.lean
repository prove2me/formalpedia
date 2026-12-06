-- Prove2me | solution 1 for GlobalTheory.DualRiemannEx.form_dualGram_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:04:36.653569+00:00
-- url     : https://prove2.me/submissions/a6e12496-641c-4e92-8942-4c4f95e8a51a

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDualRiemannOf
import Theorems.hex_63.hex_66.Thm_GlobalTheory_HermFrame_form_smul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM)
open GlobalTheory.LieVB (omega unitSec dUnit)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualRiemannEx
namespace GlobalTheory.DualRiemannEx
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.PosDef)
    {t : ℝ} (ht : 0 < t) (u v : n → ℂ) :
    form (dualGram ((t : ℂ) • H)) u v = (t : ℂ)⁻¹ * form (dualGram H) u v := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : ((t : ℂ) • H)⁻¹ = (t : ℂ)⁻¹ • H⁻¹ :=
    inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ ht', mul_nonsing_inv _ hH.det_pos.ne'.isUnit, one_smul])
  rw [dualGram, dualGram, e, transpose_smul, form_smul]
end GlobalTheory.DualRiemannEx
