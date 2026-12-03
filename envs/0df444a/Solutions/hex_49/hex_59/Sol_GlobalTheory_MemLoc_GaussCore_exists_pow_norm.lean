-- Prove2me | solution 1 for GlobalTheory.MemLoc.GaussCore.exists_pow_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:32:21.279561+00:00
-- url     : https://prove2.me/submissions/408fc803-f420-4a25-b0ec-146245ddc6be

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjective
import Definitions.hex_82.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcrisStatement
import Definitions.hex_e9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisNormOfNonzeroStatement
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomialStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_52.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.GaussCore
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.GaussCore
theorem _root_.solution (x : Om l) (hx : x ≠ 0) :
    ∃ (t : ℕ) (s : ℤ), 0 < t ∧ ‖x‖ ^ t = (l : ℝ) ^ s := by
  have hi : IsIntegral ℚ_[l] x := Algebra.IsIntegral.isIntegral x
  have h0 : (minpoly ℚ_[l] x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi hx
  have hd := minpoly.natDegree_pos hi
  refine ⟨(minpoly ℚ_[l] x).natDegree, -((minpoly ℚ_[l] x).coeff 0).valuation, hd, ?_⟩
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    ← Padic.norm_eq_zpow_neg_valuation h0, one_div]
  exact Real.rpow_inv_natCast_pow (norm_nonneg _) hd.ne'
end GlobalTheory.MemLoc.GaussCore
