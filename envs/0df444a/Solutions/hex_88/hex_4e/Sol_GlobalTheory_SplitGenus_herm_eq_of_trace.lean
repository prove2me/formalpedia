-- Prove2me | solution 1 for GlobalTheory.SplitGenus.herm_eq_of_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:23.28749+00:00
-- url     : https://prove2.me/submissions/bcd0538b-992d-40dc-93e5-ed22242f5243

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_HermModel_eq_zero_of_trace_mul_integer
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8e.hex_19.Thm_GlobalTheory_UnRep_ReflStep_herm_smul_left
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SplitGenus
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) {ξ : E} (hξ : ξ ≠ 0) {u v u' v' : Fin r → E}
    (h : ∀ a : 𝓞 E, Algebra.trace ℚ E (ξ * FD.herm G (a • u) v) = Algebra.trace ℚ E (ξ * FD.herm G (a • u') v')) :
    FD.herm G u v = FD.herm G u' v' := by
  have : ξ * (FD.herm G u v - FD.herm G u' v') = 0 := eq_zero_of_trace_mul_integer fun a => by
    have h1 := h a
    rw [show a • u = (a : E) • u from rfl, show a • u' = (a : E) • u' from rfl, herm_smul_left,
      herm_smul_left] at h1
    rw [← sub_eq_zero, ← map_sub] at h1
    rw [← h1]
    congr 1
    ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hξ)
end GlobalTheory.SplitGenus
