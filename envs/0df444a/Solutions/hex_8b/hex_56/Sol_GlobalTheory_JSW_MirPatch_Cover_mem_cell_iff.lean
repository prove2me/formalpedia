-- Prove2me | solution 1 for GlobalTheory.JSW.MirPatch.Cover.mem_cell_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:10.87867+00:00
-- url     : https://prove2.me/submissions/e1c44c21-d8d4-4402-b622-7de8ef9c707d

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
import Definitions.hex_4c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirPatch GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.MirPatch.Cover
theorem _root_.solution (K : Subgroup (GL (Fin a) (Af E))) (q p : GA E a) :
    p ∈ cell K q ↔ ∃ u ∈ NA E a, GeneralLinearGroup.map (pFin E) (q⁻¹ * u⁻¹ * p) ∈ K := by
  constructor
  · rintro ⟨u, hu, k, hk, y, rfl⟩
    refine ⟨u, hu, ?_⟩
    have : q⁻¹ * u⁻¹ * (u * q * finGL E a k * infGL E a y) = finGL E a k * infGL E a y := by group
    rw [this, map_mul, pFin_finGL, pFin_infGL, mul_one]; exact hk
  · rintro ⟨u, hu, hk⟩
    refine ⟨u, hu, _, hk, GeneralLinearGroup.map (pInf E) (q⁻¹ * u⁻¹ * p), ?_⟩
    rw [mul_assoc (u * q), ← infGL_comm, infGL_mul_finGL]
    group
end GlobalTheory.JSW.MirPatch.Cover
