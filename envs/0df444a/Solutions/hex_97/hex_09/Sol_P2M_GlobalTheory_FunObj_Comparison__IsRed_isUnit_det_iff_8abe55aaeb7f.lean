-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:43.363872+00:00
-- url     : https://prove2.me/submissions/01d31ee4-6cc8-4f54-944a-0d1be8bc8392

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_b4.hex_30.Thm_P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_iff_23f0a013a808
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}
namespace GlobalTheory.FunObj.Comparison₂
namespace IsRed
theorem _root_.solution (h : IsRed φ ψ) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n S) :
    IsUnit (M.map φ).det ↔ ∃ g ∈ KO K n, g.val = M.map ψ := by
  rw [show (M.map φ).det = φ M.det from (φ.map_det M).symm, h.isUnit_iff]
  constructor
  · intro h1
    let ψ' : S →+* 𝒪[K] := ψ.codRestrict _ h.int
    have h2 : IsUnit (M.map ψ').det := by
      rw [show (M.map ψ').det = ψ' M.det from (ψ'.map_det M).symm]
      exact (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.2 h1
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h2
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    change (algebraMap 𝒪[K] K).mapMatrix u.val = _
    rw [hu]; rfl
  · rintro ⟨g, hg, e⟩
    have := valuation_det_of_mem_KO hg
    rwa [Matrix.GeneralLinearGroup.val_det_apply, e, show (M.map ψ).det = ψ M.det from (ψ.map_det M).symm] at this
end IsRed
end GlobalTheory.FunObj.Comparison₂
