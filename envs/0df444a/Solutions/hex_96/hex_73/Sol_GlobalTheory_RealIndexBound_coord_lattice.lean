-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.coord_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:40.97745+00:00
-- url     : https://prove2.me/submissions/0c043c1c-e2d1-4b88-8942-1701c4d135ef

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_9d.Thm_GlobalTheory_OntoChain_coordMap_injective
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_OntoChain_range_coordMap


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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
  {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj ((R.toCx F).data F.cr false) P c}
  {w : ∀ j, (Fin (O.nZ j) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL)} {inc : P →* G}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution (j : Fin D.R.m) (hZ : ∀ x, x ∈ O.Zg j ↔ w j x ∈ R.WL F false j)
    (hM : ∀ x, x ∈ O.Ms j ↔ w j x ∈ supLat (R.FW j)) :
    Function.Injective ((withCoord O w).φ j) ∧ LinearMap.range ((withCoord O w).φ j) = O.Zg j ∧
      (((R.toCx F).data F.cr false).M j).map (((withCoord O w).φ j).restrictScalars (𝓞 D.what₂.LL)) =
        cut (O.Zg j) (O.Ms j) := by
  have hφ : ∀ z, w j ((withCoord O w).φ j z) = coordMap R F j z := fun z => (w j).apply_symm_apply _
  have hsur : ∀ x, w j x ∈ R.WL F false j → ∃ z, (withCoord O w).φ j z = x := fun x hx => by
    rw [← range_coordMap] at hx
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (w j).injective ((hφ z).trans hz)⟩
  have hmem : ∀ z, coordMap R F j z ∈ R.WL F false j := fun z => (range_coordMap j).le ⟨z, rfl⟩
  have hMz : ∀ z, z ∈ ((R.toCx F).data F.cr false).M j ↔ coordMap R F j z ∈ supLat (R.FW j) := fun z =>
    ⟨fun h => h.1.1, fun h => ⟨⟨h, (hmem z).1⟩, (hmem z).2⟩⟩
  refine ⟨(w j).symm.injective.comp (coordMap_injective j), le_antisymm ?_ fun x hx => hsur x ((hZ x).1 hx),
    le_antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hZ _).2 (hφ z ▸ hmem z)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hM _).2 (hφ z ▸ (hMz z).1 hz), (hZ _).2 (hφ z ▸ hmem z)⟩
  · rintro x ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := hsur x ((hZ x).1 h2)
    exact ⟨z, (hMz z).2 (hφ z ▸ (hM _).1 h1), rfl⟩
end GlobalTheory.RealIndexBound
