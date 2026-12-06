-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Loc.fixed_eq_zero_of_mem_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:28.793747+00:00
-- url     : https://prove2.me/submissions/3a5a3286-0a41-4a96-aa82-236ce8d54a4d

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_27.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FixedVectorVanishing_FixedEqZeroOfMemISup
import Theorems.hex_73.hex_20.Thm_PositivityTheory_Rg_BcB_Loc_sum_fixed_eq_zero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Loc
variable {G X V : Type} [Group G] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.Rg.BcB.Loc
theorem _root_.solution (ρ : Representation ℂ G V) (σ : Representation ℂ G X)
    (hσ : σ.IsIrreducible) {ι : Type} (f : ι → X →ₗ[ℂ] V)
    (hf : ∀ i g x, f i (σ g x) = ρ g (f i x)) (S : Set G)
    (hX : ∀ x, (∀ g ∈ S, σ g x = x) → x = 0) (φ : V)
    (hφ : φ ∈ ⨆ i, LinearMap.range (f i)) (hfix : ∀ g ∈ S, ρ g φ = φ) : φ = 0 := by
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup _ hφ
  exact sum_fixed_eq_zero ρ σ hσ f hf S hX s φ hs hfix
end PositivityTheory.Rg.BcB.Loc
