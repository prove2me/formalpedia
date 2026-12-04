-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BKDim.connecting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:37.263485+00:00
-- url     : https://prove2.me/submissions/25511333-ed7d-4e45-8f4a-1da40f6c3a46

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTmulOneOfFrobFixedOfMemFilZero
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_68.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamSubrepQuotientAndStrictness
import Definitions.hex_f2.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExact
import Theorems.hex_6e.hex_7c.Thm_GlobalTheory_CompanionTheory_BKDim_sub_fixed_mem
import Theorems.hex_2e.hex_4f.Thm_GlobalTheory_CompanionTheory_BKDim_cocycle_of_tmul_one
import Theorems.hex_f0.hex_da.Thm_GlobalTheory_CompanionTheory_BKDim_tensor_onto
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_05.hex_51.Thm_GlobalTheory_exists_tmul_one_of_frob_fixed_of_mem_fil_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BKDim
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.CompanionTheory.BKDim
theorem _root_.solution
    (h1 : ∀ (u : B) (w : BdR), ∃ (x : B) (y : BdR), y ∈ PD.Fil 0 ∧ x - PD.φ x = u ∧ PD.ι x - y = w)
    (h6 : LocalSituation.contCore PD) (hO : GoodO (Qp := Qp) LL O) (A : GRep G Qp LL O) :
    ∀ d₁ ∈ Dcris PD A.ρ, ∀ d₂ ∈ DdR PD A.ρ, ∃ (x : A.V ⊗[Qp] B) (y : A.V ⊗[Qp] BdR) (c : G → A.V),
      y ∈ FilV PD (LL := LL) (V := A.V) 0 ∧ x - φVB PD (LL := LL) (V := A.V) x = d₁ ∧
      ιV PD (LL := LL) (V := A.V) x - y = d₂ ∧ c ∈ finiteCocycles PD A.ρ ∧
      ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x := by
  intro d₁ h₁ d₂ h₂
  obtain ⟨x, y, hy, hx, hxy⟩ := tensor_onto PD (LL := LL) h1 d₁ d₂
  have key : ∀ g, ∃ v : A.V, actVB PD A.ρ g x - x = v ⊗ₜ[Qp] (1 : B) := fun g =>
    GlobalTheory.exists_tmul_one_of_frob_fixed_of_mem_fil_zero PD _
      (sub_fixed_mem PD A.ρ d₁ h₁ d₂ h₂ x y hy hx hxy g).1
      (sub_fixed_mem PD A.ρ d₁ h₁ d₂ h₂ x y hy hx hxy g).2
  choose c hc using key
  have hc' : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x := fun g => (hc g).symm
  have hcont : Continuous c :=
    h6 LL O hO A 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) x c
      (fun g => by rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add]; exact hc' g)
  exact ⟨x, y, c, hy, hx, hxy, ⟨⟨hcont, cocycle_of_tmul_one PD A.ρ x c hc'⟩, x, hc'⟩, hc'⟩
end GlobalTheory.CompanionTheory.BKDim
