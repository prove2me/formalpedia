-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.mem_of_tame_generator_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:56.486484+00:00
-- url     : https://prove2.me/submissions/46905327-eb55-4189-a071-c65076d6fc0a

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_a3.hex_63.Thm_GlobalTheory_TameCharUnique_mem_of_tameGen
import Theorems.hex_94.hex_2a.Thm_GlobalTheory_WeilDeligne_exists_eq_zpow_mul
import Theorems.hex_fc.hex_70.Thm_GlobalTheory_WeilDeligne_mem_Wild


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable [IsAlgClosure E Ω] {h : IsPlaceOver A w}
namespace PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
theorem _root_.solution {M : Type*} [Monoid M] (f : Weil h →* M) (hf : GlobalTheory.WeilDeligne.IsSmooth f)
    (hw : ∀ σ : Weil h, (σ : G E Ω) ∈ GlobalTheory.WeilDeligne.Wild E A → f σ = 1)
    {γ0 : G E Ω} (hγ : Formalism.BasicNotions.TameGenAt A γ0) {φ : Weil h} (hφ : deg φ = -1)
    (S : Subgroup (Weil h)) (hS : ∀ σ, f σ = 1 → σ ∈ S)
    (h1 : (⟨γ0, GlobalTheory.WeilDeligne.Ine_le_Weil h hγ.1⟩ : Weil h) ∈ S) (h2 : φ ∈ S) (σ : Weil h) : σ ∈ S := by
  let S' : Subgroup (Ine A) := S.comap (ineIncl h)
  let K : Subgroup (Ine A) := (f.comp (ineIncl h)).ker
  have hKS : K ≤ S' := fun τ hτ => hS _ hτ
  have hKo : IsOpen (SetLike.coe K) := by
    unfold GlobalTheory.WeilDeligne.IsSmooth at hf
    exact hf
  have hcl : IsClosed (SetLike.coe S') :=
    Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hKS hKo)
  have hineS : ∀ τ : Ine A, τ ∈ S' := by
    refine GlobalTheory.TameCharUnique.mem_of_tameGen hγ S' hcl ?_ ?_
    · show ineIncl h ⟨γ0, hγ.1⟩ ∈ S
      have e : ineIncl h ⟨γ0, hγ.1⟩ = ⟨γ0, GlobalTheory.WeilDeligne.Ine_le_Weil h hγ.1⟩ :=
        Subtype.ext (coe_ineIncl h _)
      rw [e]
      exact h1
    · intro τ hτ
      show ineIncl h τ ∈ S
      apply hS
      apply hw
      rw [coe_ineIncl]
      exact mem_Wild.mpr hτ
  have hd : deg φ⁻¹ = 1 := by
    rw [deg_inv, hφ]
    rfl
  obtain ⟨τ, hτ⟩ := exists_eq_zpow_mul hd σ
  rw [hτ]
  exact S.mul_mem (S.zpow_mem (S.inv_mem h2) _) (hineS τ)
end PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
