-- Prove2me | solution 1 for UpperTheory.V.Tower.step0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:02.651349+00:00
-- url     : https://prove2.me/submissions/21c9415e-1aac-4aa4-a812-0c9cbedddd29

import Mathlib
import Definitions.hex_4c.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_IdealNormClassCongr
import Definitions.hex_ab.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CokerDual
import Definitions.hex_ce.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerUniq
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LayerGen
import Definitions.hex_f5.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_CycMemPrincIff
import Definitions.hex_83.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_Imports
import Definitions.hex_f6.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ShaDGen
import Definitions.hex_5c.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenGal
import Definitions.hex_a8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
import Definitions.hex_55.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
import Definitions.hex_38.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankXRk
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_6b.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_ExistsDescends
import Theorems.hex_69.hex_4c.Thm_Formalism_GaloisCohomology_ldataExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_d5.Thm_UpperTheory_V_Base_cycU_levU
import Theorems.hex_0b.hex_5f.Thm_UpperTheory_V_LDataCardLeFinrank_shaLen_eq_shaInv
import Theorems.hex_13.hex_5f.Thm_UpperTheory_V_Tower_cokerDual
import Theorems.hex_4e.hex_0a.Thm_UpperTheory_V_Tower_desc
import Theorems.hex_01.hex_95.Thm_UpperTheory_V_Tower_layerGen
import Theorems.hex_90.hex_a5.Thm_UpperTheory_V_Tower_layerUniq
import Theorems.hex_00.hex_2f.Thm_UpperTheory_V_Tower_muQ
import Theorems.hex_9a.hex_83.Thm_UpperTheory_V_Tower_shaDGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Tower
variable {l : ℕ} [Fact l.Prime] {L₀ : Type} [Field L₀] [NumberField L₀] {Ω : Type} [Field Ω] [Algebra L₀ Ω] [IsAlgClosure L₀ Ω]
namespace UpperTheory.V.Tower
theorem _root_.solution (hμ : HasMuQ l L₀) {γ : G L₀ Ω} (hγ : IsGen l ⊤ γ) {e : ℤ} (he : e ≠ 0) (m : ℕ) (L₁ : Type) [Field L₁]
    [NumberField L₁] [Algebra L₀ L₁] (hL : IsLayer l m L₀ L₁) :
    shaInv L₁ l e = cokerLen (xTw l l (⊤ : Subgroup (G L₀ Ω)) e γ ^ l ^ m - 1) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L₀
  haveI : FiniteDimensional L₀ L₁ := Module.Finite.of_restrictScalars_finite ℚ L₀ L₁
  let j : L₁ →ₐ[L₀] Ω := IsAlgClosed.lift
  letI : Algebra L₁ Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower L₀ L₁ Ω := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  haveI : Algebra.IsAlgebraic L₀ Ω := IsAlgClosure.isAlgebraic
  haveI : IsAlgClosure L₁ Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := L₀) L₁⟩
  obtain ⟨D⟩ := Formalism.GaloisCohomology.ldataExists L₁ Ω l
  have hμ₁ : HasMuQ l L₁ := by
    obtain ⟨ζ, hζ⟩ := hμ
    exact ⟨_, hζ.map_of_injective (algebraMap L₀ L₁).injective⟩
  have hU := (layerUniq L₀ Ω l hμ).2.1 m L₁ hL
  obtain ⟨Φ, -⟩ := desc L₀ L₁ Ω l D e ⊤ he ((muQ L₁ Ω l).2.2.2.1 hμ₁).2 (by rw [hU, cycU_levU])
  have hg := ((layerGen L₀ Ω l hμ).2 γ hγ).2.2 m
  rw [← hU] at hg
  rw [← shaLen_eq_shaInv D, shaLen, Φ.length_eq, (shaDGen L₀ Ω l l ⊤ _ e _ isClosed_univ le_top hg).2, ← map_pow]
  exact (cokerDual l _ _ _ fun x φ => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, xTw_apply_apply]; rfl).symm
end UpperTheory.V.Tower
