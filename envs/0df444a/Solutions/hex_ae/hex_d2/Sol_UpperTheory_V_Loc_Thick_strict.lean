-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.strict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:04.796582+00:00
-- url     : https://prove2.me/submissions/9e66a6c1-d1e5-4813-a8f0-a188c46b2bbd

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_dd.hex_a0.Thm_UpperTheory_V_Loc_Thick_isDR_res_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_72.hex_7a.Thm_GlobalTheory_BKRightExact_DdR_res
import Theorems.hex_d1.hex_35.Thm_GlobalTheory_DRSubQuot_deRham_sub_quot
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
  {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V]
  [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] [FiniteDimensional LL V']
open GlobalTheory.BKRightExact
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (K : FinExt l) (ρ : Representation LL ↥(GK K) V)
    (ρ' : Representation LL ↥(GK K) V') (f : V →ₗ[LL] V') (hf : ∀ g x, f (ρ g x) = ρ' g (f x))
    (hs : Function.Surjective f) (h : IsDR ((PP l).PD K) ρ) (a : ℤ) :
      ∀ y ∈ DdR ((PP l).PD K) ρ' ⊓ FilV ((PP l).PD K) (LL := LL) (V := V') a,
        ∃ x ∈ DdR ((PP l).PD K) ρ ⊓ FilV ((PP l).PD K) (LL := LL) (V := V) a,
          AlgebraTensorModule.map f (LinearMap.id : Bdr l →ₗ[ℚ_[l]] Bdr l) x = y := by
  obtain ⟨T⟩ := tiedP l
  let L : FinExt l := ⟨⊥, inferInstance⟩
  letI : Algebra ↥L.1 LL :=
    ((algebraMap ℚ_[l] LL).comp (IntermediateField.botEquiv ℚ_[l] (Om l)).toRingEquiv.toRingHom).toAlgebra
  haveI : IsScalarTower ℚ_[l] ↥L.1 LL := IsScalarTower.of_algebraMap_eq fun x =>
    (congrArg (algebraMap ℚ_[l] LL) ((IntermediateField.botEquiv ℚ_[l] (Om l)).commutes x)).symm
  haveI : FiniteDimensional ↥L.1 LL := Module.Finite.of_restrictScalars_finite ℚ_[l] _ _
  letI : Module ↥L.1 V := Module.compHom V (algebraMap ↥L.1 LL)
  letI : Module ↥L.1 V' := Module.compHom V' (algebraMap ↥L.1 LL)
  haveI : IsScalarTower ↥L.1 LL V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower ↥L.1 LL V' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower ℚ_[l] ↥L.1 V := IsScalarTower.to₁₂₄ ℚ_[l] ↥L.1 LL V
  haveI : IsScalarTower ℚ_[l] ↥L.1 V' := IsScalarTower.to₁₂₄ ℚ_[l] ↥L.1 LL V'
  haveI : FiniteDimensional ↥L.1 V := Module.Finite.trans LL V
  haveI : FiniteDimensional ↥L.1 V' := Module.Finite.trans LL V'
  obtain ⟨-, h3⟩ := (GlobalTheory.DRSubQuot.deRham_sub_quot l _ _ T K L V (res ↥L.1 ρ) V' (res ↥L.1 ρ')
      (f.restrictScalars ↥L.1) hf).2 hs ((isDR_res_iff _ ↥L.1 ρ).2 h)
  rw [DdR_res, DdR_res] at h3
  intro y hy
  obtain ⟨x, hx, hxy⟩ := h3 a y ⟨hy.1, hy.2⟩
  exact ⟨x, ⟨hx.1, hx.2⟩, hxy⟩
end UpperTheory.V.Loc.Thick
