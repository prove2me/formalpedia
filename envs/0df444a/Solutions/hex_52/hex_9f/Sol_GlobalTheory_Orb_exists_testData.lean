-- Prove2me | solution 1 for GlobalTheory.Orb.exists_testData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:00:09.742088+00:00
-- url     : https://prove2.me/submissions/0bf6ccb1-0dc1-45d9-920e-83ed3de8b27f

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_4b.hex_c6.Thm_GlobalTheory_Orb_strictTorus_nonempty
import Theorems.hex_e5.hex_76.Thm_GlobalTheory_Orb_exists_isTestFin
import Theorems.hex_e7.hex_48.Thm_GlobalTheory_Orb_exists_auxiliaryPlace_not_mem_finset
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [instance] TypeData.acg TypeData.mod TypeData.fd
namespace GlobalTheory.Orb
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : ∀ v, IsSelfDualAt σ J L v)
    (μf : ∀ v, Measure (GLoc σ J v)) :
    ∃ (T : TypeData σ J L) (U : UnitaryAuxiliaryPlaceData σ J L) (ff : ∀ v, GLoc σ J v → ℂ), T.S.Nonempty ∧ IsTestFin T U μf ff := by
  obtain ⟨U₀, -⟩ := exists_auxiliaryPlace_not_mem_finset h hJ hL ∅
  obtain ⟨U, hU⟩ := exists_auxiliaryPlace_not_mem_finset h hJ hL {U₀.u}
  let T : TypeData σ J L :=
    { S := {U₀.u}
      frame := fun v => (Finset.mem_singleton.1 v.2).symm ▸ U₀.frame
      W := fun _ => ℂ
      τ := fun _ => GlobalTheory.SmGL.ofChar 1
      irred := fun _ => GlobalTheory.SmGL.isIrreducible_ofChar 1 }
  obtain ⟨t, ht⟩ := strictTorus_nonempty n U.ϖ
  obtain ⟨ff, hff, -⟩ := exists_isTestFin (T := T) hU μf (fun v => unitLoc σ J L v) (fun v => unitLoc_mem v.1) ht isFinFamily_unit
  exact ⟨T, U, ff, Finset.singleton_nonempty _, hff⟩
end GlobalTheory.Orb
