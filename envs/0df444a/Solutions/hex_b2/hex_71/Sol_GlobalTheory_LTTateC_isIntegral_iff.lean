-- Prove2me | solution 1 for GlobalTheory.LTTateC.isIntegral_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:23:46.84712+00:00
-- url     : https://prove2.me/submissions/42e6f0b2-b984-424b-83d8-780cca7502a2

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_11.hex_44.Thm_GlobalTheory_LTTateC_mem_integer_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB
open GlobalTheory.LocDict GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Prism GlobalTheory.LTTilt GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}
variable {Ω : Type} [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
namespace GlobalTheory.LTTateC
theorem _root_.solution {K : FinExt l} (θ : Kbar w ≃+* Om l) (e : 𝒪[w.adicCompletion E] ≃+* ↥(OL K))
    (hθ : ∀ x : 𝒪[w.adicCompletion E], θ (algebraMap (w.adicCompletion E) (Kbar w) x) = ((e x : ↥K.1) : Om l))
    (y : Kbar w) : IsIntegral (w.adicCompletionIntegers E) y ↔ ‖θ y‖ ≤ 1 := by
  let s : ↥(w.adicCompletionIntegers E) ≃+* 𝒪[w.adicCompletion E] :=
    RingEquiv.subringCongr (s := (w.adicCompletionIntegers E).toSubring) (t := 𝒪[w.adicCompletion E])
      (Subring.ext fun x => (mem_integer_iff x).symm)
  have h1 : IsIntegral (w.adicCompletionIntegers E) y ↔ IsIntegral ↥(OL K) (θ y) :=
    ⟨fun h => h.map_of_comp_eq (s.trans e).toRingHom θ.toRingHom (RingHom.ext fun x => (hθ (s x)).symm),
      fun h => by
        have h2 := h.map_of_comp_eq (s.trans e).symm.toRingHom θ.symm.toRingHom (RingHom.ext fun x => by
          apply θ.injective
          show θ (algebraMap (w.adicCompletion E) (Kbar w) (e.symm x : 𝒪[w.adicCompletion E])) = θ (θ.symm _)
          rw [hθ, e.apply_symm_apply, θ.apply_symm_apply]
          rfl)
        exact θ.symm_apply_apply y ▸ h2⟩
  haveI : IsScalarTower ℤ_[l] ↥(OL K) (Om l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [h1, ← isIntegral_iff_norm_le]
  exact ⟨fun h => isIntegral_trans _ h, fun h => h.tower_top⟩
end GlobalTheory.LTTateC
