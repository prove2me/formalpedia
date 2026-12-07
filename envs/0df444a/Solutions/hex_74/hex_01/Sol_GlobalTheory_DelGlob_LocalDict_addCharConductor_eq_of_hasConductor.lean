-- Prove2me | solution 1 for GlobalTheory.DelGlob.LocalDict.addCharConductor_eq_of_hasConductor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:46.782636+00:00
-- url     : https://prove2.me/submissions/d5263980-8d2d-4a19-99a3-c47bff144ed7

import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Theorems.hex_a8.hex_a3.Thm_GlobalTheory_DelGlob_LocalDict_ord_eq_ord
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e4.hex_7b.Thm_GroundTheory_LocalField_exists_normalizedValuation_eq
import Theorems.hex_61.hex_96.Thm_GroundTheory_LocalField_mem_valBall
import Theorems.hex_73.hex_1d.Thm_GroundTheory_LocalField_normalizedValuation_eq_exp_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.LocalDict
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}
namespace GlobalTheory.DelGlob.LocalDict
theorem _root_.solution (ψ : AddChar F Circle) (c : Fˣ)
    (h : GlobalTheory.SplitWeil.HasConductor ψ c) :
    GroundTheory.LocalField.addCharConductor ψ = GlobalTheory.SmGL.ord F c := by
  have key : ∀ n : ℤ, GroundTheory.LocalField.IsTrivialOn ψ n ↔ GlobalTheory.SmGL.ord F c ≤ n := by
    intro n
    obtain ⟨y, hy⟩ := GroundTheory.LocalField.exists_normalizedValuation_eq F (-n)
    have hball : ∀ z : F, z ∈ GroundTheory.LocalField.valBall F n ↔ valuation F z ≤ valuation F y := by
      intro z
      rw [GroundTheory.LocalField.mem_valBall, ← hy, GroundTheory.LocalField.normalizedValuation_le_iff]
    have e1 : GroundTheory.LocalField.IsTrivialOn ψ n ↔ ∀ z : F, valuation F z ≤ valuation F y → ψ z = 1 :=
      forall_congr' fun z => imp_congr_left (hball z)
    rw [e1, h y, ← GroundTheory.LocalField.normalizedValuation_le_iff, hy,
      GroundTheory.LocalField.normalizedValuation_eq_exp_ord c.ne_zero, WithZero.exp_le_exp, ord_eq_ord]
    omega
  unfold GroundTheory.LocalField.addCharConductor
  have hs : {n : ℤ | GroundTheory.LocalField.IsTrivialOn ψ n} = Set.Ici (GlobalTheory.SmGL.ord F c) := by
    ext n; exact key n
  rw [hs, csInf_Ici]
end GlobalTheory.DelGlob.LocalDict
