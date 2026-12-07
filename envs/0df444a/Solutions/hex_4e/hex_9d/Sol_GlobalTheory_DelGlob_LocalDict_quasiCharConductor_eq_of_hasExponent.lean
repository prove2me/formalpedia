-- Prove2me | solution 1 for GlobalTheory.DelGlob.LocalDict.quasiCharConductor_eq_of_hasExponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:06.33921+00:00
-- url     : https://prove2.me/submissions/bbcd2f31-8099-4df9-927a-b7f1676788c7

import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Theorems.hex_85.hex_34.Thm_GlobalTheory_DelGlob_LocalDict_mem_unitFilt_iff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
theorem _root_.solution (χ : Fˣ →* ℂˣ) (a : ℕ) (h : GlobalTheory.LocLanglands.HasExponent χ a) :
    GroundTheory.LocalField.quasiCharConductor χ = a := by
  have hmem : ∀ n, GroundTheory.LocalField.unitFiltrationUnits F n ≤ χ.ker ↔
      ∀ x ∈ GlobalTheory.LocLanglands.unitFilt F n, χ x = 1 := by
    intro n
    constructor
    · intro hk x hx; exact MonoidHom.mem_ker.mp (hk ((mem_unitFilt_iff n x).1 hx))
    · intro hk x hx; exact MonoidHom.mem_ker.mpr (hk x ((mem_unitFilt_iff n x).2 hx))
  unfold GroundTheory.LocalField.quasiCharConductor
  apply le_antisymm
  · exact Nat.sInf_le ((hmem a).2 h.1)
  · by_contra hlt
    push_neg at hlt
    have hs : GroundTheory.LocalField.unitFiltrationUnits F
        (sInf {n : ℕ | GroundTheory.LocalField.unitFiltrationUnits F n ≤ χ.ker}) ≤ χ.ker :=
      Nat.sInf_mem (s := {n : ℕ | GroundTheory.LocalField.unitFiltrationUnits F n ≤ χ.ker}) ⟨a, (hmem a).2 h.1⟩
    obtain ⟨x, hx, hx'⟩ := h.2 _ hlt
    exact hx' (((hmem _).1 hs) x hx)
end GlobalTheory.DelGlob.LocalDict
