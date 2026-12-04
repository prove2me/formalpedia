-- Prove2me | solution 1 for GlobalTheory.DepthZeroBridge.redThrough_eq_of_val_sub_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:51.44417+00:00
-- url     : https://prove2.me/submissions/4c03fd0c-c543-47c8-83bf-0802ecdf5c67

import Mathlib
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionUnramifiedAtOnePlaceStatement
import Definitions.hex_c3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KummerCharacterFactorsAbsoluteGaloisAbelianizatiStatement
import Definitions.hex_61.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinInertiaIsUnitAtStatement
import Definitions.hex_1f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerApproxUnitAdicCompletionStatement
import Definitions.hex_b1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsResidueFieldEmbeddingPlaceOverStatement
import Definitions.hex_e7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRegularCharacterLabelRootProductStatement
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq GlobalTheory.SmGL Formalism.L2.NT
open GlobalTheory GlobalTheory.DepthZeroBridge
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DepthZeroBridge
theorem _root_.solution {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {l : ℕ} [Fact l.Prime]
    (κ : IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar l) {a b : Ω} (ha : a ∈ A) (hab : A.valuation (a - b) < 1) :
    redThrough A κ a = redThrough A κ b := by
  have hab' : a - b ∈ A := (A.valuation_le_one_iff _).mp hab.le
  have hb : b ∈ A := by
    have : b = a - (a - b) := by ring
    rw [this]; exact A.sub_mem ha hab'
  unfold redThrough
  rw [dif_pos ha, dif_pos hb]
  congr 1
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  show (⟨a, ha⟩ - ⟨b, hb⟩ : A) ∈ IsLocalRing.maximalIdeal A
  exact (A.valuation_lt_one_iff _).mpr hab
end GlobalTheory.DepthZeroBridge
