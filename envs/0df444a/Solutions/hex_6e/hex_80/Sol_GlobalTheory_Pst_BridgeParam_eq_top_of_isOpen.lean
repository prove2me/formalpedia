-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeParam.eq_top_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:03:32.713844+00:00
-- url     : https://prove2.me/submissions/a5c2dd5f-f566-446b-be99-099459ece445

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_d8.hex_75.Thm_GlobalTheory_MemLoc_frob_laws
import Theorems.hex_c9.hex_77.Thm_GlobalTheory_Pst_frobUr_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Pst.BridgeParam
theorem _root_.solution (S : Subgroup (GQ l)) (hopen : IsOpen (S : Set (GQ l)))
    (h1 : ∀ g : GQ l, (∀ c : ↥(MaximalUnramifiedExtension l), g c = c) → g ∈ S)
    (h2 : ∀ g : GQ l, (∀ c : ↥(MaximalUnramifiedExtension l), g c = frobUr l c) → g ∈ S) : S = ⊤ := by
  have : IsGalois ℚ_[l] (Om l) := {}
  have h3 := InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen hopen⟩
  have h4 : IntermediateField.fixedField S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hK : x ∈ MaximalUnramifiedExtension l := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (MaximalUnramifiedExtension l), IntermediateField.mem_fixedField_iff]
      exact fun f hf => hx f (h1 f fun c => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf _ c.2)
    obtain ⟨g, hg⟩ := GlobalTheory.MemLoc.FrobLaws.exists_ext (frobUr l)
    obtain ⟨c, hc⟩ := (GlobalTheory.MemLoc.frob_laws l (frobUr l) frobUr_root).2.2 ⟨x, hK⟩
      (Subtype.ext (by rw [← hg]; exact hx g (h2 g hg)))
    rw [IntermediateField.mem_bot]
    exact ⟨c, congrArg Subtype.val hc⟩
  have : (IntermediateField.fixedField S).fixingSubgroup = S := h3
  rw [← this, h4, IntermediateField.fixingSubgroup_bot]
end GlobalTheory.Pst.BridgeParam
