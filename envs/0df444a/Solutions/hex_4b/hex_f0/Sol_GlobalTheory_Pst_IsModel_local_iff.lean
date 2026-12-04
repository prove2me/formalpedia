-- Prove2me | solution 1 for GlobalTheory.Pst.IsModel.local_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:56.955886+00:00
-- url     : https://prove2.me/submissions/945d0a70-1408-4800-9015-44351eeca56b

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_16.hex_8d.Thm_GlobalTheory_Pst_local_ext
import Theorems.hex_69.hex_bf.Thm_GlobalTheory_Pst_IsModel_enlarge
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable {Gw : Subgroup (Ω ≃ₐ[E] Ω)} (Bw : LocBridge l E Ω Gw O) {m : ℕ}
variable {Bw} {r : ↥Gw →* GL (Fin m) (Om l)}
namespace GlobalTheory.Pst
namespace IsModel
theorem _root_.solution {L₁ L₂ : FinExt l} {r₁ : ↥Gw →* GL (Fin m) ↥L₁.1}
    {r₂ : ↥Gw →* GL (Fin m) ↥L₂.1} (h₁ : IsModel Bw r L₁ r₁) (h₂ : IsModel Bw r L₂ r₂) :
    (Bw.IsCrysE P L₁ r₁ ↔ Bw.IsCrysE P L₂ r₂) ∧ (Bw.IsdRE P L₁ r₁ ↔ Bw.IsdRE P L₂ r₂) ∧
    (Bw.IsPotCrysE P L₁ r₁ ↔ Bw.IsPotCrysE P L₂ r₂) ∧
    ∀ (τ : E →+* Om l) (τ₁ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₁.1) (τ₂ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥L₂.1),
      IsInduced Bw τ τ₁ → IsInduced Bw τ τ₂ → ∀ a, Bw.multE P L₁ r₁ τ₁ a = Bw.multE P L₂ r₂ τ₂ a := by
  have l₁ : L₁.1 ≤ (supExt L₁ L₂).1 := le_sup_left
  have l₂ : L₂.1 ≤ (supExt L₁ L₂).1 := le_sup_right
  have e := IsModel.unique Bw r (h₁.enlarge l₁) (h₂.enlarge l₂)
  obtain ⟨a₁, b₁, c₁, d₁⟩ := local_ext P Bw l₁ r₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := local_ext P Bw l₂ r₂
  rw [e] at a₁ b₁ c₁ d₁
  refine ⟨a₁.symm.trans a₂, b₁.symm.trans b₂, c₁.symm.trans c₂, fun τ τ₁ τ₂ t₁ t₂ a => ?_⟩
  have et : (IntermediateField.inclusion l₁).comp τ₁ = (IntermediateField.inclusion l₂).comp τ₂ :=
    IsInduced.unique (Bw := Bw) (τ := τ) (L := supExt L₁ L₂) t₁ t₂
  rw [← d₁, ← d₂, et]
end IsModel
end GlobalTheory.Pst
