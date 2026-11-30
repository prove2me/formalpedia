-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SpSummand.exists_mem_of_sumList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:36:15.965057+00:00
-- url     : https://prove2.me/submissions/e7670e05-0d06-490a-abf1-a8ad54c2e73d

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_WeilDeligne_SpSummand_not_hasCopy_zero
import Theorems.hex_39.hex_76.Thm_GlobalTheory_WeilDeligne_SpSummand_hasCopyW_mk
import Theorems.hex_af.hex_bc.Thm_GlobalTheory_WeilDeligne_SpSummand_hasCopyW_lpSum
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_WeilDeligne_SpSummand_powZeroW_lpSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable (ρ : Representation ℂ (Weil h) V) (k : ℕ) (c : Weil h → ℂ)
variable {ρ k c}
namespace GlobalTheory.WeilDeligne.SpSummand
theorem _root_.solution {α : Type} (F : α → WD h) (l : List α)
    (H : HasCopyW ρ k c (sumList (l.map F))) (Z : PowZeroW k (sumList (l.map F))) :
    ∃ p ∈ l, HasCopyW ρ k c (F p) ∧ PowZeroW k (F p) := by
  induction l with
  | nil =>
    exfalso
    change HasCopyW ρ k c (WD.lpZero h) at H
    rw [WD.lpZero, hasCopyW_mk] at H
    exact not_hasCopy_zero H
  | cons p l ih =>
    change HasCopyW ρ k c ((F p).lpSum (sumList (l.map F))) at H
    change PowZeroW k ((F p).lpSum (sumList (l.map F))) at Z
    obtain ⟨Z1, Z2⟩ := powZeroW_lpSum _ _ Z
    rcases hasCopyW_lpSum _ _ H with H1 | H2
    · exact ⟨p, List.mem_cons_self .., H1, Z1⟩
    · obtain ⟨q, hq, h1, h2⟩ := ih H2 Z2
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
end GlobalTheory.WeilDeligne.SpSummand
