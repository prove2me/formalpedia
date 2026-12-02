-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:51:43.228645+00:00
-- url     : https://prove2.me/submissions/92112a65-f681-42cb-b9a2-46a8ac09b176

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_16.hex_de.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_canon
import Theorems.hex_ed.hex_b0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_refine
import Theorems.hex_0b.hex_bc.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module O M]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
theorem _root_.solution (b : Basis ι O M) (F : ℕ → Submodule O M) (hF : ∀ k, F (k + 1) ≤ F k)
    (hsat : ∀ k, Formalism.MainNotions.UnusedSlot80.UnivF.Sat (F k)) (K : ℕ) :
    ∃ b' : Basis ι O M, ∀ k ≤ K, F k = span O (b' '' {i | b' i ∈ F k}) := by
  have hanti : Antitone F := antitone_nat_of_succ_le hF
  induction K with
  | zero =>
    obtain ⟨b', S, hS⟩ := Formalism.MainNotions.UnusedSlot80.UnivF.adapted b (F 0) (hsat 0)
    refine ⟨b', fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact canon b' _ _ hS
  | succ K ih =>
    obtain ⟨b', hb'⟩ := ih
    obtain ⟨b'', hout, hspan, hP⟩ := refine b' {i | b' i ∈ F K} (F (K + 1))
      (by rw [← hb' K le_rfl]; exact hF K) (hsat _)
    refine ⟨b'', fun k hk => ?_⟩
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · have hkK : k ≤ K := by omega
      have hsub : {i | b' i ∈ F K} ⊆ {i | b' i ∈ F k} := fun i hi => hanti hkK hi
      have hD : b'' '' ({i | b' i ∈ F k} \ {i | b' i ∈ F K}) =
          b' '' ({i | b' i ∈ F k} \ {i | b' i ∈ F K}) :=
        Set.image_congr (fun i hi => hout i hi.2)
      have e1 : span O (b'' '' {i | b' i ∈ F k}) = span O (b' '' {i | b' i ∈ F k}) := by
        rw [← Set.union_sdiff_cancel hsub, Set.image_union, Set.image_union, span_union, span_union,
          hspan, hD]
      apply canon b'' (F k) {i | b' i ∈ F k}
      rw [e1]; exact hb' k hkK
    · obtain rfl : k = K + 1 := by omega
      exact hP
end Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
