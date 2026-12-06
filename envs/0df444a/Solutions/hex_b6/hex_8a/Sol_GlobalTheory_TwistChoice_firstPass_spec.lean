-- Prove2me | solution 1 for GlobalTheory.TwistChoice.firstPass_spec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:06:52.665394+00:00
-- url     : https://prove2.me/submissions/760e2534-726f-4676-a0ad-454f3b2c9aa8

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_98.hex_67.Thm_GlobalTheory_TwistChoice_GoodPack_psiOk
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_7b.hex_ff.Thm_GlobalTheory_TwistChoice_ReadsAt_overOnePair
import Theorems.hex_c2.hex_63.Thm_GlobalTheory_TwistChoice_ReadsAt_side
import Theorems.hex_5f.hex_7c.Thm_GlobalTheory_TwistChoice_SamePlace_readsAt
import Theorems.hex_32.hex_eb.Thm_GlobalTheory_TwistChoice_existsData
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.MainNotions
open NumberField Formalism.BasicNotions
end Formalism.MainNotions
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution {E : IntegralHeckeForms.XD D} {N0 : D.ntw.Tw → ℕ} (h : FirstInputs D E N0) (A : Finset ℕ) :
    FirstPass D E N0 A (firstPass D E N0 A) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, hG, hfin⟩ := h
  refine Classical.epsilon_spec (p := FirstPass D E N0 A) ?_
  obtain ⟨S, hS⟩ := existsData E N0 h1 h2 h3 h4 h5 hG
  have hA : (⋃ p ∈ A.filter Nat.Prime, placesOver D.host.E p).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => placesOver_finite_av _ p (Finset.mem_filter.1 hp).2.ne_zero
  obtain ⟨t, sd, hg, hd, hp, ha⟩ := hS fun _ => hA.toFinset
  haveI : Fintype (TwPl D) := hfin.fintype
  have hm : ∀ p, p ∈ Finset.univ.image t → ∃ w, t w = p := fun p hp => by simpa using hp
  refine ⟨(S, Finset.univ.image t), ⟨fun p hp => ?_, fun w hw => ?_, fun p hp' p' hp'' b b' hs => ?_,
    fun p hp' p' hp'' hne => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨w, rfl⟩ := hm p hp
    refine ⟨(hg w).1.inW1 hG w.2, (hg w).2.2.2.psiOk, fun P hP q hq hq' hPq => Finset.disjoint_left.1 (hd w) hP ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hq, hq'⟩) hPq
  · exact ⟨t ⟨w, hw⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), _, (hg ⟨w, hw⟩).1⟩
  · obtain ⟨w, rfl⟩ := hm p hp'
    obtain ⟨w', rfl⟩ := hm p' hp''
    obtain ⟨v, hv, hv'⟩ := (hg w).1.side hG b
    exact (hp w w' (hv.trans hG ((hs.readsAt hv').overOnePair hG (hg w').1))).symm
  · obtain ⟨w, rfl⟩ := hm p hp'
    obtain ⟨w', rfl⟩ := hm p' hp''
    exact ha hfin w w' fun h => hne (hp w w' h).symm
  · obtain ⟨w, rfl⟩ := hm p hp
    exact (hg w).2.2.2
