-- Prove2me | solution 1 for GlobalTheory.TamOne.IntLocComplete.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:17.169431+00:00
-- url     : https://prove2.me/submissions/0b870af1-2824-4696-ad94-c21dd91fe0e5

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_b6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_GaussRingCompletionRename
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteLocalExtensionIdeal
import Theorems.hex_ae.hex_76.Thm_GlobalTheory_TamOne_IntLocComplete_tmul_eq_smul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IntLocComplete
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
attribute [local instance] ovAlg
namespace GlobalTheory.TamOne.IntLocComplete
theorem _root_.solution : Module.Finite (v.adicCompletionIntegers F) (intLoc F E v) := by
  classical
  let b := RingOfIntegers.basis E
  let N : Submodule (v.adicCompletionIntegers F) (intLoc F E v) :=
    Submodule.span _ (Set.range fun i => intLocIncl v (b i))
  have hincl : ∀ x : 𝓞 E, intLocIncl v x ∈ N := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have key : ∀ y : Fv F v ⊗[F] E, y ∈ intLoc F E v → ∃ h : y ∈ intLoc F E v, (⟨y, h⟩ : intLoc F E v) ∈ N := by
    intro y hy
    refine intLoc_induction (p := fun y => ∃ h : y ∈ intLoc F E v, (⟨y, h⟩ : intLoc F E v) ∈ N)
      (fun a ha x => ⟨tmul_mem_intLoc ha x, ?_⟩) ⟨zero_mem _, zero_mem N⟩
      (fun y z ⟨hy, hy'⟩ ⟨hz, hz'⟩ => ⟨add_mem hy hz, add_mem hy' hz'⟩)
      (fun y ⟨hy, hy'⟩ => ⟨neg_mem hy, neg_mem hy'⟩) hy
    rw [tmul_eq_smul v ha x]
    exact N.smul_mem _ (hincl x)
  refine ⟨⟨Finset.univ.image fun i => intLocIncl v (b i), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro ⟨y, hy⟩ -
  obtain ⟨_, h⟩ := key y hy
  exact h
end GlobalTheory.TamOne.IntLocComplete
