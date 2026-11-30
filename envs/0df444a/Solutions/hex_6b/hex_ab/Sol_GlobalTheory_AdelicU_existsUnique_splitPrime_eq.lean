-- Prove2me | solution 1 for GlobalTheory.AdelicU.existsUnique_splitPrime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:51:30.841182+00:00
-- url     : https://prove2.me/submissions/7fcec143-b773-43c2-b0ed-5e60ca983326

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_73.hex_85.Thm_GlobalTheory_AdelicU_splitPrime_injective
import Theorems.hex_8f.hex_6d.Thm_GlobalTheory_AdelicU_ncard_primesOver_le_two
import Theorems.hex_27.hex_a6.Thm_GlobalTheory_AdelicU_primesOver_eq_split
import Theorems.hex_ca.hex_55.Thm_GlobalTheory_AdelicU_nonempty_split_iff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.AdelicU
theorem _root_.solution (h : IsCMExt F E σ) {w w' : HeightOneSpectrum (𝓞 E)} (hne : w ≠ w')
    (hw : w.under (𝓞 F) = v) (hw' : w'.under (𝓞 F) = v) : ∃! τ : E →ₐ[F] Fv F v, splitPrime τ = w := by
  haveI := v.isMaximal
  have hm : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → u.asIdeal ∈ v.asIdeal.primesOver (𝓞 E) :=
    fun u hu => ⟨u.isPrime, ⟨hu ▸ rfl⟩⟩
  have h1 := ncard_primesOver_le_two h v
  obtain ⟨τ⟩ := (nonempty_split_iff h).2 (le_antisymm h1 ((Set.one_lt_ncard (IsDedekindDomain.primesOver_finite _ _)).2
    ⟨_, hm w hw, _, hm w' hw', fun e => hne (HeightOneSpectrum.ext e)⟩))
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb => splitPrime_injective h (ha.trans hb.symm)
  have h2 := hm w hw
  rw [primesOver_eq_split h τ] at h2
  rcases h2 with e | e <;> exact ⟨_, HeightOneSpectrum.ext e.symm⟩
end GlobalTheory.AdelicU
