-- Prove2me | solution 1 for GlobalTheory.AdelicU.eq_or_eq_comp_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:41:05.587916+00:00
-- url     : https://prove2.me/submissions/ec9a6322-cf41-4089-b085-80d2d8b9e8d7

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_AdelicU_comp_conj_ne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
theorem _root_.solution {K : Type} [Field K] [Algebra F K] (h : IsCMExt F E σ) (τ τ' : E →ₐ[F] K) :
    τ' = τ ∨ τ' = τ.comp σ := by
  by_contra hc
  push Not at hc
  have h3 := Fintype.two_lt_card_iff.2 ⟨τ', τ, τ.comp σ, hc.1, hc.2, (comp_conj_ne h τ).symm⟩
  have h4 := card_algHom_le_finrank F E K
  rw [Nat.card_eq_fintype_card, h.2.2.1] at h4
  exact absurd h3 (not_lt.2 h4)
end GlobalTheory.AdelicU
