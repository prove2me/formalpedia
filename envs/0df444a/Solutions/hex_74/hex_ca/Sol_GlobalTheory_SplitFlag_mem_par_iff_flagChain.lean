-- Prove2me | solution 1 for GlobalTheory.SplitFlag.mem_par_iff_flagChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:53:23.813482+00:00
-- url     : https://prove2.me/submissions/e9e22c8e-4eeb-4eea-86a3-25775da68962

import Mathlib
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_5c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagParabolicIffSplitPlaceChain
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_SplitFlag_exists_mulVec_eq_of_maps
import Theorems.hex_a3.hex_7c.Thm_GlobalTheory_SplitFlag_splitHom_mulVec_mem_wPart
import Theorems.hex_9d.hex_95.Thm_GlobalTheory_SplitFlag_flagChain_eq_X
import Theorems.hex_a8.hex_77.Thm_GlobalTheory_SplitFlag_flagChain_eq_perp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_SplitFlag_flagChain_of_le
import Theorems.hex_7d.hex_da.Thm_GlobalTheory_SplitFlag_flagChain_of_lt
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_SplitFlag_mem_extSub_iff_split
import Theorems.hex_26.hex_e8.Thm_GlobalTheory_SplitFlag_mem_wPart_comp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.SplitFlag
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)} (hc : Formalism.BasicNotions.CMData F E), IsCMExt F E hc.sig →
    IsHermND hc.sig V.gram → ∀ (τ : E →ₐ[F] Fv F v) (𝔉 : GlobalTheory.Cusp.IsoFlag V) (g : GlobalTheory.AdelicU.GLoc hc.sig V.gram v),
    g ∈ 𝔉.par hc (Fv F v) ↔ ∀ j, ∀ u ∈ GlobalTheory.SplitFlag.flagChain 𝔉 τ j,
      ((GlobalTheory.AdelicU.splitHom hc.sig V.gram τ g : GL (Fin V.rank) (Fv F v)) : Matrix (Fin V.rank) (Fin V.rank) (Fv F v)) *ᵥ u ∈
        GlobalTheory.SplitFlag.flagChain 𝔉 τ j := by
  intro F E _ _ _ _ _ _ V v hc h hJ τ 𝔉 g
  constructor
  · intro hg j u hu
    rcases le_or_gt (j : ℕ) 𝔉.k with hj | hj
    · rw [flagChain_of_le 𝔉 τ hj] at hu ⊢
      exact splitHom_mulVec_mem_wPart hc τ (Subgroup.mem_iInf.1 hg _) hu
    · rw [flagChain_of_lt 𝔉 τ hj] at hu ⊢
      exact splitHom_mulVec_mem_wPart hc τ (parab_le_perp (Subgroup.mem_iInf.1 hg _)) hu
  · intro H
    refine Subgroup.mem_iInf.2 fun i => mem_parab_iff_maps.2 fun y hy => ?_
    have H1 := H ⟨i, by omega⟩
    rw [flagChain_eq_X] at H1
    have H2 := H ⟨2 * 𝔉.k + 1 - i, by omega⟩
    rw [flagChain_eq_perp] at H2
    have key : ∀ τ' : E →ₐ[F] Fv F v, splitVec τ' (act hc V g y) =
        ((GlobalTheory.AdelicU.splitHom hc.sig V.gram τ' g : GL (Fin V.rank) (Fv F v)) : Matrix (Fin V.rank) (Fin V.rank) (Fv F v))
          *ᵥ splitVec τ' y := fun τ' => splitVec_matHom_mulVec τ' g y
    rw [mem_extSub_iff_split hc h τ] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · rw [key]
      exact H1 _ hy1
    · rw [key, mem_wPart_comp_iff hc h hJ τ]
      intro u hu
      obtain ⟨u₀, hu₀, rfl⟩ := exists_mulVec_eq_of_maps _ _ H2 u hu
      rw [pairing_splitHom]
      exact (mem_wPart_comp_iff hc h hJ τ).1 hy2 u₀ hu₀
end GlobalTheory.SplitFlag
