-- Prove2me | solution 1 for GlobalTheory.GalChar.hostFrame_localisationTwistCharacterCompat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:59:36.452252+00:00
-- url     : https://prove2.me/submissions/78d8b4aa-a49d-4bae-bab8-2aa4d10ea0c0

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_d9.hex_7a.Thm_GlobalTheory_GalChar_toQ_injective
import Theorems.hex_7a.hex_02.Thm_GlobalTheory_GalChar_continuous_units
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GalChar_AlmostIn_inv
import Theorems.hex_97.hex_87.Thm_GlobalTheory_GalChar_away_ae
import Theorems.hex_17.hex_15.Thm_GlobalTheory_GalChar_almostIn_of_valuesIn
import Theorems.hex_a8.hex_5f.Thm_GlobalTheory_GalChar_eq_of_frob
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_e2.hex_78.Thm_GlobalTheory_GalChar_isEmbedding_toQ
import Theorems.hex_9c.hex_6c.Thm_GlobalTheory_GalChar_continuous_ringHom
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_GalChar_odd_r
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_CoefEmbed_embedding_closed_integral
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
namespace GlobalTheory.GalChar
theorem _root_.solution (ha : IsGlobalArtin art) : LocalisationTwistCharacterCompat H C art := by
  intro l₀ _ O₀ _ _ _ _ _ _ _ hO₀ κ₀ hκ₀ ι₀ l _ O _ _ _ _ _ _ _ hO κ hκ ι hll K _ ε f₀ f hf₀ hf t ht j ψ hμ hη hδ
    n₀ n n' chi1 chi psiL h1 h2 h3
  have hl : l.Prime := Fact.out
  have hl0 : ((l : ℕ) : O₀) ≠ 0 := fun h => by
    have := congrArg (toQ κ₀) h
    rw [map_natCast, map_zero] at this
    exact hl.ne_zero (by exact_mod_cast this)
  have htc := continuous_ringHom hO₀ hO hl0 (GlobalTheory.CoefEmbed.embedding_closed_integral l O hO κ hκ).2.2.2 t
  haveI : T2Space O := (isEmbedding_toQ hO hκ).t2Space
  have hb : block (C.mu0 j * (delAt H C l * ψ)) C.eta R.r = block (C.mu0 j * delAt H C l₀) C.eta R.r * ψ := by
    rw [hll, block, block, ← mul_assoc (C.mu0 j), mul_right_comm]
  rw [hb] at h2
  refine eq_of_frob ha (continuous_units _ h2.2.1)
    ((continuous_units ((Units.map t.toMonoidHom).comp chi1) (htc.comp h1.2.1)).mul (continuous_units _ h3.2.1)) ?_
  filter_upwards [(((almostIn_of_valuesIn hμ).mul (almostIn_of_valuesIn hδ)).block hη (odd_r R)).inv, unr_ae ψ,
    unr_ae (block (C.mu0 j * delAt H C l₀) C.eta R.r), away_ae (E := H.E) l hl.ne_zero] with v ⟨y, hy⟩ u1 u2 hv A hA σ hσ
  have e1 := h1.frob ha (Or.inl (hll ▸ hv)) u2 hA hσ
  have e2 := h2.frob ha (Or.inl hv) (u2.mul u1) hA hσ
  have e3 := h3.frob ha (Or.inl hv) u1 hA hσ
  rw [HChar.val_inv, Units.val_inv_eq_inv_val] at hy
  have e4 := ht y (chi1 σ : O₀ˣ) (κ₀.injective (ι₀.injective (e1.trans (hy.symm.trans (hf₀ y).symm))))
  refine Units.ext (toQ_injective κ (ι.injective ?_))
  rw [e2, MonoidHom.mul_apply, Units.val_mul, map_mul, map_mul, e3, HChar.val_mul, Units.val_mul, mul_inv, ← hy, ← hf, e4]
  rfl
end GlobalTheory.GalChar
