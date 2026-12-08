-- Prove2me | solution 1 for GlobalTheory.DiscAutLenOne.discAut_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:58:55.16748+00:00
-- url     : https://prove2.me/submissions/f57e99ff-c722-4bde-8dd7-e27a9f53fd91

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataFurther
import Definitions.hex_33.hex_ed.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_NormOneMkIff
import Definitions.hex_5e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantModuleIsometriesEqNormOneResidues
import Theorems.hex_38.hex_08.Thm_GlobalTheory_DiscAutLenOne_end_eq_algebraMap
import Theorems.hex_6c.hex_eb.Thm_GlobalTheory_DiscAutLenOne_algebraMap_eq_zero_iff
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_DiscAutLenOne_cond_iff
import Theorems.hex_90.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_NormOneGroup_card_normOne
import Theorems.hex_68.hex_4e.Thm_Formalism_HermitianLattices_Ext_L3_NormOneGroup_cond_iff
import Theorems.hex_d7.hex_94.Thm_Formalism_HermitianLattices_Ext_L3_NormOneGroup_normOne_mk_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.DiscAutLenOne
open Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.fibreCountingData
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)} {m : ℕ}
  {b : Fin m → V} {a : Fin m → 𝓞 F}
namespace GlobalTheory.DiscAutLenOne
theorem _root_.solution (J : JD h L 𝔭 b a) {i : Fin m} (hi : vF 𝔭 (a i) = 1)
    (hj : ∀ j, j ≠ i → vF 𝔭 (a j) = 0) :
    discAut h ⊤ L 𝔭 = normRepCount K (extP K 𝔭 ^ 1) 1 1 := by
  let Φ : (𝓞 K ⧸ extP K 𝔭 ^ 1) →+* Module.End (𝓞 K) (DiscMod h ⊤ L 𝔭) :=
    Ideal.Quotient.lift _ (algebraMap _ _) fun c hc => (algebraMap_eq_zero_iff J hi hj c).2 hc
  have hΦ : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((algebraMap_eq_zero_iff J hi hj c).1 hz)
    · intro P
      obtain ⟨c, hc⟩ := end_eq_algebraMap J hj P
      exact ⟨Ideal.Quotient.mk _ c, hc⟩
  rw [discAut, ← NormOneGroup.card_normOne]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective Φ hΦ) fun z => ?_)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [NormOneGroup.normOne_mk_iff J.fix 𝔭 1 c, Equiv.ofBijective_apply]
  exact (cond_iff J hi hj c).symm
end GlobalTheory.DiscAutLenOne
