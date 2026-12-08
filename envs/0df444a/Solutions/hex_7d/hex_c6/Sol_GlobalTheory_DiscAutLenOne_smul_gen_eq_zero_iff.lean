-- Prove2me | solution 1 for GlobalTheory.DiscAutLenOne.smul_gen_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:38:39.695532+00:00
-- url     : https://prove2.me/submissions/941e83a1-ab28-41de-9dcc-33a40cb10bea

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
import Theorems.hex_ce.hex_05.Thm_GlobalTheory_DiscAutLenOne_div_mem_iff_one
import Theorems.hex_b6.hex_6e.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_crd_u
import Theorems.hex_42.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memB
import Theorems.hex_ec.hex_31.Thm_Formalism_L2_SG_Pf_fibreCountingData_crd_smul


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
theorem _root_.solution (J : JD h L 𝔭 b a) {i : Fin m} (hi : vF 𝔭 (a i) = 1) (c : 𝓞 K) :
    c • gen J i = 0 ↔ c ∈ extP K 𝔭 ^ 1 := by
  have := J.max.isPrime
  rw [gen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_smul, J.memB]
  constructor
  · intro H
    have := H i
    rw [crd_smul, J.crd_u, if_pos rfl, mul_one_div] at this
    exact (div_mem_iff_one J hi c).1 this
  · intro hc k
    rw [crd_smul, J.crd_u]
    split_ifs with hk
    · subst hk; rw [mul_one_div]; exact (div_mem_iff_one J hi c).2 hc
    · rw [mul_zero]; exact zero_mem _
end GlobalTheory.DiscAutLenOne
