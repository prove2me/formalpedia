-- Prove2me | solution 1 for Formalism.L2.Ker.Base.isomOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:30.138596+00:00
-- url     : https://prove2.me/submissions/a07720a9-cb92-47a2-9f40-564543965b98

import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Theorems.hex_7d.hex_a5.Thm_Formalism_L2_Ker_matH_hOne
import Theorems.hex_21.hex_96.Thm_Formalism_L2_Ker_span_range_emb4_eq_top
import Theorems.hex_02.hex_e3.Thm_Formalism_L2_Ker_isoK_hermitian_sum_eq_emb4_hermitian_sum
import Theorems.hex_d8.hex_8d.Thm_Formalism_L2_Ker_blockFourfold_hOne_eq_hOne
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_04.hex_58.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_single_mem_stdL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H
open Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.Inhab (mem_stdL single_mem_stdL)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}
namespace Formalism.L2.Ker
namespace Base
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) :
    IsIsom (matH (blk4 (hOne B.L D.what₂.Tau))) (stdH B.L (Fin 4 × D.what₂.Tau))
      (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) := by
  rw [blockFourfold_hOne_eq_hOne]
  show ∀ x y, matH (hOne B.L (Fin 4 × D.what₂.Tau)) (B.gC x) (B.gC y) = matH (hOne B.L (Fin 4 × D.what₂.Tau)) x y
  have hS : ∀ x y, matH (hOne B.L (Fin 4 × D.what₂.Tau)) (B.gC (emb4 D x)) (B.gC (emb4 D y))
      = matH (hOne B.L (Fin 4 × D.what₂.Tau)) (emb4 D x) (emb4 D y) := by
    intro x y
    rw [show B.gC (emb4 D x) = _ from B.gC_spec x, show B.gC (emb4 D y) = _ from B.gC_spec y, matH_hOne, matH_hOne,
      isoK_hermitian_sum_eq_emb4_hermitian_sum]
  have h1 : ∀ y, ((matH (hOne B.L (Fin 4 × D.what₂.Tau))).flip (B.gC (emb4 D y))).comp
      (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))
      = (matH (hOne B.L (Fin 4 × D.what₂.Tau))).flip (emb4 D y) := by
    intro y
    refine LinearMap.ext_on (span_range_emb4_eq_top D) ?_
    rintro _ ⟨x, rfl⟩
    exact hS x y
  have h2 : ∀ u, (matH (hOne B.L (Fin 4 × D.what₂.Tau)) (B.gC u)).comp
      (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ))
      = matH (hOne B.L (Fin 4 × D.what₂.Tau)) u := by
    intro u
    refine LinearMap.ext_on (span_range_emb4_eq_top D) ?_
    rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun (h1 y) u
  intro x y
  exact LinearMap.congr_fun (h2 x) y
end Base
end Formalism.L2.Ker
