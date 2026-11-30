-- Prove2me | solution 1 for GlobalTheory.SeenSize.vFin_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:39.402416+00:00
-- url     : https://prove2.me/submissions/640ba7b5-9d23-4a28-b59c-871a30141e7b

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_b2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePlaceRelativeNormLeLocalSizePowStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceRelativeNormLeMaxEmbeddingPowStatement
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeigh
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_SeenSize_bc_fin_apply
import Theorems.hex_67.hex_26.Thm_P2M_GlobalTheory_SeenSize_mulVec_apply__e01117c42e86
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_c7.hex_9d.Thm_GlobalTheory_AdelicU_absFin_mul_le
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.HtOrth
open scoped NNReal TensorProduct
open GlobalTheory GlobalTheory.SeenSize
variable {D : D7}
namespace GlobalTheory.SeenSize
theorem _root_.solution (V : HSp D) (g : GA D V) (v : HeightOneSpectrum (𝓞 D.host.F)) (x : Fin V.rank → AE D) :
    vFin v (Formalism.L2.Theta.mt V g *ᵥ x) ≤
      htFin D.host.F v (Formalism.UG.bc (compFin D.host.F D.host.E v) (matHom V g)) * vFin v x := by
  refine Finset.sup_le fun i _ => ?_
  have hM : ∀ j, absFin D.host.F v (compFin D.host.F D.host.E v (Formalism.L2.Theta.mt V g i j)) ≤
      htFin D.host.F v (Formalism.UG.bc (compFin D.host.F D.host.E v) (matHom V g)) := fun j => by
    rw [← bc_fin_apply]
    exact (absFin_le_normFin D.host.F v _ i j).trans (le_htOf _ _)
  rw [mulVec_apply', map_sum]
  refine absFin_sum_le _ v _ _ fun j _ => ?_
  rw [map_mul]
  refine (absFin_mul_le _ v _ _).trans (mul_le_mul' (hM j) ?_)
  exact Finset.le_sup (f := fun i => absFin D.host.F v (compFin D.host.F D.host.E v (x i))) (Finset.mem_univ j)
end GlobalTheory.SeenSize
