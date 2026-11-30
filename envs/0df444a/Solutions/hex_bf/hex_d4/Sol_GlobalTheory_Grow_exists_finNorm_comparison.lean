-- Prove2me | solution 1 for GlobalTheory.Grow.exists_finNorm_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:04:40.088441+00:00
-- url     : https://prove2.me/submissions/9f09b809-2871-499f-afc5-00666edaa0b8

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Theorems.hex_69.hex_1a.Thm_GlobalTheory_Grow_absFin_le_coord
import Theorems.hex_77.hex_df.Thm_GlobalTheory_Grow_exists_trace_eq_repr
import Theorems.hex_21.hex_57.Thm_GlobalTheory_Grow_coord_le_absFin
import Theorems.hex_66.hex_07.Thm_GlobalTheory_Grow_exists_absFin_bound
import Theorems.hex_8b.hex_24.Thm_GlobalTheory_Grow_finNorm_le_iff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (V : HSp D)
namespace GlobalTheory.Grow
theorem _root_.solution : ∃ K : HeightOneSpectrum (𝓞 D.host.F) → ℝ≥0, (Function.mulSupport K).Finite ∧
    ∀ v, 1 ≤ K v ∧ ∀ g : GA D V,
      finNorm V v g ≤ K v * normFin D.host.F v (bc (compFin D.host.F D.host.E v) (Formalism.L2.Theta.matHom V g)).1 ∧
      normFin D.host.F v (bc (compFin D.host.F D.host.E v) (Formalism.L2.Theta.matHom V g)).1 ≤ K v * finNorm V v g := by
  obtain ⟨b', hb⟩ := exists_trace_eq_repr (Module.finBasis D.host.F D.host.E)
  obtain ⟨K, hK, h⟩ := exists_absFin_bound (F := D.host.F) (Sum.elim (Module.finBasis D.host.F D.host.E) b')
  refine ⟨K, hK, fun v => ⟨(h v).1, fun g => ⟨(finNorm_le_iff V).2 fun i j k => ?_,
    (GlobalTheory.AdelicU.normFin_le_iff _ v).2 fun i j => ?_⟩⟩⟩
  · exact (coord_le_absFin _ hb v _ _).trans (mul_le_mul' ((h v).2 (.inr _))
      (GlobalTheory.AdelicU.absFin_le_normFin _ v (bc (compFin D.host.F D.host.E v) (Formalism.L2.Theta.matHom V g)).1 i j))
  · exact absFin_le_coord (Module.finBasis D.host.F D.host.E) v
      (compFin D.host.F D.host.E v ((Formalism.L2.Theta.matHom V g).1 i j)) (fun k => (h v).2 (.inl k))
      ((finNorm_le_iff V).1 le_rfl i j)
end GlobalTheory.Grow
