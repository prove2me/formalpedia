-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:01:09.665413+00:00
-- url     : https://prove2.me/submissions/7cd24c5f-2702-456e-8b0e-7658c87b13a9

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_16.hex_d6.Thm_Formalism_L2_DIV_lc_mem_colLat_one
import Theorems.hex_a3.hex_db.Thm_Formalism_L2_DIV_lc_mem_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution (d : 𝓞 K) (x : Fin n → K) :
    x ∈ bnd d ↔ ∀ a, algebraMap (𝓞 K) K d * x a ∈ (algebraMap (𝓞 K) K).range := by
  unfold bnd
  rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, lc_mem_colLat_one]
  refine forall_congr' fun a => ?_
  rw [lc_mem_one_iff, Pi.smul_apply, Algebra.smul_def, RingHom.mem_range]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
