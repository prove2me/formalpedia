-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.mem_atL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:59.523916+00:00
-- url     : https://prove2.me/submissions/d746d8b6-bd11-4e90-be5c-93aa3f3a99bf

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_47.hex_9a.Thm_UpperTheory_Reformulated_B_StandardLattice_mem_atL_iff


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
variable (V : Type) [AddCommGroup V] [Module K V]
attribute [local instance] rlModule
variable {V} [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution {L : Submodule (𝓞 K) V} {x : V} :
    x ∈ atL l K L ↔ ∃ s ∈ Ml l K, s • x ∈ L := by
  first | exact UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff .. | (apply UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff <;> assumption) | (intros; apply UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff <;> assumption) | (apply @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff <;> assumption) | (apply @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff <;> first | assumption | infer_instance) | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› ‹_› ‹_› ‹_› L x | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› ‹_› ‹_› ‹_› L | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› ‹_› ‹_› ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› ‹_› ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› V | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K ‹_› | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl K | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l hl | exact @UpperTheory.Reformulated.B.StandardLattice.mem_atL_iff l
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
