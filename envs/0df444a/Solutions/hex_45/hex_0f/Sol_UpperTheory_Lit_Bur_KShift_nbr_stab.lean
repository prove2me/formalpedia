-- Prove2me | solution 1 for UpperTheory.Lit.Bur.KShift.nbr_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:44:00.440105+00:00
-- url     : https://prove2.me/submissions/24ef8b3a-4a5c-4684-92ef-0584d382b342

import Mathlib
import Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_08.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightsCompactStabilizer
import Definitions.hex_63.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_KShift
import Theorems.hex_ff.hex_d6.Thm_UpperTheory_Lit_Bur_KShift_comm_apply
import Theorems.hex_fa.hex_1e.Thm_UpperTheory_Lit_Bur_KShift_mem_nbr_of_mem
import Theorems.hex_33.hex_f5.Thm_UpperTheory_Lit_Bur_KShift_apply_mem_nbr
import Theorems.hex_8a.hex_4f.Thm_CompanionTheory_D_gk_HwAlg_comm_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil



set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
open GlobalTheory.CompanionTheory.KLowSpan (kLowSpan KLower)
open PI.UpqRep (root)
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.KShift
variable {n : ℕ} {ε : Fin n → Bool}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {E : Fin n → Fin n → Module.End ℂ V}
namespace UpperTheory.Lit.Bur.KShift
theorem _root_.solution (hE : GlRel E) {A : Submodule ℂ V} (hA : KStab ε E A) : KStab ε E (nbr E A) := by
  intro c d he v hv
  have hle : nbr E A ≤ (nbr E A).comap (E c d) := by
    refine sup_le (fun s hs => mem_nbr_of_mem (hA c d he s hs)) (iSup_le fun p => ?_)
    rintro _ ⟨s, hs, rfl⟩
    show E c d (E p.1 p.2 s) ∈ nbr E A
    rw [comm_apply hE c d p.1 p.2 s]
    refine Submodule.add_mem _ (apply_mem_nbr (hA c d he s hs) _ _) (Submodule.sub_mem _ ?_ ?_)
    · split_ifs
      · exact apply_mem_nbr hs _ _
      · exact Submodule.zero_mem _
    · split_ifs
      · exact apply_mem_nbr hs _ _
      · exact Submodule.zero_mem _
  exact hle hv
end UpperTheory.Lit.Bur.KShift
