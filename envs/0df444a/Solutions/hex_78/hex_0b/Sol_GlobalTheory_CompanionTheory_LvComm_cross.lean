-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvComm.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:00:57.634874+00:00
-- url     : https://prove2.me/submissions/bcea164d-29c2-4835-b3d0-f8bcf3cd62bb

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
import Theorems.hex_9c.hex_ac.Thm_GlobalTheory_CompanionTheory_LvComm_anti_comm
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvComm
variable {R : Type} [Ring R]
namespace GlobalTheory.CompanionTheory.LvComm
theorem _root_.solution {n : ℕ} {c d c' d' L L' : Fin n → Fin n → R} (p q : Fin n)
    (hcc : ∀ a b a' b', c a b * c' a' b' + c' a' b' * c a b = 0)
    (hcd : ∀ a b a' b', c a b * d' a' b' + d' a' b' * c a b = 0)
    (hdc : ∀ a b a' b', d a b * c' a' b' + c' a' b' * d a b = 0)
    (hdd : ∀ a b a' b', d a b * d' a' b' + d' a' b' * d a b = 0)
    (hLL : ∀ a b a' b', Commute (L a b) (L' a' b'))
    (hLc : ∀ a b a' b', Commute (L a b) (c' a' b'))
    (hLd : ∀ a b a' b', Commute (L a b) (d' a' b'))
    (hMc : ∀ a b a' b', Commute (L' a b) (c a' b'))
    (hMd : ∀ a b a' b', Commute (L' a b) (d a' b')) :
    Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p))
      ((∑ a, ∑ b, L' a b * c' a b) + ∑ a, ∑ b, ∑ e, d' a e * c' b e * c' a b) := by
  have hXc : ∀ a b, Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p)) (c' a b) :=
    fun a b => (hLc p q a b).add_left (Commute.sub_left
      (Commute.sum_left _ _ _ fun r _ => anti_comm (hdc _ _ _ _) (hcc _ _ _ _))
      (Commute.sum_left _ _ _ fun r _ => anti_comm (hdc _ _ _ _) (hcc _ _ _ _)))
  have hXd : ∀ a b, Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p)) (d' a b) :=
    fun a b => (hLd p q a b).add_left (Commute.sub_left
      (Commute.sum_left _ _ _ fun r _ => anti_comm (hdd _ _ _ _) (hcd _ _ _ _))
      (Commute.sum_left _ _ _ fun r _ => anti_comm (hdd _ _ _ _) (hcd _ _ _ _)))
  have hXL : ∀ a b, Commute (L p q + (∑ r, d p r * c q r - ∑ r, d r q * c r p)) (L' a b) :=
    fun a b => (hLL p q a b).add_left (Commute.sub_left
      (Commute.sum_left _ _ _ fun r _ => ((hMd a b p r).symm).mul_left (hMc a b q r).symm)
      (Commute.sum_left _ _ _ fun r _ => ((hMd a b r q).symm).mul_left (hMc a b r p).symm))
  exact Commute.add_right
    (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      (hXL a b).mul_right (hXc a b))
    (Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      Commute.sum_right _ _ _ fun e _ => ((hXd a e).mul_right (hXc b e)).mul_right (hXc a b))
end GlobalTheory.CompanionTheory.LvComm
