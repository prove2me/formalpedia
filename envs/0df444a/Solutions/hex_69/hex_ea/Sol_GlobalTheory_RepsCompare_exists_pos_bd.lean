-- Prove2me | solution 1 for GlobalTheory.RepsCompare.exists_pos_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:26.598286+00:00
-- url     : https://prove2.me/submissions/dc12286c-45b5-43ad-9603-2f123eb69678

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_e6.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SublevelSplitting
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSplitPlaceOfSplitPl
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_d5.hex_20.Thm_GlobalTheory_UnRep_FullReps_exists_nat_bd
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_UnRep_idempotent_adeles_small_matrices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RepsCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.FullReps GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.RepsCompare
theorem _root_.solution (V : HSp D) (N : ℕ) (e : Af D.host.F)
    (he : ∀ v : HeightOneSpectrum (𝓞 D.host.F), (N : 𝓞 D.host.F) ∈ v.asIdeal → e v = 0)
    (M : Matrix (Fin V.rank) (Fin V.rank) (RA D.host.F D.host.E))
    (hM : (e ⊗ₜ[D.host.F] (1 : D.host.E) : RA D.host.F D.host.E) • (M - 1) = M - 1) :
    ∃ t : ℕ, 0 < t ∧ t.Coprime N ∧ Bd (latC V) (t : 𝓞 D.host.E) M := by
  obtain ⟨-, -, hfg, hsp, -⟩ := latHat_eq_hat_and_gram D V
  obtain ⟨t, ht, hb⟩ := exists_nat_bd _ hfg hsp N e he M hM
  rcases t.eq_zero_or_pos with rfl | h0
  · obtain ⟨d, hd, h⟩ := (idempotent_adeles_small_matrices D.host.F D.host.E _ _ hfg hsp).2.1 M
    refine ⟨d, hd, by rw [(Nat.coprime_zero_left N).1 ht]; exact Nat.coprime_one_right d, fun z hz => ?_⟩
    have : ((1 : FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊗ₜ[D.host.F] ((d : 𝓞 D.host.E) : D.host.E) : RA D.host.F D.host.E) =
        (d : RA D.host.F D.host.E) := by
      rw [show ((d : 𝓞 D.host.E) : D.host.E) = (d : D.host.E) from map_natCast (algebraMap (𝓞 D.host.E) D.host.E) d]
      exact map_natCast (Algebra.TensorProduct.includeRight : D.host.E →ₐ[D.host.F] RA D.host.F D.host.E) d
    rw [this, Nat.cast_smul_eq_nsmul]
    exact h z hz
  · exact ⟨t, h0, ht, hb⟩
end GlobalTheory.RepsCompare
