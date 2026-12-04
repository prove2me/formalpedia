-- Prove2me | solution 1 for GlobalTheory.MomT.FromComb.exists_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:27:33.609024+00:00
-- url     : https://prove2.me/submissions/ee90cd94-6f26-4993-9fb3-a7f4c6f14f2c

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.MomT.FromComb
theorem _root_.solution {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] (f : C(X, Y))
    (μ : C(X, ℂ_[p]) →L[ℂ_[p]] ℂ_[p]) (hμ : ‖μ‖ ≤ 1) :
    ∃ ν : C(Y, ℂ_[p]) →L[ℂ_[p]] ℂ_[p], ‖ν‖ ≤ 1 ∧ ∀ g, ν g = μ (g.comp f) := by
  let l : C(Y, ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun g => μ (g.comp f)
      map_add' := fun g g' => by rw [ContinuousMap.add_comp, map_add]
      map_smul' := fun c g => by rw [ContinuousMap.smul_comp, map_smul]; rfl }
  have hl : ∀ g, ‖l g‖ ≤ 1 * ‖g‖ := fun g => (μ.le_opNorm _).trans
    (mul_le_mul hμ ((ContinuousMap.norm_le _ (norm_nonneg g)).2 fun x => g.norm_coe_le_norm _) (norm_nonneg _) zero_le_one)
  exact ⟨l.mkContinuous 1 hl, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun g => rfl⟩
end GlobalTheory.MomT.FromComb
