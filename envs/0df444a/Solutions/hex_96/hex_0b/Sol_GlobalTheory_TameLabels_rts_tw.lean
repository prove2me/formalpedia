-- Prove2me | solution 1 for GlobalTheory.TameLabels.rts_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:22:32.930053+00:00
-- url     : https://prove2.me/submissions/32e06adf-2627-4008-a7bb-50807d63e579

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Theorems.hex_84.hex_d6.Thm_GlobalTheory_TameLabels_teich_injective
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameLabels
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW OccursOnLevelZero IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps TransferRows GalE
  LabelLaws BaseChangeRows ResidualTie)
variable (D : D7)
variable {D} {k : Fin 2} {v : D.nd.PlG k}
namespace GlobalTheory.TameLabels
theorem _root_.solution (L : D.naut.LP (D.naut.plGw k v)) {s s' : ℝ} (hs : Full (D.naut.lpTw L s))
    (hs' : Full (D.naut.lpTw L s')) : rts (D.naut.lpTw L s) = rts (D.naut.lpTw L s') := by
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  have h1 := D.ntypes.inertiaCharpoly_type k v _ hs.2
  have h2 := D.ntypes.inertiaCharpoly_type k v _ hs'.2
  rw [D.naut.inePol_tw _ _ _ (D.ntypes.tg_mem k v)] at h1 h2
  have h3 := congrArg Polynomial.roots (h1.symm.trans h2)
  have e : ∀ m : Multiset (Formalism.CyclotomicNorms.Fbar (D.host.g k)),
      ((m.map fun x => X - C (D.ntypes.teichC k x)).prod).roots = m.map (D.ntypes.teichC k) := fun m => by
    rw [← roots_multiset_prod_X_sub_C (m.map (D.ntypes.teichC k)), Multiset.map_map]; rfl
  rw [e, e] at h3
  exact Multiset.map_injective (teich_injective _ (D.ntypes.teichC_inj k)) h3
end GlobalTheory.TameLabels
