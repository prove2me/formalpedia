-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_interNum_extend_41073bbcbd53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:53:16.444349+00:00
-- url     : https://prove2.me/submissions/de480f8b-21de-49ed-a006-1dafa4f981d2

import Mathlib
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_72.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefExtendIso
import Theorems.hex_03.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_extend_8de29c115e95
import Theorems.hex_1b.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_twist_f773046ff6ff
import Theorems.hex_e2.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_twistSys_4216fcdfde9f
import Theorems.hex_16.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_tensorSub_a8190cdbb22f
import Theorems.hex_37.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_same_idealSys_de027b4ef1ec
import Theorems.hex_97.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_restrLen_eq_24da376f3323

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
theorem _root_.solution (hφ : Function.Bijective (algebraMap S F)) (Q : Kleiman.SubSystem S x Ω)
    (p' : Ideal (Kleiman.Poly F N)) :
    Kleiman.interNum p' ![Q.extend F] = Kleiman.interNum (p'.comap (map (algebraMap S F))) ![Q] := by
  have hL : ∀ i, Same (![Q] i) (![Q.extend F] i) := Fin.forall_fin_one.mpr (same_extend hφ Q)
  unfold Kleiman.interNum
  congr 1
  funext c
  unfold Kleiman.interSum
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [restrLen_eq hφ (same_idealSys hφ p')
    (same_twist hφ (same_tensorSub hφ hL T) (same_twistSys hφ (c : ℤ)))]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.NefExtendIso
