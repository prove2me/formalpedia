-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosCech_kosD_4e22b53ef573
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:15.366522+00:00
-- url     : https://prove2.me/submissions/4647a9a2-3ddc-4b8e-882b-06c1e0af1a23

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
import Theorems.hex_cb.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_mul_restrict0_cd5cb46dc645
import Theorems.hex_25.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosD_apply_bd25c3afba9c
import Theorems.hex_59.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_kosExt_kosCech_261a2ff0556f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
theorem _root_.solution {V : Ideal (MRingOver S ι)} {R : ℕ} {z : Fin R → KH.CechC S ι (MRingOver S ι ⧸ V) 0}
    (hz : ∀ j, KH.cechD S ι (MRingOver S ι ⧸ V) 0 (z j) = 0) (p n : ℕ) (φ : KosC S ι V R (p + 1) n) :
    kosCech S ι V R p n (kosD z p n φ) = kosD z p (n + 1) (kosCech S ι V R (p + 1) n φ) := by
  funext J I
  have hsplit : kosD z p n φ J = ∑ j : Fin R, if j ∈ J.1 then 0 else
      (kosSign J.1 j) • (fun I' => restrict0 (z j) I' * kosExt φ (insert j J.1) I') := by
    funext I'
    rw [kosD_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · exact (zsmul_eq_mul (restrict0 (z j) I' * kosExt φ (insert j J.1) I') (kosSign J.1 j)).symm
  show KH.cechD S ι _ n (kosD z p n φ J) I = kosD z p (n + 1) (kosCech S ι V R (p + 1) n φ) J I
  rw [hsplit, map_sum, Finset.sum_apply, kosD_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_zero]; rfl
  · rw [map_zsmul, cechD_mul_restrict0 (hz j), kosExt_kosCech]
    exact zsmul_eq_mul (restrict0 (z j) I * KH.cechD S ι _ n (kosExt φ (insert j J.1)) I) (kosSign J.1 j)
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
