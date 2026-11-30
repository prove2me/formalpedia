-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Small_exists_residue_23aef1e9cb92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:09.408123+00:00
-- url     : https://prove2.me/submissions/6a65bd57-2451-4285-b8db-49a83b5fa6d3

import Mathlib
import Definitions.hex_89.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsCycleSplitSmall
import Definitions.hex_24.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplit
import Definitions.hex_ed.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_LengthQuotientEqLengthH0
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_91.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMemSupport
import Definitions.hex_ff.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PointSecsLenSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_27.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitSmall
import Theorems.hex_45.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_comp_apply_c807c9273bfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace CycleSplit.Small
theorem _root_.solution {S : Type u} [CommRing S] {R : Type w} [CommRing R] [Algebra S R]
    (P : Ideal R) [P.IsPrime] :
    ∃ (K : Type w) (_ : Field K) (_ : Algebra S K) (ψ : R →ₐ[S] K), RingHom.ker ψ = P := by
  refine ⟨FractionRing (R ⧸ P), inferInstance, inferInstance,
    (IsScalarTower.toAlgHom S (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mkₐ S P), ?_⟩
  ext a
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom',
    ← map_zero (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))),
    (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
end CycleSplit.Small
end GroundTheory.Heights₂.Heights.Kleiman
