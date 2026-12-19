-- Prove2me | solution 1 for CVQKD.Energy.eveCoordinate_photonComplement
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:01.648299+00:00
-- url     : https://prove2.me/submissions/ded91409-58b8-4d23-bad4-d07681fc2662

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_f3.hex_1e.Def_CVQKD_Energy_OpticalDensity_GaussExt
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_bf.hex_d8.Def_CVQKD_Energy_RadialBall
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Theorems.hex_9c.hex_22.Thm_CVQKD_Energy_photonCutoff_apply

noncomputable section

/-! The established physical photon cutoff on the completed tensor with Eve.
All bounds hold on arbitrary vectors and arbitrary positive trace-class inputs. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical ENNReal
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (K : ℕ) (e : E) (v : EveSpace (Occupation M) E) :
    eveCoordinate e ((1 - evePhotonCutoff K : EveSpace (Occupation M) E →L[ℂ] _) v) =
      (1 - photonCutoff M K : Space M →L[ℂ] _) (eveCoordinate e v) := by
  apply lp.ext
  funext d
  simp only [eveCoordinate_apply, sub_apply, one_apply_eq_self,
    lp.coeFn_sub, Pi.sub_apply, photonCutoff_apply, evePhotonCutoff_apply]
  split_ifs <;> simp
