-- Prove2me | solution 1 for GlobalTheory.BSP.FlatDisc.not_isUnit_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:31.436959+00:00
-- url     : https://prove2.me/submissions/9187a7b1-f665-42a5-b8a9-3e2c4dae3542

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Theorems.hex_b8.hex_59.Thm_GlobalTheory_BSP_FlatDisc_exists_E_eq
import Theorems.hex_1d.hex_ff.Thm_GlobalTheory_BSP_FlatDisc_theta_ev_E
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.FlatDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.FlatDisc
theorem _root_.solution (bk : BK K) : ¬ IsUnit bk.flat := by
  intro hu
  obtain ⟨Q, hQ⟩ := exists_E_eq bk
  have h := theta_ev_E bk
  rw [hQ, map_add, map_mul, map_pow, map_natCast, bk.ev_X, map_add, map_mul, map_pow, map_natCast] at h
  have h1 : IsUnit (Per.θ l (WittVector.teichmuller l bk.flat) ^ bk.Ep.natDegree) :=
    ((hu.map (WittVector.teichmuller l)).map (Per.θ l)).pow _
  rw [eq_neg_of_add_eq_zero_left h, IsUnit.neg_iff] at h1
  exact OC_l_not_unit l (isUnit_of_mul_isUnit_left h1)
end GlobalTheory.BSP.FlatDisc
