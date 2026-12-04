-- Prove2me | solution 1 for GlobalTheory.BSP.FlatDisc.exists_E_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:35:57.908481+00:00
-- url     : https://prove2.me/submissions/93b4a471-0ca8-40b5-a4e0-ab0242ffccda

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Theorems.hex_cb.hex_c1.Thm_GlobalTheory_BSP_FlatDisc_exists_eq_add
import Theorems.hex_f2.hex_55.Thm_Reformulated_AutPerF_Acris_exists_eq_add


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
theorem _root_.solution (bk : BK K) : ∃ Q : Polynomial (Wq l bk.a),
    bk.E = (X : bk.S) ^ bk.Ep.natDegree + (l : bk.S) * (Q : bk.S) := by
  obtain ⟨Q, hQ⟩ := exists_eq_add bk
  refine ⟨Q, ?_⟩
  change ((bk.Ep : Polynomial (Wq l bk.a)) : (Wq l bk.a)⟦X⟧) = _
  conv_lhs => rw [hQ]
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, map_natCast]
end GlobalTheory.BSP.FlatDisc
