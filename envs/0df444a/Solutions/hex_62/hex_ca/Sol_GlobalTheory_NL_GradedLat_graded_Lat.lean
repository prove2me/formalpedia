-- Prove2me | solution 1 for GlobalTheory.NL.GradedLat.graded_Lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:09.299814+00:00
-- url     : https://prove2.me/submissions/13331e74-b663-4c4b-9db2-c831ef28fa8f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_NL_GradedLat_ne_zero_of_val
import Theorems.hex_8c.hex_0e.Thm_GlobalTheory_NL_GradedLat_zpow_ne_one
import Theorems.hex_24.hex_41.Thm_GlobalTheory_NL_GradedLat_graded_of_full
import Theorems.hex_94.hex_84.Thm_GlobalTheory_NL_GradedLat_latSpan_stable
import Theorems.hex_07.hex_be.Thm_GlobalTheory_NL_GradedLat_ex_gam
import Theorems.hex_03.hex_22.Thm_GlobalTheory_NL_Model_Lat_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.GradedLat
theorem _root_.solution {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {F : LocFon l P AI H} (C : LocCmpT l P AI H F) {K : FinExt l} {s : ℕ} {LL : FinExt l}
    (h : Good K s LL) (T : Lt K LL) (hT : IsCrys (P.PD K) T.ρ) (i : Let K) (ζ : ↥LL.1)
    (hζ : ζ ^ (l ^ s) = 1) (hF : Full (Di H h T i) (Lat C h T i ζ)) : Graded (Lat C h T i ζ) := by
  have hg := (H.W K s LL h).gam_gen
  have hv := (H.W K s LL h).v_l
  have h1 := (H.W K s LL h).s_pos
  have h2 := (H.W K s LL h).s_two
  rw [P.PD_p] at hv h2
  have hu := ne_zero_of_val _ h1 hg
  exact graded_of_full _ _ _ hu (zpow_ne_one _ Fact.out hv h1 h2 hg) hF
    (Model.Lat_coeff C h T i ζ)
    (latSpan_stable _ hu _ (fun x => (C.C K s LL h).tie.levB_supp T i ζ x)
      (fun x => ⟨_, ex_gam C h T hT i ζ hζ x⟩))
end GlobalTheory.NL.GradedLat
