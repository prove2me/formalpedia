-- Prove2me | solution 1 for UpperTheory.Cb.Mark.cxM_smul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:39:04.522957+00:00
-- url     : https://prove2.me/submissions/46ce3b10-34a9-4b84-950a-981c053e2bbf

import Mathlib
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Definitions.hex_d8.hex_45.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ComplexCountRegularMarkedPoints
import Theorems.hex_59.hex_b2.Thm_UpperTheory_Cb_Mark_eigL_smul
import Theorems.hex_49.hex_08.Thm_UpperTheory_Cb_Mark_toV_ne_zero
import Theorems.hex_29.hex_f4.Thm_UpperTheory_Cb_Mark_eigL_conj
import Theorems.hex_db.hex_11.Thm_Formalism_FourierDecayAlt_P_JFxE_rep_smul
import Theorems.hex_73.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_smul
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_14.Thm_Formalism_MainNotions_LocalOrbitGerms_grp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_d9.hex_1d.Thm_GlobalTheory_CxUnfold_rep_smul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_95.hex_fd.Thm_GlobalTheory_SegreCoord_rep_smul
import Theorems.hex_b7.hex_0a.Thm_GlobalTheory_T_pairWeight_invariant_form_group_conj
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.RootSumWeights GlobalTheory.CxUnfold
open scoped TensorProduct Classical
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Mark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F} {β : G.Cˣ}
variable (w : Polynomial G.F → ℂ → ℂ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t)
  (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ)
  (hf : ∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g) (hf' : ∀ k ∈ K', ∀ g, f' (k⁻¹ * g * k) = f' g)
include hf hf'
namespace UpperTheory.Cb.Mark
theorem _root_.solution (η : grp G β) (a : Ys G v β x t hx Kf K') (y : grp G β) :
    cxM w x t hx Kf f K' f' (η • a) (η * y * η⁻¹) = cxM w x t hx Kf f K' f' a y := by
  have hr := Projectivization.rep_nonzero a.2
  obtain ⟨c, hc0, hc⟩ := rep_smul G v β η a.2
  have he : eigL G v β (η * y * η⁻¹) (Projectivization.rep (η • a).2) =
      eigL G v β y (Projectivization.rep a.2) := by
    show eigL G v β (η * y * η⁻¹) (Projectivization.rep (η • a.2)) = _
    rw [hc, eigL_smul _ (toV_ne_zero η hr) hc0, eigL_conj η y hr]
  unfold cxM
  rw [he]
  exact GlobalTheory.T.pairWeight_invariant_form_group_conj p G v _ Kf f hf K' f' hf' β x t hx η a y
end UpperTheory.Cb.Mark
