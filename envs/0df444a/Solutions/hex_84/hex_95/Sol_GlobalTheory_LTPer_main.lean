-- Prove2me | solution 1 for GlobalTheory.LTPer.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:54.17391+00:00
-- url     : https://prove2.me/submissions/524d71d0-123d-458f-907d-0735c4340425

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansionStatement
import Definitions.hex_8c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernelStatement
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZeroStatement
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Theorems.hex_dc.hex_57.Thm_GlobalTheory_LTPer_sum_sub_sum_mem
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_LTPer_ltSeries_eval
import Theorems.hex_7f.hex_49.Thm_GlobalTheory_LTPer_ltSeries_coeff_eq_zero
import Theorems.hex_93.hex_85.Thm_GlobalTheory_AcrisK_Ev_frob
import Theorems.hex_40.hex_a8.Thm_GlobalTheory_AcrisK_Ev_gal
import Theorems.hex_c3.hex_66.Thm_GlobalTheory_AcrisK_ev_log_hom
import Theorems.hex_79.hex_c9.Thm_GlobalTheory_AcrisK_ev_log_self
import Theorems.hex_37.hex_74.Thm_GlobalTheory_AcrisK_ev_ltLog
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_T_lubin_tate_endomorphism_unique
import Theorems.hex_ea.hex_3d.Thm_GlobalTheory_T_lubin_tate_log_ne_zero
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_T_lubin_tate_period_galois_expansion
import Theorems.hex_6c.hex_82.Thm_GlobalTheory_T_lubin_tate_period_theta_kernel
import Theorems.hex_6f.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_OL_resFinite_1895d1dcc471


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.LTPer
namespace GlobalTheory.LTPer
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l), LTData K χ π z →
    ∃ t : BK K, t ≠ 0 ∧ frobB K t = inK K (π : ↥K.1) * t ∧ ∀ g : ↥(GK K), galB g t = inK K (χ g : ↥K.1) * t := by
  intro l _ K χ π z hD
  haveI := Formalism.BasicNotions.Examples₂.LB.OL_resFinite K
  have hπ : Irreducible π := hD.1
  obtain ⟨hf, hE⟩ := GlobalTheory.T.lubin_tate_endomorphism_unique l K π hπ
  obtain ⟨ω, hω0, hθ, hφ, hg⟩ := GlobalTheory.T.lubin_tate_period_galois_expansion l K χ π z hD
  have hθ' : ω ∈ RingHom.ker (thetaK K) := hθ
  refine ⟨ltLog hπ hf ω hθ, GlobalTheory.T.lubin_tate_log_ne_zero l K π hπ _ hf ω hθ (GlobalTheory.T.lubin_tate_period_theta_kernel l K χ π z hD ω hω0 hθ hφ hg), ?_, fun g => ?_⟩
  · refine ev_log_self hπ hf hθ (y := frobq K ω) (fun n => ?_) (Ev.frob (ev_ltLog hπ hf ω hθ))
    rw [hφ, ltSeries_eval]
    exact sum_sub_sum_mem _ hθ' _ _ (fun j hj => ltSeries_coeff_eq_zero K π j hj) n
  · obtain ⟨a, ha, φ, hφE, -⟩ := hD.2.2.2.2 g
    have hy := hg g a φ ha hφE
    rw [(hE a φ).1 hφE] at hy
    rw [ev_log_hom hπ hf a hθ hy (Ev.gal g (ev_ltLog hπ hf ω hθ)), ← ha]
    rfl
end GlobalTheory.LTPer
