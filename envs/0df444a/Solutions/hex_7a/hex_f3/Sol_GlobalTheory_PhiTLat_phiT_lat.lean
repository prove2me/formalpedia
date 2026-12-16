-- Prove2me | solution 1 for GlobalTheory.PhiTLat.phiT_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:52:34.656801+00:00
-- url     : https://prove2.me/submissions/ee92bb83-8e94-4783-b77e-38d062cb26e4

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_da.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEqStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianLocalisationAdelicPointLatticeEqStatement
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsSameBadComponentsSameLocalization
import Theorems.hex_ac.hex_64.Thm_P2M_GlobalTheory_PhiTLat_localization_eq_of_semilocalization_eq__68a7a908d9fd
import Theorems.hex_38.hex_d7.Thm_GlobalTheory_PhiTLat_loc_mvL
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_PhiTLat_exists_over
import Theorems.hex_98.hex_09.Thm_GlobalTheory_PhiTLat_seam_locP
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_PhiTLat_loc_compan
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_PhiTLat_loc_latAd
import Theorems.hex_9b.hex_8f.Thm_GlobalTheory_PhiTLat_latAd_fg
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_30.hex_dd.Thm_GlobalTheory_CharVal_exists_over
import Theorems.hex_01.hex_03.Thm_GlobalTheory_InfAdeleCM_exists_over
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over
import Theorems.hex_c2.hex_30.Thm_GlobalTheory_TwU_AdTie_isChainTop
import Theorems.hex_dc.hex_b3.Thm_GlobalTheory_TwU_isChainTop_iff
import Theorems.hex_8d.hex_40.Thm_GlobalTheory_TwU_mem_ssRec
import Theorems.hex_36.hex_3e.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_exists_over_433e35f3a722


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
open Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhiTLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PhiTLat
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ j (hj : j ≤ D.R.m) β x x₁ p p₁,
    IsPtAd A a j hj β x p → IsPtAd A a j hj β x₁ p₁ →
    (∀ v ∈ plUnder D.host.F (ssRec t u μ), bc (prV (E := D.host.E) v) x₁.1 = bc (prV (E := D.host.E) v) x.1) →
    ∀ P : t.Pr.vT (t.word u), p₁.deco.1.at P.1 = p.deco.1.at P.1) := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a _ hTie j hj β x x₁ p p₁ hp hp₁ hx P
  have hSS := ((isChainTop_iff _ _ _ _ _ _ _ _ _).1 hTie.isChainTop).1
  have hmem : seamP t.seam P.1 ∈ ssRec t u μ :=
    (mem_ssRec t u μ P.1).2 (by classical rw [hSS]; exact Finset.mem_union_left _ P.2)
  obtain ⟨v, hv⟩ := exists_over (F := D.host.F) (seamP t.seam P.1)
  have hxv := hx v ⟨_, hmem, hv⟩
  refine seam_locP t.seam P.1 _ _ ?_
  rw [hp₁.lat, hp.lat]
  refine localization_eq_of_semilocalization_eq' _ ?_
  unfold latCo
  refine loc_mvL _ _ ?_
  refine loc_compan _ _ _ _ _ _ (latAd_fg _ ((St j hj).K β).lev.Lb_fin ((St j hj).K β).lev.Lb_span _)
    (latAd_fg _ ((St j hj).K β).lev.Lb_fin ((St j hj).K β).lev.Lb_span _) ?_
  exact loc_latAd D.sp.cm _ v hv _ ((St j hj).K β).lev.Lb_fin ((St j hj).K β).lev.Lb_span _ _ hxv
end GlobalTheory.PhiTLat
