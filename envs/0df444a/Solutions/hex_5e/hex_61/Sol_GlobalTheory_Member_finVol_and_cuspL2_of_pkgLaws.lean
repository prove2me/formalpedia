-- Prove2me | solution 1 for GlobalTheory.Member.finVol_and_cuspL2_of_pkgLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:38.75917+00:00
-- url     : https://prove2.me/submissions/e57d4c90-5409-421e-8b72-0ccab5271fd2

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_c5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_L2FiniteVolumePackageLaws
import Theorems.hex_eb.hex_e8.Thm_GlobalTheory_Member_norm_embedding_xi_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_Pj_adelMeas_of_aut
import Theorems.hex_fd.hex_d7.Thm_Formalism_L2_Pj_aeDom_of
import Theorems.hex_78.hex_27.Thm_Formalism_L2_Pj_cusp_L2_of_measurable
import Theorems.hex_66.hex_0d.Thm_Formalism_L2_Pj_dict_dom_of
import Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Pj_finVol_of_volTie
import Theorems.hex_09.hex_db.Thm_Formalism_L2_Pj_l2Def_of_cusp
import Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_volPair_of_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member
namespace GlobalTheory.Member
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ : c.F →+* ℂ) (V : HSp D) (hr : V.rank = r) ι Kf χ (dict : GA D V → Σ k, Frame ((U σ).X k).Ψ r) mu x₀, VolTieG D → V.SigOK → GoodEmb c σ → SupDef Xo c U → PkgLaws V hr ι Kf χ (U σ) dict mu x₀ → FinVol V ∧ (∀ k (τ : D.host.E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = xiR D) ∧ ∃ h : CuspL2 U σ V dict mu, L2DefiniteCuspForms U σ V dict mu h := by
  intro D H Dw l Xo c r U σ V hr ι Kf χ dict mu x₀ hT hs hσ hsup P
  obtain ⟨g, e, F, ik, φ, th, -, hd, -⟩ := P.dictLaws
  have hA : AdelAut V dict mu := P.adelAut
  have hV : FinVol V := finVol_of_volTie hT V hs
  have hL : CuspL2 U σ V dict mu :=
    cusp_L2_of_measurable hσ (dict_dom_of hd) P.muUnit (adelMeas_of_aut Xo c hA)
  refine ⟨hV, fun k τ => ?_, hL, l2Def_of_cusp hσ hsup (aeDom_of hA hV (volPair_of_tie hT V hs) P.muUnit hd) hL⟩
  exact (congrArg (fun z => ‖τ z‖) (P.modelW k).2).trans (by rw [map_neg, norm_neg]; exact norm_embedding_xi_zero D τ)
end GlobalTheory.Member
