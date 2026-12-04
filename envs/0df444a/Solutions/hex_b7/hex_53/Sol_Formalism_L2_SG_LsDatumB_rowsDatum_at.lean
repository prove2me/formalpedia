-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumB.rowsDatum_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:04.296286+00:00
-- url     : https://prove2.me/submissions/b94a6379-905b-4c9f-ba89-2d93b881a5ce

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_cf.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FormHermitianPositive
import Definitions.hex_cf.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBPf
import Theorems.hex_94.hex_20.Thm_Formalism_L2_SG_LsDatumB_partnerSumC_of
import Theorems.hex_8a.hex_41.Thm_Formalism_L2_SG_LsDatumB_fiberCntC_of
import Theorems.hex_d3.hex_f2.Thm_Formalism_L2_SG_LsDatumB_restricted_of
import Theorems.hex_b2.hex_82.Thm_Formalism_L2_SG_LsDatumB_dens_nonneg
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_14.hex_4b.Thm_Formalism_L2_SG_LsDatumB_atPtG_holds
import Theorems.hex_8e.hex_a3.Thm_Formalism_L2_SG_LsDatumB_dnInDens_of
import Theorems.hex_4f.hex_7e.Thm_Formalism_L2_SG_LsDatumB_fiberTupleSum_of
import Theorems.hex_f4.hex_89.Thm_Formalism_L2_SG_LsDatumB_partnerTupleSum_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumB
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.LsDatumB
theorem _root_.solution {L : CntLocal.LocSp D M} (h : CutAt M δ L u u' F0 what₂) (hF : EligFinite u u' F0 what₂)
    (hrows : IsRowReps D F0 what₂)
    (ϖ : ∀ p : PlF D, 𝒪[(D.s.atP p).Fp]) (hϖ : ∀ p, Irreducible (ϖ p))
    (nc : ℝ) (hnc : CntLocal.Formula δ L u u' F0 what₂ nc) :
    (∀ d ∈ DataInst.densSet L δ ϖ u u' F0 what₂, 0 ≤ d) ∧
      ∃ (th : TermDef.Term D u u' F0 what₂ → ∀ p, Option ((M p).Cls D.R.rS)) (dn : TermDef.Term D u u' F0 what₂ → ℝ),
        (∀ θ0 : ∀ p, Option ((M p).Cls D.R.rS),
          (∀ w, ∃ S : Finset (PlF D), Pf.UnramOff M δ (D.mem u).A.T (D.mem u').A.T θ0 S w) →
          ∀ γ w, EligAt γ w → Pf.Restricted θ0 (th γ)) ∧
        (∀ γ w, EligAt γ w → dn γ ∈ DataInst.densSet L δ ϖ u u' F0 what₂) ∧
        PartnerSumC δ M (PairVal.vRdef D u u' F0 what₂ δ M) th ∧
        FiberCntC δ M (PairVal.vRdef D u u' F0 what₂ δ M) nc th dn := by
  obtain ⟨hL, hK, hC, hP, hQ, hNR, hT, θ0, hU, hR⟩ := h
  have hD := dnInDens_of hNR hrows
  have hG := atPtG_holds u u' F0 what₂
  refine ⟨dens_nonneg L ϖ, thT M δ, dnT M δ L ϖ, restricted_of hL hU hR hG, fun γ w hγ => ?_,
    partnerSumC_of hL hU hR hK hF (partnerTupleSum_of hU hR hC hP),
    fiberCntC_of hnc hϖ hL hU hR hF (fiberTupleSum_of hU hR hC hQ) hT⟩
  obtain ⟨Λ, hΛ, hne⟩ := hD γ w hγ
  exact ⟨zT γ, ⟨Λ, hΛ, hne⟩, rfl⟩
end Formalism.L2.SG.LsDatumB
