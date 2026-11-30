-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.stmtPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:49.491255+00:00
-- url     : https://prove2.me/submissions/f5ff2386-0732-4ac5-923b-07815eb8f534

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_f4.hex_7a.Thm_Formalism_MainNotions_WeightDegreeSizes_pair_core
import Theorems.hex_6a.hex_13.Thm_Formalism_BasicNotions_MemberForms_PtL_spec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (D : D7) (Dx : DivX D) (T : TwForms D) : PairingFromIntegrality D Dx T := by
  intro h0 hT hp0 hpT
  have A : ∀ (hD : DGamDef D) u (w : D.what₂.places.Pl), ∀ z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, F ∈ D.what₂.V0 D.what₂.mu0 →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.Ptil ((D.fm u).emb D.R.m z) ((D.eMt u).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)) := by
    intro hD u w z hz F hF hF0
    obtain ⟨_, _, _, ⟨hR, hI, _⟩, _⟩ := h0 u
    let g : ((D.fm u).lat D.R.m).V →ₛₗ[D.what₂.embLL] ℂ :=
      ((((D.mem u).P.period.flip ((D.eMt u).symm F)).comp ((D.mem u).P.lowerMap.comp (D.mem u).P.evz))).comp ((D.fm u).emb D.R.m)
    refine pair_core D w _ g _ ?_ z hz
    intro x hx
    obtain ⟨y, hy, hv⟩ := hp0 hD u _ (hI x hx) F hF hF0
    refine ⟨y, ?_, hv w⟩
    rw [hy, (D.fm u).PtL_spec hR x]
    rfl
  have B : ∀ (hD : DGamDef D) u μ, μ ≠ D.what₂.mu0 → ∀ w : D.what₂.places.Pl,
    D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ z ∈ locW D.what₂.places w ((T.fm u μ).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).Ptil ((T.fm u μ).emb D.R.m z) ((D.eMtTw u μ).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ)) := by
    intro hD u μ hμ w hQ z hz F hF hF0
    obtain ⟨hR, hI⟩ := hT u μ hμ
    let g : ((T.fm u μ).lat D.R.m).V →ₛₗ[D.what₂.embLL] ℂ :=
      ((((D.PTw u μ).period.flip ((D.eMtTw u μ).symm F)).comp ((D.PTw u μ).lowerMap.comp (D.PTw u μ).evz))).comp ((T.fm u μ).emb D.R.m)
    refine pair_core D w _ g _ ?_ z hz
    intro x hx
    obtain ⟨y, hy, hv⟩ := hpT hD u μ hμ _ (hI x hx) F hF hF0
    refine ⟨y, ?_, hv w hQ⟩
    rw [hy, (T.fm u μ).PtL_spec hR x]
    rfl
  exact ⟨fun hD => ⟨fun u w _ => A hD u w, fun u μ _ hμ w _ => B hD u μ hμ w⟩,
    fun hD => ⟨fun u w _ => A hD u w, fun u μ hμ w _ => B hD u μ hμ w⟩⟩
end Formalism.MainNotions.WeightDegreeSizes
