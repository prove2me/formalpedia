-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.KExpCut.kform_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:14:14.870808+00:00
-- url     : https://prove2.me/submissions/7c3b1447-6428-4b90-86bf-a9d1c3d8b075

import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
import Definitions.hex_54.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicInhab
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_5d.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PoincareSeriesInner
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Theorems.hex_3f.hex_c8.Thm_Formalism_L2_SG_TermOp_KExpCut_integral_conj_mul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_73.hex_1a.Thm_fold_l2_bound_c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
open Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareSeriesSquareIntegrable
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
namespace Formalism.L2.SG.TermOp.KExpCut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hR : FoldReadyX X)
    (hFB : FundBridge X) (hOK : Formalism.L2.SG.WuDecay.FoldOK X u hK) (hOK' : Formalism.L2.SG.WuDecay.FoldOK X u' hK)
    (hin : InHH X u hK) (hin' : InHH X u' hK) (Dt Dt' : Set X.B.I.GA) (hD : IsReps X u Dt) (hD' : IsReps X u' Dt')
    (R : Set X.B.I.GA) (hRt : IsDoubleTransversal (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') R)
    (Fs : X.B.I.GA → Set X.B.I.GA)
    (hFs : ∀ r ∈ R, IsFundamentalDomain (stab (Srat X u) (Srat X u') r) (Fs r) (X.B.I.muA X.B.μf))
    (T : Cu X u hK) (T' : Cu X u' hK) :
    Kform X u u' hK Dt Dt' FdN FdN' T T' =
      ((scl FdN FdN' (X := X) (u := u) (u' := u') : ℝ) : ℂ) *
        conj (∑' r : R, ∫ x in Fs r, Ph X u hK T x * conj (Ph X u' hK T' ((r : X.B.I.GA)⁻¹ * x))
          ∂(X.B.I.muA X.B.μf)) := by
  obtain ⟨⟨F, hF⟩, Ω₀, a, hc0, h10, hT⟩ := hOK
  obtain ⟨⟨F', hF'⟩, Ω₀', a', hc0', h10', hT'⟩ := hOK'
  have hΩ : IsCompact (Ω₀ ∪ Ω₀') := hc0.union hc0'
  have hm := (hin T Dt hD).2.2.1
  have hm' := (hin' T' Dt' hD').2.2.1
  have hc := @fold_l2_bound_c X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
    (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar)
  have hU := hc (Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I) (Srat X u) (Srat X u') hR.2.2.2.2 inf_le_left inf_le_left
    (Ω₀ ∪ Ω₀') hΩ (Or.inl h10) a a' (Ph X u hK T) (Ph X u' hK T')
    ((hT T).1 _ hΩ Set.subset_union_left) ((hT' T').1 _ hΩ Set.subset_union_right) F F' hF hF'
    ((hT T).2 _ hΩ F hF) ((hT' T').2 _ hΩ F' hF') Dt Dt' hD hD' R hRt Fs hFs X.B.fund hFB
  have e1 : PuFun X u hK Dt T = hm.toLp _ := dif_pos hm
  have e2 : PuFun X u' hK Dt' T' = hm'.toLp _ := dif_pos hm'
  unfold Kform scl
  rw [e1, e2, MeasureTheory.L2.inner_def]
  congr 1
  have hae : (fun x => inner ℂ ((hm.toLp _ : Lp ℂ 2 _) x) ((hm'.toLp _ : Lp ℂ 2 _) x)) =ᵐ[(X.B.I.muA X.B.μf).restrict X.B.fund]
      fun x => conj (Pser X u hK Dt T x) * Pser X u' hK Dt' T' x := by
    filter_upwards [hm.coeFn_toLp, hm'.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    exact mul_comm _ _
  rw [integral_congr_ae hae, integral_conj_mul]
  congr 1
  exact hU.2.2.2.2
end Formalism.L2.SG.TermOp.KExpCut
