-- Prove2me | solution 2 for GlobalTheory.GeomConn.comp_eq_of_fnAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:21:38.03143+00:00
-- url     : https://prove2.me/submissions/43406ff0-05ac-4238-a695-17cdc17de513

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Theorems.hex_e7.hex_db.Thm_GlobalTheory_GeomConn_isPreconnected_points_over
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_GeomConn_ReadOn_eq_of_isPreconnected
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_26.hex_8f.Thm_GlobalTheory_SupGeneric_frBor_of_frMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_9b.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeomConn
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.GeomConn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → FnAlgClosed Xo c → ∀ (h : GenFrEx Xo c) (Z : Comp Xo c) (k k' : U.Comp) (x : (U.X k).dom) (x' : (U.X k').dom), (∃ (φ : Om Z →ₐ[c.F] CAt σ) (y' : FrPt Xo c (CAt σ)) (t : Ix Dw → (CAt σ)ˣ), FrMap φ (genFr h Z) y' ∧ FrBor t (U.un k x) y') → (∃ (φ : Om Z →ₐ[c.F] CAt σ) (y' : FrPt Xo c (CAt σ)) (t : Ix Dw → (CAt σ)ˣ), FrMap φ (genFr h Z) y' ∧ FrBor t (U.un k' x') y') → k = k' := by
  intro E _ _ _ H Dw l Xo c σ r U hσ hU hac h Z k k' x x' hk hk'
  obtain ⟨hL, -, -, hA⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨-, hmul, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  obtain ⟨C, ψ, z, t, hz, ht⟩ := hA h (Om Z) (genFr h Z)
  haveI := C.sm
  have hread : ∀ (k : U.Comp) (x : (U.X k).dom), (∃ (φ : Om Z →ₐ[c.F] CAt σ) (y' : FrPt Xo c (CAt σ))
      (t : Ix Dw → (CAt σ)ˣ), FrMap φ (genFr h Z) y' ∧ FrBor t (U.un k x) y') →
      ∃ f, ReadOn (Formalism.L2.PjFree.Unf.ofPj U) C.y f k := by
    rintro k x ⟨φ, y', t', hy', ht'⟩
    obtain ⟨w, hw⟩ := hL.bc _ _ φ z
    exact ⟨_, φ.comp ψ, w, x, _, fun _ => rfl, PullbackSections.frMap_trans _ _ hz hw,
      hmul _ _ _ _ _ ht' (hinv _ _ _ (GlobalTheory.SupGeneric.frBor_of_frMap φ ht hw hy'))⟩
  obtain ⟨f, hf⟩ := hread k x hk
  obtain ⟨f', hf'⟩ := hread k' x' hk'
  refine ReadOn.eq_of_isPreconnected (U := Formalism.L2.PjFree.Unf.ofPj U) hσ hU ?_ hf hf'
  exact isPreconnected_points_over C.R.val Subtype.val_injective (hac C.Z) σ
end GlobalTheory.GeomConn
