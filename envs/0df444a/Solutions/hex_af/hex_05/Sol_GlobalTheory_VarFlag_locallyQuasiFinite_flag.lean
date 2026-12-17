-- Prove2me | solution 1 for GlobalTheory.VarFlag.locallyQuasiFinite_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:20:28.894499+00:00
-- url     : https://prove2.me/submissions/cf0ca242-ac2a-48c2-a69c-e6ba76e3b71c

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesExist
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_1a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelToFlagBundleLocallyQuasiFinite
import Theorems.hex_fe.hex_65.Thm_GlobalTheory_VarFlag_LQF_finite_preimage_of_finite_points
import Theorems.hex_66.hex_60.Thm_GlobalTheory_VarFlag_LQF_finite_points
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_57.hex_1b.Thm_GlobalTheory_UU_Principal_finite_points
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VarFlag
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}, ∀ (X : GlobalTheory.FlagMod.FlagModel Y) (C : GlobalTheory.ShFam.FlagCpt Y (RingEquiv.refl c.F)), GlobalTheory.VarFlag.CarriesTri C → ∀ (Z : Formalism.L2.Pj.Comp Xo c) (h : GlobalTheory.CompHS.Y₀ X.toFlagCover Z ⟶ C.Y.X) [IsProper h], (∀ (K : Type) [Field K] (z : Sp K ⟶ GlobalTheory.CompHS.Y₀ X.toFlagCover Z), GlobalTheory.VarFlag.Rel X.F C (z ≫ GlobalTheory.CompHS.inc₀ X.toFlagCover Z) (z ≫ h)) → LocallyQuasiFinite h := by
  intro E _ _ _ H Dw l Xo c Y X C hC Z h _ hR
  refine LocallyQuasiFinite.of_finite_preimage_singleton h fun p => ?_
  exact GlobalTheory.VarFlag.LQF.finite_preimage_of_finite_points h p
    (GlobalTheory.VarFlag.LQF.finite_points X C hC Z h hR _ _)
end GlobalTheory.VarFlag
