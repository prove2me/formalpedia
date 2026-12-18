-- Prove2me | solution 1 for GlobalTheory.ChainDesc.latOf_eq_comap_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:12:26.498229+00:00
-- url     : https://prove2.me/submissions/1455f503-e6de-4bd9-954a-bb02b1946f1d

import Mathlib
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMapMemSpanIntegralClosure
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_53.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominators
import Theorems.hex_b3.hex_b4.Thm_GlobalTheory_ChainDesc_mem_of_piMap_mem_span
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_eb.hex_84.Thm_GlobalTheory_ChainDesc_IsCov_isAffineOpen
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_ChainDesc_crd_injective
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e5.hex_5a.Thm_GlobalTheory_T_vector_bundle_sections_finite_projective
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B) (g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp), IsCov f g → ∀ (h : ℕ) (E : B'.X.Modules) (ι : E ⟶ freeModule B'.X (Fin h)), GlobalTheory.VB.IsVB E h → Mono ι → ∀ (U : AffOp B.X) (L : Submodule U.Bp (Fin h → U.Bp)) (c : U.Bp), c ≠ 0 → (∀ x : Fin h → U.Bp, c • x ∈ L) → L = Submodule.span U.Bp (piMap (g U) (Fin h) '' (latOf ι (f.f ⁻¹ᵁ U.1) : Set _)) → latOf ι (f.f ⁻¹ᵁ U.1) = L.comap (piMap (g U) (Fin h)) := by
  intro O _ _ _ B B' f g k h E ι hE hι U L c hc hL hs
  subst hs
  haveI := k.1
  have hA := k.isAffineOpen U
  haveI : IsDomain Γ(B'.X, f.f ⁻¹ᵁ U.1) := (k.2.2.1 U).isDomain _
  haveI := GlobalTheory.IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hA
  obtain ⟨h1, h2⟩ := GlobalTheory.T.vector_bundle_sections_finite_projective B'.X E h hE _ hA
  let a := LinearEquiv.ofInjective _ (crd_injective ι (f.f ⁻¹ᵁ U.1))
  haveI : Module.Finite _ (latOf ι (f.f ⁻¹ᵁ U.1)) := .equiv a
  haveI : Module.Projective _ (latOf ι (f.f ⁻¹ᵁ U.1)) := .of_equiv a
  refine le_antisymm (fun x hx => Submodule.mem_comap.2 (Submodule.subset_span (Set.mem_image_of_mem _ hx))) fun x hx => ?_
  refine mem_of_piMap_mem_span (g U) (integralClosure Γ(B.X, U.1) (GlobalTheory.GroupBplus.Kbar B.X)).val.toRingHom (k.2.2.1 U)
    Subtype.val_injective (fun r => ?_) _ hc hL x hx
  obtain ⟨p, hp, hr⟩ := r.2
  refine ⟨p.map (f.f.app U.1).hom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hr using 2
  · exact RingHom.ext fun y => congrArg Subtype.val (k.2.2.2.1 U y)
  · rfl
end GlobalTheory.ChainDesc
