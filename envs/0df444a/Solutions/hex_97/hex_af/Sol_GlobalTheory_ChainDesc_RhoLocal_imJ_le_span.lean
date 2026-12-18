-- Prove2me | solution 1 for GlobalTheory.ChainDesc.RhoLocal.imJ_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:59:24.483098+00:00
-- url     : https://prove2.me/submissions/5aa632cc-fb22-4df6-a859-0d5a97f6893b

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_50.hex_66.Thm_GlobalTheory_ChainDesc_RhoLocal_base_le_imJ
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_ChainDesc_RhoLocal_imJ_le
import Theorems.hex_89.hex_bc.Thm_GlobalTheory_ChainDesc_RhoLocal_baseOf_le_span
import Theorems.hex_91.hex_b1.Thm_GlobalTheory_ChainDesc_RhoLocal_map_j
import Theorems.hex_73.hex_5b.Thm_GlobalTheory_ChainDesc_RhoLocal_res_cstBp
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ChainDesc_RhoLocal_span_tmul_resM
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_0a.hex_29.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_map_j
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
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
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.RhoLocal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B' : Vert.Model O} {Λ : Type} [CommRing Λ]
  {p h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)} {C : ChainsBp p h o Lie Om π γ}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {f : Vert.Model.Hom B' B} {g : ∀ U : AffOp B.X, Γ(B'.X, f.f ⁻¹ᵁ U.1) →+* U.Bp}
namespace GlobalTheory.ChainDesc.RhoLocal
theorem _root_.solution [Lie.V.IsQuasicoherent] (hS : IsSys C M) {U U' : AffOp B.X} (hle : U'.1 ≤ U.1) :
    imJ (C U') ≤ Submodule.span U'.Bp (piMap (AffOp.res hle) (Fin h) '' (imJ (C U) : Set (Fin h → U.Bp))) := by
  obtain ⟨-, l, m, hl, -, hM⟩ := hS.1 U U' hle
  refine imJ_le _ _ ?_ _ (span_tmul_resM Lie.V hle) ?_
  · rw [← res_cstBp hle]
    exact baseOf_le_span _ _ (base_le_imJ _)
  · rintro _ ⟨s, rfl⟩
    exact map_j hM _ _ (hl s)
end GlobalTheory.ChainDesc.RhoLocal
