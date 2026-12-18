-- Prove2me | solution 1 for GlobalTheory.ChainDesc.RhoLocal.res_sub_mem_imJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:00:24.289213+00:00
-- url     : https://prove2.me/submissions/47c72f60-82f5-4b01-8979-5a113fecbfb7

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_ce.hex_54.Thm_P2M_GlobalTheory_ChainDesc_RhoLocal_map___2d99955de19b
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ChainDesc_RhoLocal_crd_mem_imJ
import Theorems.hex_5c.hex_48.Thm_GlobalTheory_ChainDesc_RhoLocal_piMap_crd_resM
import Theorems.hex_a2.hex_c6.Thm_GlobalTheory_ChainDesc_RhoLocal_app_sub_resM
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
variable {E : B'.X.Modules} {ι : E ⟶ freeModule B'.X (Fin h)} {Q : AM B' Λ} {t : E ⟶ Q.V} {j : (pullA f.f).obj Lie ⟶ Q}
namespace GlobalTheory.ChainDesc.RhoLocal
theorem _root_.solution [Lie.V.IsQuasicoherent] (hS : IsSys C M) (hC : IsCov f g)
    (hQ : IsQuot M ι (baseOn h (f.f.appTop π)) Q t) {ρ : (Scheme.Modules.pullback f.f).obj Om.V ⟶ (cokernel j).V}
    {U U' : AffOp B.X} (hle : U'.1 ≤ U.1) (hJ : JUp C f g U' ι t j.hom) (hR : RUp C f g U' ι (t ≫ (cokernel.π j).hom) ρ)
    (s : Γ(Om.V, U.1)) (x : Γ(E, f.f ⁻¹ᵁ U.1))
    (hx : ρ.app _ (pullbackSections f.f Om.V le_rfl s) = (t ≫ (cokernel.π j).hom).app _ x) (y : (C U).L 0)
    (hy : IsVal (C U) (1 ⊗ₜ s) y) :
    piMap (AffOp.res hle) (Fin h) (y.1 - piMap (g U) (Fin h) (crd ι _ x)) ∈ imJ (C U') := by
  obtain ⟨x', y', h1, h2, h3⟩ := hR (resM Om.V hle s)
  obtain ⟨-, l, m, -, hm, hM⟩ := hS.1 U U' hle
  have h7 := crd_mem_imJ hC hQ U' hJ _ (app_sub_resM f.f _ ρ hle s x x' hx h3)
  rw [map_sub, map_sub, ← h1, piMap_crd_resM hC hle] at h7
  exact map_ρ hM _ _ (hm s) y y' hy h2 _ h7
end GlobalTheory.ChainDesc.RhoLocal
