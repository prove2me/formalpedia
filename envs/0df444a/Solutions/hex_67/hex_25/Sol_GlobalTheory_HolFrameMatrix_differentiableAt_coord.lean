-- Prove2me | solution 1 for GlobalTheory.HolFrameMatrix.differentiableAt_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:32.829825+00:00
-- url     : https://prove2.me/submissions/80386644-3cfe-4158-a675-c5f65a80c8a9

import Mathlib
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_3a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHolomorphicLieFrame
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_9f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnExponentialFrameMatrix
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_4a.hex_0f.Thm_GlobalTheory_HolLieFrame_differentiableAt_fderiv
import Theorems.hex_3b.hex_10.Thm_GlobalTheory_HolLieFrame_differentiableAt_of_forms
import Theorems.hex_31.hex_cf.Thm_GlobalTheory_HolLieFrame_exists_hol_snd
import Theorems.hex_3e.hex_eb.Thm_GlobalTheory_LocalLift_isDerivAt0_const
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
open Filter Topology GlobalTheory.TangentOrigin GlobalTheory.HolLieFrame
open GlobalTheory GlobalTheory.HolFrameMatrix
namespace GlobalTheory.HolFrameMatrix
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (U : FamilyUnif Xo σ ty) (i : Fin U.n) {m : ℕ} {B : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ((U.Di i).La →+ (Fin g → ℂ))} {R : Type} [CommRing R]
    (v : Sp (DualNumber R) ⟶ Xo.univ.t.G.left) (ev : (Fin m → ℂ) → (R →+* ℂ)) (hB : IsOpen B)
    (hP : IsHolPeriods (U.Di i) ty B P) (W : (Fin m → ℂ) → Fin g → ℂ)
    (hW : ∀ b ∈ B, IsDerivAt0 (fun z => (U.ex i (P b) z).left) (W b) (spMap (Chart.dualMapR (ev b)) ≫ v))
    {b₀ : Fin m → ℂ} (hb₀ : b₀ ∈ B) (hev : ∀ t, DifferentiableAt ℂ (fun b => ev b t) b₀) :
    DifferentiableAt ℂ W b₀ := by
  obtain ⟨hol₁, hol₂⟩ := U.hol i m B P hB hP
  refine differentiableAt_of_forms _ b₀ fun w hw => ?_
  have hw' : ∀ (O : Xo.univ.t.G.left.Opens) (f : Γ(Xo.univ.t.G.left, O)), ⊤ ≤ (U.ex i (P b₀) 0).left ⁻¹ᵁ O →
      fderiv ℂ (fun z => valAt' (U.ex i (P b₀) z).left O f) 0 w = 0 := by
    intro O f hO
    refine hw (fun b => fderiv ℂ (fun z => valAt' (U.ex i (P b) z).left O f) 0)
      (differentiableAt_fderiv (e := fun b z => (U.ex i (P b) z).left) hol₂ hb₀ O f hO) ?_
    obtain ⟨F, hF, hF'⟩ := exists_hol_snd v ev b₀ hev O f
      ((top_le_preimage_iff _ O).2 (by rw [(hW b₀ hb₀).1]; exact hO))
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [hF', hB.mem_nhds hb₀] with b ⟨h, e⟩ hb
    exact ((hW b hb).2 O h f).symm.trans e
  have d₁ := LocalLift.isDerivAt0_const (fun z => (U.ex i (P b₀) z).left) w hw'
  have d₀ := LocalLift.isDerivAt0_const (fun z => (U.ex i (P b₀) z).left) 0 fun _ _ _ => map_zero _
  let v₀ : epsPt (U.u i (P b₀)) ⟶ Xo.univ.t.G :=
    Over.homMk (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ (U.ex i (P b₀) 0).left)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (U.ex i (P b₀) 0))))
  exact ((U.ex_diff i _ (hP.1 b₀ hb₀)).2 v₀ d₁.1).unique d₁ d₀
end GlobalTheory.HolFrameMatrix
