-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.isFinite_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:23.442984+00:00
-- url     : https://prove2.me/submissions/1285774f-e9da-42d1-a36b-6eaba0698b7c

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_50.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_chart_step
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {κ : Type} [Finite κ]
    {x : κ → Ω} (M : PModel o x) (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] [Algebra o Ω'] [IsScalarTower o Ω Ω']
    {κ' : Type} [Finite κ'] {y : κ' → Ω'} (M' : PModel o y) (f : M'.X ⟶ M.X) (e : κ → κ') :
    Dominates M'.ξ M.ξ f (algebraMap Ω Ω') → (∀ c, x c ≠ 0 → y (e c) ≠ 0) →
    (∀ c, x c ≠ 0 → ∀ p' : Cpt M'.ξ, InChart M'.ξ y (e c) p' ↔ ∃ p : Cpt M.ξ, p.1 = f p'.1 ∧ InChart M.ξ x c p) →
    (∀ c, x c ≠ 0 → ∃ s : Finset Ω', ∀ a : Ω', a ∈ chRing o y (e c) ↔
      a ∈ Submodule.span (chRing o (fun k => algebraMap Ω Ω' (x k)) c) (s : Set Ω')) → IsFinite f := by
  intro hd hne hpre hfin
  choose U hUa hUm using fun c : {c // x c ≠ 0} => M.tie.affine c.1 c.2
  have hcov : ⨆ i, ((⟨U i, hUa i⟩ : M.X.affineOpens) : M.X.Opens) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨c, hc⟩ := M.tie.cover ⟨q, M.all q⟩
    exact Opens.mem_iSup.2 ⟨⟨c, hc.1⟩, (hUm ⟨c, hc.1⟩ q).2 ⟨M.all q, hc⟩⟩
  refine (HasAffineProperty.iff_of_iSup_eq_top (P := @IsFinite) (fun i => ⟨U i, hUa i⟩) hcov).2 fun i => ?_
  obtain ⟨h1, h2⟩ := chart_step M M' f e hd i.2 (hne i.1 i.2) (hpre i.1 i.2) (hfin i.1 i.2) (hUm i)
  refine ⟨h1, ?_⟩
  dsimp only
  rw [morphismRestrict_appTop, CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
  change (Scheme.Hom.app f ((U i).ι ''ᵁ ⊤)).hom.Finite
  rw [Scheme.Opens.ι_image_top]
  exact h2
end GlobalTheory.CompanionTheory.Ar.ChartFin
