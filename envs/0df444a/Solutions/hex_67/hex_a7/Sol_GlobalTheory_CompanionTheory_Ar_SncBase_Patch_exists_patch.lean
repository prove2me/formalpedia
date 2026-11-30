-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Patch.exists_patch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:47.726964+00:00
-- url     : https://prove2.me/submissions/df490517-d469-4909-bf24-1e370ff38be6

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_77.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchAtEachComponent
import Theorems.hex_cd.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_exists_kill
import Theorems.hex_d0.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_ev_basicOpen_injective
import Theorems.hex_ae.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_smooth_secAlgebra__16e119edfc0b
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Patch_patch_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Patch
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Patch
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (W : Scheme.{0}) (sW : W ⟶ Sp F) (e : ℕ) (T : Set W) (Ω : Type) [Field Ω] [CharZero Ω] [Algebra F Ω] (ξ' : Sp Ω ⟶ W), IsCptGen ξ' → ξ' ≫ sW = spMap (algebraMap F Ω) → SmoothOfRelativeDimension e sW → ResK.HasSncCoords sW e T → (∀ p q : Cpt ξ', regAt ξ' p = regAt ξ' q → p = q) → ∀ p' : Cpt ξ', ∃ (A : Subalgebra ℚ Ω) (z : Fin e → A) (n : ℕ) (q : Ideal A), IsSncPatch (Set.range (regAt ξ')) (regAt ξ' '' {p | p.1 ∈ T}) e A z n ∧ q.IsPrime ∧ IsLocAt A q (regAt ξ' p') := by
  intro F _ _ W sW e T Ω _ _ _ ξ hξ _ hsm hc hreg p'
  obtain ⟨nn, V, hcov, hV⟩ := hc
  obtain ⟨j, hj⟩ := hcov p'.1
  obtain ⟨z, k, hk, hz, hT⟩ := hV j
  have hVa : IsAffineOpen (V j : W.Opens) := (V j).2
  letI iV := ReciprocityTheory.ChartRestriction.G.Geo.ResK.secAlgebra sW (V j : W.Opens)
  haveI : Algebra.Smooth F Γ(W, (V j : W.Opens)) := smooth_secAlgebra' sW e hsm hVa
  haveI : IsNoetherianRing Γ(W, (V j : W.Opens)) := Algebra.FiniteType.isNoetherianRing F _
  have hη : genPt ξ ∈ (V j : W.Opens) := p'.2.mem_open (V j : W.Opens).2 hj
  obtain ⟨g, hpg, hkill⟩ := exists_kill hξ hVa p' hj hη
  have hηg : genPt ξ ∈ W.basicOpen g := p'.2.mem_open (W.basicOpen g).2 hpg
  exact patch_core sW e T ξ hξ hsm hreg hVa z k hk hz hT g hηg
    (ev_basicOpen_injective ξ hVa g hηg hkill) p' hpg
end GlobalTheory.CompanionTheory.Ar.SncBase.Patch
