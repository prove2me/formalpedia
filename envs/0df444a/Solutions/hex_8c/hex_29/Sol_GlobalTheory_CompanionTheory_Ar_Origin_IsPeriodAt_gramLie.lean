-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Origin.IsPeriodAt.gramLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:15.676119+00:00
-- url     : https://prove2.me/submissions/6c4e6d9a-8449-4bee-bf6c-d4979b553978

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
open GlobalTheory.CompanionTheory.Ar.Origin
open GroundTheory.Heights₂.Heights.NineStatements
variable {Ψ : Type} [Fintype Ψ] {V : Ψ → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module Ω (V τ)]
  {Dc : ComponentData II Ψ K J Ω V} {T T' : Set ((Σ k, J k) → ℂ)} {O' Lt : Type} [CommRing O'] [AddCommGroup Lt]
  [Module O' Lt]
namespace GlobalTheory.CompanionTheory.Ar.Origin
namespace IsPeriodAt
theorem _root_.solution {C : CuspDataOn Dc T O' Lt} {w : (Σ k, J k) → ℂ} {g : ℕ} {P : Lt → Fin g → ℂ}
    {Hm : Matrix (Fin g) (Fin g) ℂ} {B : O' → Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodAt C w P Hm B) :
    ∃ pr : Ψ → (Fin g → ℂ) → Fin g → ℂ,
      (∀ τ x, (∀ a, (B a).mulVec (pr τ x) = C.emb τ a • pr τ x) ∧
        ∀ x', (∀ a, (B a).mulVec x' = C.emb τ a • x') → (x - pr τ x) ⬝ᵥ Hm.mulVec (star x') = 0) ∧
      ∀ τ {r : ℕ} (v : Fin r → Lt), C.gramLie w τ v =
        Matrix.of fun a b => pr τ (P (v b)) ⬝ᵥ Hm.mulVec (star (pr τ (P (v a)))) := by
  obtain ⟨-, -, -, pr, h1, h2⟩ := h
  refine ⟨pr, h1, fun τ r v => ?_⟩
  ext a b
  rw [Matrix.of_apply, ← h2]
  rfl
end IsPeriodAt
end GlobalTheory.CompanionTheory.Ar.Origin
