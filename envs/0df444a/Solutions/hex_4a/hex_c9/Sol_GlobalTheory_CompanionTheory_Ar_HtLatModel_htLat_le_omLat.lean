-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.htLat_le_omLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:19.121133+00:00
-- url     : https://prove2.me/submissions/d9835bea-3718-4206-bc58-f5854b89a758

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution (M : LieModel G ξ E) (N : ℕ) (p : Cpt ξ) : M.htLat N p ≤ M.omLat p := by
  refine Submodule.span_le.2 ?_
  rintro w ⟨_, T, _, Γ, i, L, _, _, M₀, j, χ, w₀, -, hj, -, hw⟩ e he
  refine Submodule.span_induction (p := fun e _ => w e ∈ regAt ξ p) ?_ ?_ ?_ ?_ he
  · rintro e ⟨v, hv, hev⟩
    obtain ⟨l, rfl⟩ := M₀.onto v hv
    have : e = j l := M.inj (Over.OverMorphism.ext (hev.trans (hj l).symm))
    rw [this, hw]
    exact ⟨_, rfl⟩
  · simp
  · intro a b _ _ ha hb
    simpa using add_mem ha hb
  · intro c a _ ha
    have : w (c • a) = (c : Ω) * w a := by
      rw [Subring.smul_def, map_smul, smul_eq_mul]
    rw [this]
    exact mul_mem c.2 ha
end GlobalTheory.CompanionTheory.Ar.HtLatModel
