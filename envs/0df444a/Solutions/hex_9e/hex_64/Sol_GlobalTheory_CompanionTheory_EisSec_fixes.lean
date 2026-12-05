-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.fixes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:08.976615+00:00
-- url     : https://prove2.me/submissions/bbec7ac8-0719-4ca4-83cd-abdee3a31fb6

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_fe.hex_e3.Thm_GlobalTheory_CompanionTheory_EisSec_scal
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_CompanionTheory_EisSec_ent
import Theorems.hex_bd.hex_fe.Thm_GlobalTheory_CompanionTheory_EisSec_eps_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution (hg : A.Good) (hb : Base A ε ν r δ α ω) {i : ι} (hi : ∀ x, x = i) (p : A.uQ ε (Set.univ : Set ι)) :
    ν (r (xs p i)) = xs p i ∧ ν (r (xs' p i)) = xs' p i ∧ ν (r (ys p i δ)) = ys p i δ ∧
      ν (r (ys' p i δ)) = ys' p i δ := by
  obtain ⟨e21, f21, d1, d2, u1, u2⟩ := ent hi p
  have hd : (A.i δ) * ((dU A δ)⁻¹ : Rˣ) = 1 := Units.mul_inv (dU A δ)
  obtain ⟨s1, s2, s3⟩ := scal hg.σσ (eps_sq ε) d1 d2 u1 u2 hd hb.δσ
  refine ⟨hb.rfix _ s1, hb.rfix _ s2, hb.rfix _ s3, hb.rfix _ ?_⟩
  rw [map_neg, map_mul, s2, s3]
end GlobalTheory.CompanionTheory.EisSec
