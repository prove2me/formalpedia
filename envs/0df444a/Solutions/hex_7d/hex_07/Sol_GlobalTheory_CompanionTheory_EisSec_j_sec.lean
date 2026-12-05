-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.j_sec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:05.821848+00:00
-- url     : https://prove2.me/submissions/85222652-bdd6-4faa-bb52-409969bf758f

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_0b.hex_08.Thm_GlobalTheory_CompanionTheory_EisSec_ent
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_CompanionTheory_EisSec_fixes
import Theorems.hex_cd.hex_ee.Thm_GlobalTheory_CompanionTheory_EisSec_j_eq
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
theorem solution (hg : A.Good) (hb : Base A ε ν r δ α ω) {i : ι} (hi : ∀ x, x = i) {j : cover A ν ι →* A.U ε ι}
    (hj : IsJ δ j) (p : A.uQ ε (Set.univ : Set ι)) (c : cover A ν ι)
    (h1 : ((c.1.1 : Rˣ) : R) = pm p (.inr i) (.inr i))
    (h3 : ((c.1.2 : GL (ι ⊕ ι) 𝔸[F]) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝔸[F]) = tri (r (xs p i)) (r (ys p i δ))) :
    j c = p.1 := by
  obtain ⟨e21, f21, d1, d2, u1, u2⟩ := ent hi p
  obtain ⟨n1, n2, n3, n4⟩ := fixes hg hb hi p
  have hd : (A.i δ) * ((dU A δ)⁻¹ : Rˣ) = 1 := Units.mul_inv (dU A δ)
  refine j_eq hj hi c p.1 _ _ h1 h3 ?_ ?_ e21
  · show pm p (.inr i) (.inr i) * ν (r (xs p i)) = pm p (.inl i) (.inl i)
    rw [n1]
    simp only [xs]
    linear_combination (pm p (.inl i) (.inl i)) * d2
  · show pm p (.inr i) (.inr i) * (ν (r (ys p i δ)) * A.i δ) = pm p (.inl i) (.inr i)
    rw [n3]
    simp only [ys]
    linear_combination (pm p (.inl i) (.inr i)) * d2 +
      (pm p (.inr i) (.inr i) * pm p (.inl i) (.inr i) * qm p (.inr i) (.inr i)) * hd
