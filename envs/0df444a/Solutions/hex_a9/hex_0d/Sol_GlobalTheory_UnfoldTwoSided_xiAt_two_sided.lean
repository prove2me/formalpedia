-- Prove2me | solution 1 for GlobalTheory.UnfoldTwoSided.xiAt_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:12.822806+00:00
-- url     : https://prove2.me/submissions/cdb1ab7d-0f94-40d5-9fcd-d52f6d4722eb

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Theorems.hex_55.hex_4a.Thm_GlobalTheory_UnfoldTwoSided_degOne_bad
import Theorems.hex_40.hex_95.Thm_GlobalTheory_UnfoldTwoSided_xiAt_left
import Theorems.hex_ec.hex_c3.Thm_GlobalTheory_UnfoldTwoSided_xiAt_right
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
theorem solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.AbelianUnramifiedExtensionConditions → Pr.Ok → Ch.Ok → IsSel X sel → L.Ok Ch sel mu cst G m2 → ∀ (i : ℕ), i < m2 → ∀ (al : L.β i) (be : L.β (i + 1)) (P : rowSG Pr sel mu) (r : AutY X R i) (r' : AutY X R (i + 1)) (g : Sp X.E (R.N i) ≃ₗ[X.E] Sp X.E (R.N i)) (g' : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1))), r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i P.1) (L.h i al P) → r' ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp (i + 1) P.1) (L.h (i + 1) be P) → (∀ x, r (Loc.inX X.E (R.N i) (cOf R i) x) = Loc.inX X.E (R.N i) (cOf R i) (g x)) → (∀ x, r' (Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) x) = Loc.inX X.E (R.N (i + 1)) (cOf R (i + 1)) (g' x)) → ∀ x, muAt Ch sel mu cst i P (LinearEquiv.det g : X.Eˣ) * chiInv Ch sel mu cst (i + 1) P (L.h (i + 1) be P) r' * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) (inFr g g' x) = muAt Ch sel mu cst i P (LinearEquiv.det g' : X.Eˣ) * chiInv Ch sel mu cst i P (L.h i al P) r * XiAt Ch sel mu cst i P (L.h i al P) (L.h (i + 1) be P) x := by
  intro X Pr R Ch sel S mu cst L G m2 hX hPr _ hsel hL i hi al be P r r' g g' hr hr' hg hg' x
  have hP1 := fun P : rowSG Pr sel mu => degOne_bad hX.ok hPr hsel P
  have h1 := xiAt_left hP1 hL hi al be P hr' hg' (inFr g g' x)
  have h2 := xiAt_right hP1 hL hi al be P hr hg x
  rw [show g'.toLinearMap ∘ₗ inFr g g' x = x ∘ₗ g.toLinearMap from LinearMap.ext fun v => g'.apply_symm_apply _] at h1
  rw [mul_assoc, mul_assoc, ← h1, ← h2]
  ring
