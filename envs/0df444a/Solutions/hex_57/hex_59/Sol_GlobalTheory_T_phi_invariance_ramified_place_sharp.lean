-- Prove2me | solution 1 for GlobalTheory.T.phi_invariance_ramified_place_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:07.146324+00:00
-- url     : https://prove2.me/submissions/8612f174-8768-4228-8371-3013705a26ac

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
import Theorems.hex_0a.hex_8b.Thm_GlobalTheory_DatumLaw_phiAt_target
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical
theorem solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (sharp : Bool) (i : ℕ) (P : rowSG Pr sel mu), i + 2 ≤ R.m → (qOf P.1).Prime → ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 → P.1 ∈ Pr.vGs → sharp = true → ∀ κ ∈ Jat (Pr := Pr) (R := R) sharp (i + 1) P.1, ∀ x, PhiAt Ch mu sharp i P.1 (κ.toLinearMap ∘ₗ x) * muAt Ch sel mu cst i P ((LinearEquiv.det κ : X.Eˣ) : X.E) = lamRow Ch mu sharp (i + 1) P.1 κ.toLinearMap * PhiAt Ch mu sharp i P.1 x := by
  exact fun Ch sel _ mu cst sharp _ P hi _ _ _ _ _ hκ x => GlobalTheory.DatumLaw.phiAt_target Ch sel mu cst sharp hi P hκ x
