-- Prove2me | solution 1 for GlobalTheory.T.holomorphic_extension_section_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:16:52.38582+00:00
-- url     : https://prove2.me/submissions/28115b9c-4f83-4e7b-b7b7-993265ef8906

import Mathlib
import Definitions.hex_39.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicExtensionSectionReading
import Mathlib
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ef.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OffZero
import Definitions.hex_40.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicExtensionSectionReadingStatement
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_HolExt_reads_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (r : ℕ) (σ : c.F →+* ℂ) (V : Unf Xo c σ r) (T : GlobalTheory.CompHS.TorFlag Xo c) (e : Ix D → ℤ) (k : V.Comp) (P : Frame (V.X k).Ψ r → ℂ) (h : (T.X.LL e).ι → GlobalTheory.CxPts (GlobalTheory.CompHS.flagStr T.X) σ → ℂ), GlobalTheory.CompanionTheory.Ar.HolExt.Reads V T e k P h → ∀ (m : ℕ) (as : Fin m → ℂ) (ss : Fin m → (T.X.LL e).Sec), h = ∑ j, as j • GlobalTheory.CxPts.secVal (GlobalTheory.CompHS.flagStr T.X) σ (ss j) → ∀ x ∈ (V.X k).dom, P x = ∑ j, as j * rdU V (GlobalTheory.CompanionTheory.Ar.OntoDef.ruleTop T.X e (GlobalTheory.Vanishing.H0.ofSec (GlobalTheory.CompHS.flagStr T.X) ⊤ (ss j))) k x := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HolExt.reads_comb | exact GlobalTheory.CompanionTheory.Ar.HolExt.reads_comb | (intros; apply GlobalTheory.CompanionTheory.Ar.HolExt.reads_comb <;> assumption)
end _root_.GlobalTheory.T
