-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallFin.evR_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:09.218599+00:00
-- url     : https://prove2.me/submissions/14d94921-4761-4e94-bac9-816e6e7068e6

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_59.hex_10.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsPointOfVal
import Definitions.hex_71.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_NvalLeOfMul
import Theorems.hex_0a.hex_10.Thm_Formalism_L2_Pj_evalWD_fr
import Theorems.hex_24.hex_f3.Thm_GlobalTheory_Exist_frame_laws_of_moduli
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.SmallFin
theorem _root_.solution {g : Rul Xo c}
    (hg : IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) g) {L : Type} [CommRing L]
    [Algebra c.F L] (p : TRing c.F) (χ : p.R →ₐ[c.F] L) (u : FrPt Xo c p.R) (z : FrPt Xo c L) (hz : FrMap χ u z) :
    evR Xo c g z = χ (g p u) := by
  obtain ⟨⟨-, hC, -, -, -, -⟩, -⟩ := GlobalTheory.Exist.frame_laws_of_moduli E H Dw l Xo c
  have hWD := evalWD_fr hC
  have hft : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) z := ⟨p, χ, u, hz⟩
  unfold evR evalAt
  rw [dif_pos hft]
  exact hWD g hg L _ p _ χ _ u z hft.choose_spec.choose_spec.choose_spec hz
end GlobalTheory.CompanionTheory.SmallFin
