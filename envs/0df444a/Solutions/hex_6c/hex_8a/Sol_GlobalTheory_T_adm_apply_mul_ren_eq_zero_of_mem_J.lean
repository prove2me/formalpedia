-- Prove2me | solution 1 for GlobalTheory.T.adm_apply_mul_ren_eq_zero_of_mem_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:41:17.399744+00:00
-- url     : https://prove2.me/submissions/a55c82a0-b671-44cb-b176-7a7298a4ca20

import Mathlib
import Definitions.hex_e2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopi
import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleChernFormKillsGrassmannianRelationCopiStatement
import Theorems.hex_cd.hex_a3.Thm_GlobalTheory_GrassTop_admissibleChernForm_kills_grassmannianRelationCopies


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (Θ : MvPolynomial ((E →+* ℂ) × ℕ) ℝ →ₗ[ℝ] ℝ), GlobalTheory.Schubert.admitted H Dw Θ → ∀ (τ : GlobalTheory.AllWt.Psi H) (j : MvPolynomial (Bool × ℕ) ℝ), j ∈ GlobalTheory.GrassTop.J Dw.p Dw.q → ∀ r : MvPolynomial ((E →+* ℂ) × ℕ) ℝ, Θ (r * GlobalTheory.GrassTop.ren τ j) = 0 := by
  first | exact @GlobalTheory.GrassTop.admissibleChernForm_kills_grassmannianRelationCopies | exact GlobalTheory.GrassTop.admissibleChernForm_kills_grassmannianRelationCopies | (intros; apply GlobalTheory.GrassTop.admissibleChernForm_kills_grassmannianRelationCopies <;> assumption)
end _root_.GlobalTheory.T
