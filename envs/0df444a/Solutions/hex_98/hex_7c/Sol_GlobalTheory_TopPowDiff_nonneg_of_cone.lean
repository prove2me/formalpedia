-- Prove2me | solution 1 for GlobalTheory.TopPowDiff.nonneg_of_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:20.256736+00:00
-- url     : https://prove2.me/submissions/5633aecb-c059-4eb2-8b69-6041d7b64d1d

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_3e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBound
import Theorems.hex_e6.hex_19.Thm_GlobalTheory_TopPowDiff_nonneg_of_span
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopPowDiff
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
namespace GlobalTheory.TopPowDiff
theorem _root_.solution {D : ℕ} (num : GlobalTheory.VertForm.Form E D) (G : Set E)
    (F : MultilinearMap ℝ (fun _ : Fin D => E) ℝ)
    (hrad : ∀ N N' : Fin D → E, (∀ j, N j - N' j ∈ GlobalTheory.VertForm.rad num) → F N = F N')
    (hF : ∀ N : Fin D → E, (∀ j, N j ∈ G) → 0 ≤ F N) :
    ∀ N : Fin D → E, (∀ j, N j ∈ GlobalTheory.VertForm.cone num G) → 0 ≤ F N := by
  intro N hN
  choose z hz hzr using hN
  rw [hrad N z hzr]
  exact nonneg_of_span F G hF z hz
end GlobalTheory.TopPowDiff
