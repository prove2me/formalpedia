-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.minorFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:04:36.325198+00:00
-- url     : https://prove2.me/submissions/06205a61-176f-426c-965a-04cf6b1a0b7d

import Definitions.hex_85.hex_a6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_CayDivOf
import Definitions.hex_49.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorIter
import Definitions.hex_c8.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorFormula
import Theorems.hex_41.hex_de.Thm_PositivityTheory_Rg_Sw_SP_phi_X
import Theorems.hex_92.hex_d5.Thm_PositivityTheory_Rg_Sw_SP_iter_phi
import Theorems.hex_a4.hex_84.Thm_PositivityTheory_Rg_Sw_SP_prodId
import Theorems.hex_f2.hex_0d.Thm_PositivityTheory_Rg_Sw_SP_Mi_iter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw.SP.Mi
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution : MinorFormula := by
  intro n s hs m b ρ N I J
  have h1 : (1 : Fm n) = phi b I J 1 := (map_one _).symm
  rw [h1, iter_phi, iter]
  have hc : (∏ l ∈ Finset.range N, ∏ i ∈ Finset.range ρ,
      (MvPolynomial.C (alMn m b) + (l : Pm (Polynomial ℂ) ρ) - (i : Pm (Polynomial ℂ) ρ))) =
      MvPolynomial.C (∏ l ∈ Finset.range N, ∏ i ∈ Finset.range ρ, (alMn m b + (l : Polynomial ℂ) - (i : Polynomial ℂ))) := by
    simp [map_prod]
  have hdet : phi b I J ((Xm (Polynomial ℂ) ρ).det) = Matrix.det (fun p q : Fin ρ => yv b (J p) (I q)) := by
    rw [AlgHom.map_det]
    congr 1
    ext p q
    simp [Xm, phi_X]
  rw [hc, map_mul, map_pow, hdet]
  simp only [phi, rename_C]
  rw [Algebra.smul_def, ← mul_assoc]
  congr 1
  rw [MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul]
  congr 1
  exact prodId _ _ ρ N
end PositivityTheory.Rg.Sw.SP
