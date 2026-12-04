-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegBound.nF_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:15:14.768787+00:00
-- url     : https://prove2.me/submissions/cd8ecae5-9c71-4b82-bc45-fe93b70b21ac

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_38.hex_b9.Thm_GlobalTheory_CompanionTheory_DegBound_sz_nonneg
import Theorems.hex_89.hex_dc.Thm_GlobalTheory_CompanionTheory_DegBound_nF_nonneg
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (hF : MulF) (w : HeightOneSpectrum (𝓞 E)) (g : Matrix (Fin n) (Fin n) (Ad E))
    (hg : ∀ i j, g i j ∈ intAd E) (B : Matrix (Fin n) (Fin k) (Ad E)) :
    nF ((g * B).map (cW w)) ≤ nF (B.map (cW w)) := by
  rw [Matrix.map_mul]
  have h1 := (hF _ (Fin n) (Fin n) (Fin k) (B.map (cW w))).1 (g.map (cW w))
  have h2 : sz (g.map (cW w)) ≤ 1 := Real.iSup_le (fun p => hg p.1 p.2 w) zero_le_one
  have h3 : sz (g.map (cW w)) ^ Fintype.card (Fin k) ≤ 1 := pow_le_one₀ (sz_nonneg _) h2
  exact h1.trans (mul_le_of_le_one_left (nF_nonneg _) h3)
end GlobalTheory.CompanionTheory.DegBound
