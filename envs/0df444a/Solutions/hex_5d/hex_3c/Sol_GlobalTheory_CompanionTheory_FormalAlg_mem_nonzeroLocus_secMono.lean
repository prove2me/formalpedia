-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.mem_nonzeroLocus_secMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:01:20.525448+00:00
-- url     : https://prove2.me/submissions/9ae3ab81-4830-4d6c-b263-032ff673058b

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_3e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VeryAmpleTensorPowerSections
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_CompanionTheory_FormalAlg_mem_basicOpen_prod
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {X : Scheme.{0}} {L : LB X} {τ : Type} {d D : ℤ} {k : ℕ} (h : d * k = D)
    (a : τ → LB.Sec (pw L d)) (w : Fin k → τ) (hk : 1 ≤ k) (y : X) :
    y ∈ nonzeroLocus (secMono h a w) ↔ ∀ l, y ∈ nonzeroLocus (a (w l)) := by
  constructor
  · intro hy l
    obtain ⟨c, hc⟩ := exists_chart_of_mem_nonzeroLocus hy
    have h1 := (mem_nonzeroLocus_iff_basicOpen (secMono h a w) hc).1 hy
    exact (mem_nonzeroLocus_iff_basicOpen (a (w l)) hc).2
      ((mem_basicOpen_prod Finset.univ (fun l => chartFn (a (w l)) c) hc).1 h1 l (Finset.mem_univ l))
  · intro hy
    obtain ⟨c, hc⟩ := exists_chart_of_mem_nonzeroLocus (hy ⟨0, hk⟩)
    refine (mem_nonzeroLocus_iff_basicOpen (secMono h a w) hc).2 ?_
    exact (mem_basicOpen_prod Finset.univ (fun l => chartFn (a (w l)) c) hc).2 fun l _ =>
      (mem_nonzeroLocus_iff_basicOpen (a (w l)) hc).1 (hy l)
end GlobalTheory.CompanionTheory.FormalAlg
