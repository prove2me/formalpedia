-- Prove2me | solution 1 for Formalism.MainNotions.coverS_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:42:08.175503+00:00
-- url     : https://prove2.me/submissions/f37ed675-68e2-4f6f-9a68-81f312dd529e

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Theorems.hex_4a.hex_82.Thm_Formalism_MainNotions_wt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
theorem _root_.solution {Ix : Type} {D : Ix → D7} (L : ∀ i, SizeData₂ (D i)) (TTn : Finset ℕ) (bTop : ℝ)
    (hTT : ∀ i, (D i).host.TT.image Formalism.HC.Frame.A.val = TTn) (hb : ∀ i (t : (D i).host.TT), ((L i).bT t : ℝ) ≤ bTop)
    (cov : ∀ (i0 : Ix) (u0 : ℕ) (a b : ℕ → ℤ), u0 < (D i0).R.n →
      (∀ t ∈ TTn, aWin (L i0) (a t) ∧ (L i0).sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ bTop) →
      ∃ i : Ix, (D i).host.u0.val = u0 ∧
        ∀ t : (D i).host.TT, (L i).aT t = a (t : (D i).R.A).val ∧
          (L i).bT t = b (t : (D i).R.A).val)
    (i0 : Ix) (u0 : ℕ) (hu : u0 < (D i0).R.n) :
    ∃ i : Ix, (D i).host.u0.val = u0 ∧
      ∀ (t : (D i).host.TT) (t0 : (D i0).host.TT),
        (t : (D i).R.A).val = (t0 : (D i0).R.A).val →
          (L i).aT t = (L i0).aT t0 ∧ (L i).bT t = (L i0).bT t0 := by
  obtain ⟨a, b, hwin, hag⟩ := wt_self (L i0) TTn bTop (hTT i0) (hb i0)
  obtain ⟨i, hi, hcov⟩ := cov i0 u0 a b hu hwin
  refine ⟨i, hi, fun t t0 hv => ?_⟩
  obtain ⟨h1, h2⟩ := hcov t
  obtain ⟨h3, h4⟩ := hag t0
  rw [h1, h2, hv, h3, h4]
  exact ⟨rfl, rfl⟩
end Formalism.MainNotions
