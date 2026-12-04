-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_of_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:18:18.821339+00:00
-- url     : https://prove2.me/submissions/d9b6af4a-c035-4287-a4f1-0b991550f651

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_f9.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_mul
import Theorems.hex_8d.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_C
import Theorems.hex_df.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution {D : D7} (T : Tor D) (e : FamE D) {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (h1 : ∀ (t : VC D N N') (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TorsPrime D p (La D T L L') t →
      admitted D N N' L₁ L₁' → EqAt D p L L₁ → EqAt D p L' L₁' →
      JetsInt D lam (YYl D L L') (pSer D lam (U D T t (e N N' L₁ L₁'))))
    (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (hF : IsComb D T e lam L L' F) :
    JetsInt D lam (YYl D L L') F := by
  obtain ⟨m, r, t, L₁, L₁', hr, ht, hA, rfl⟩ := hF
  refine jetsInt_sum _ _ fun k _ => jetsInt_mul (jetsInt_C (hr k)) ?_
  exact h1 (t k) (L₁ k) (L₁' k) (ht k) (hA k).1 (hA k).2.1 (hA k).2.2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
