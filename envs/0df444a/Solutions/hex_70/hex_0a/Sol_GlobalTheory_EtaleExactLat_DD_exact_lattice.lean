-- Prove2me | solution 1 for GlobalTheory.EtaleExactLat.DD_exact_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:03:14.240007+00:00
-- url     : https://prove2.me/submissions/ff272c5e-6c9b-4253-a909-c084f37b6dab

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Theorems.hex_63.hex_2f.Thm_GlobalTheory_EtaleExactLat_exact_of_tie_lattice
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_EtaleExact_finite_OL
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_EtaleExact_isUnit_or_dvd_pow
import Theorems.hex_74.hex_44.Thm_GlobalTheory_EtaleExact_map_ne_top_of_tie
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaleExactLat
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.EtaleExactLat
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (H : LocHW l P) (E : LocFon l P AI H) (K LL : FinExt l) (s : ℕ) (h : Good K s LL) (T' T T'' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : LatHom T'.L T.L) (g : LatHom T.L T''.L), Function.Injective f.f → (∀ z ∈ T''.L.T, ∃ x ∈ T.L.T, g.f x = z) → (∀ x ∈ T.L.T, g.f x = 0 ↔ ∃ y ∈ T'.L.T, f.f y = x) → Function.Injective ((H.W K s LL h).map f) ∧ Function.Surjective ((H.W K s LL h).map g) ∧ Function.Exact ((H.W K s LL h).map f) ((H.W K s LL h).map g) := by
  intro l _ P AI H E K LL s h T' T T'' f g hf hg hfg
  haveI := EtaleExact.finite_OL LL
  haveI : IsNoetherianRing ↥(OL LL) := IsNoetherianRing.of_finite ℤ_[l] ↥(OL LL)
  have hp : (P.PD K).p = l := P.PD_p K
  have key := exact_of_tie_lattice (E.E K s LL h).tie
    (EtaleExact.map_ne_top_of_tie (E.E K s LL h).tie
      (by rw [hp]; exact EtaleExact.isUnit_or_dvd_pow P LL)
      (by rw [hp]; exact EtaleExact.sep_RW LL)) T' T T'' f g hf hg hfg
  exact ⟨key.1, key.2.2, key.2.1⟩
end GlobalTheory.EtaleExactLat
