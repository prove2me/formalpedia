-- Prove2me | solution 1 for GlobalTheory.FitHecke.genAt_of_splitOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:47:28.92136+00:00
-- url     : https://prove2.me/submissions/d0487e6b-993c-486f-a717-9f19d03c6e41

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {i : D.nd.Loc} {v : PlE D.host} {k : ℕ} (hv : SplitOut D.nd i v)
    (h1 : 1 ≤ k) (h2 : k ≤ D.R.nV) :
    GenAt D (D.what₂.places.resChar (D.nd.w i)) (T.B.Qc (D.nd.j i) (D.nd.w i)) v k := by
  obtain ⟨hs, hl, hS, hQ⟩ := hv
  rw [D.nd.w_l i, ← T.Q_eq _ _ i (mem_locs_self i)]
  exact ⟨hs, hl, fun h => hS ((D.nd.S_def i v).2 h), hQ, h1, h2⟩
end GlobalTheory.FitHecke
