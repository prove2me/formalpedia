-- Prove2me | solution 1 for GlobalTheory.FitHecke.Q_conj_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:41.76869+00:00
-- url     : https://prove2.me/submissions/d8db54f3-d7ce-4f33-a1cb-1e802ead3cce

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self
import Theorems.hex_c2.hex_bc.Thm_P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (T : NormalizedLocalCompatibility D M) (i : D.nd.Loc) (w w' : PlE D.host) (hc : IsConjPl D.host w w')
    (hw : w ∈ D.nd.Q i) : w' ∈ D.nd.Q i := by
  have hi := mem_locs_self (D := D) i
  rw [T.Q_eq _ _ i hi] at hw ⊢
  exact T.B.Qc_conj _ _ w' w hw (isConjPl_symm' hc)
