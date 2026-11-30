-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.jet_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:22:05.062227+00:00
-- url     : https://prove2.me/submissions/a392ba68-e96a-4950-b736-339c8949ca64

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_9a.hex_c3.Thm_P2M_Formalism_MainNotions_flipTwoThree_N_pos__2095adf4831e
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_0a.Thm_Formalism_HermitianLattices_TraceIntegrality_product_of_jets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (hJ : JetInt D) (i : ℕ) (s : D.what₂.LL →+* ℂ) (Th : (Gx D i → ℂ) → ℂ)
    (cf : (Gx D i →₀ ℕ) → ℂ) (S2 : ℝ)
    (h1 : ∀ z, HasSum (fun e => cf e * e.prod fun g k => z g ^ k) (Th z)) (h2 : ∀ z, dens D i s Th z ≤ S2)
    (n : D.what₂.Tau → ℕ) (E : Finset (Gx D i →₀ ℕ))
    (hE : ∀ e ∈ E, ∀ τ, ∑ ac : Fin (D.R.N i) × Fin (D.R.N (i + 1)), e (τ, ac) = n τ) :
    jetN D i s cf n E ≤ S2 * jetF D i n :=
  Formalism.HermitianLattices.TraceIntegrality.product_of_jets D.what₂.Tau n (D.R.N i * D.R.N (i + 1)) _ S2
    (Nat.mul_pos (N_pos' D i) (N_pos' D (i + 1)))
    (le_trans (by unfold dens; positivity) (h2 0)) (hJ i s Th cf S2 h1 h2 n E hE)
end Formalism.MainNotions.flipTwoThree
