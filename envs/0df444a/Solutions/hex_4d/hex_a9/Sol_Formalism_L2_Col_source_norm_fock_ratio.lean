-- Prove2me | solution 1 for Formalism.L2.Col.source_norm_fock_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:08.74148+00:00
-- url     : https://prove2.me/submissions/3c497b2e-32df-4ce5-a9bd-e8eb0c70a212

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Theorems.hex_cd.hex_61.Thm_Formalism_L2_Col_nfL_self
import Theorems.hex_c4.hex_54.Thm_Formalism_L2_Col_tensor_pairing_pos_def
import Theorems.hex_7a.hex_cb.Thm_Formalism_L2_Col_metric_eq_normalised_fock
import Theorems.hex_f6.hex_2c.Thm_Formalism_L2_Col_formH_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable (K : Type) [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
namespace Formalism.L2.Col
theorem _root_.solution (M : ι → Submodule (𝓞 K) (Fin n → K)) (v : InfinitePlace K) (x : VV K lam) :
    normAt (tenH K lam M).b (tenH K lam M).X v x ^ 2 = fockN (map v.embedding x.1) / extremalFockNormProduct lam := by
  have hs := formH_spec (bVV K lam) (pairK lam fun _ => 1) (tensor_pairing_pos_def K lam) (delK lam M)
  have h1 := hs.2.1 v x x
  rw [metric_eq_normalised_fock, nfL_self] at h1
  have h2 := Formalism.L2.GlobalTheoryTheory.HLatOps.majAt_self (tenH K lam M).b (tenH K lam M).X v x
  exact_mod_cast h2.symm.trans h1
end Formalism.L2.Col
