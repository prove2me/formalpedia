-- Prove2me | solution 1 for Formalism.L2.Col.twIdeal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:07:16.016838+00:00
-- url     : https://prove2.me/submissions/4e880d21-0b4e-47da-a74c-cddfb1e64641

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
import Theorems.hex_f1.hex_c3.Thm_Formalism_L2_Col_twIdeal_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    twIdeal lam M hM ≠ 0 := by
  intro h
  obtain ⟨dd, hdd, -, h2⟩ := twisted_localisation_comparable lam M hM
  have hmem : dd • (1 : K) ∈ (twIdeal lam M hM : Submodule (𝓞 K) K) := by
    rw [twIdeal_coe, twId_eq, Submodule.mem_iInf]
    exact fun w => h2 w 1 (Submodule.mem_one.2 ⟨1, map_one _⟩)
  rw [h] at hmem
  have h0 : dd • (1 : K) = 0 := (FractionalIdeal.mem_zero_iff _).1 hmem
  rw [Algebra.smul_def, mul_one] at h0
  exact hdd ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).1 h0)
end Formalism.L2.Col
