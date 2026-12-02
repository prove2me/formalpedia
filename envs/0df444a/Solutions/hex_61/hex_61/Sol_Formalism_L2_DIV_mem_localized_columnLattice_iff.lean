-- Prove2me | solution 1 for Formalism.L2.DIV.mem_localized_columnLattice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:06:55.077154+00:00
-- url     : https://prove2.me/submissions/39388cff-e68f-451e-8c14-58a7a9dec287

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_d1.hex_44.Thm_Formalism_L2_DIV_lc_mem_colLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (x : Fin n → K) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (colLat B) ↔
      ∀ a, (((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈
        Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by
  classical
  constructor
  · rintro ⟨s, hs, hx⟩ a
    refine ⟨s, hs, ?_⟩
    have := (lc_mem_colLat B _).1 hx a
    rwa [Matrix.mulVec_smul] at this
  · intro h
    choose s hs hx using h
    refine ⟨∏ a, s a, ?_, ?_⟩
    · intro hmem
      obtain ⟨a, _, ha⟩ := (w.isPrime.prod_mem_iff).1 hmem
      exact hs a ha
    · rw [lc_mem_colLat]
      intro a
      rw [Matrix.mulVec_smul, Pi.smul_apply, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ a), mul_comm,
        mul_smul]
      exact Submodule.smul_mem _ _ (hx a)
end Formalism.L2.DIV
