-- Prove2me | solution 1 for GlobalTheory.LevGChar.i_resRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:45:26.499429+00:00
-- url     : https://prove2.me/submissions/ad49f7e0-e1c5-4fae-80ad-75575ee11b3c

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_49.Thm_ReciprocityTheory_Aut_adic_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.LevGChar
theorem _root_.solution (s : SplitPlace L) (z : s.v.adicCompletion (maximalRealSubfield L)) :
    Valued.v z = 1 → Valued.v (s.i ((NX.resRep s s.w z : 𝓞 L) : L) - z) < 1 := by
  intro hz
  obtain ⟨a, ha⟩ := ReciprocityTheory.Aut.adic_exists_approx s.v z (le_of_eq hz)
  have e : s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L) =
      algebraMap (𝓞 (maximalRealSubfield L)) (s.v.adicCompletion (maximalRealSubfield L)) a := by
    rw [ReciprocityTheory.Aut.split_coe_algebraMap, AlgHom.commutes]; rfl
  have h1 : Valued.v (s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L) - z) < 1 := by
    rw [e, ← Valuation.map_neg, neg_sub]; exact ha
  have hex : ∃ u : 𝓞 L, u ∉ s.w.asIdeal ∧ Valued.v (s.i (u : L) - z) < 1 := by
    refine ⟨_, fun hm => ?_, h1⟩
    have hlt : Valued.v (s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L)) < 1 := hm
    have h2 : Valued.v (s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L)) = 1 := by
      have e2 : s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L) =
          z + (s.i ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a : 𝓞 L) : L) - z) := by ring
      rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact h1), hz]
    rw [h2] at hlt
    exact lt_irrefl _ hlt
  unfold NX.resRep
  rw [dif_pos hex]
  exact hex.choose_spec.2
end GlobalTheory.LevGChar
