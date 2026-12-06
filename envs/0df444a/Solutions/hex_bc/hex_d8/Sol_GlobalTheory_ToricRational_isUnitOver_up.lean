-- Prove2me | solution 1 for GlobalTheory.ToricRational.isUnitOver_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:20.087232+00:00
-- url     : https://prove2.me/submissions/84610c88-3fa7-4d6e-b43f-64e1e1204433

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_88.hex_d4.Thm_GlobalTheory_CMVal_suppAt_single
import Theorems.hex_cf.hex_fe.Thm_P2M_GlobalTheory_CMVal_Fibre_coord_inv__516d95d00b29


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
namespace GlobalTheory.ToricRational
theorem _root_.solution {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {l : ℕ}
    {v : HeightOneSpectrum (𝓞 K)} (hv : (l : 𝓞 K) ∈ v.asIdeal) {x : (v.adicCompletion K)ˣ} (hx : Formalism.L2.Host.IsUnitAt v x) :
    IsUnitOver l (upIdele K E (single v x)) := by
  have key : ∀ x : (v.adicCompletion K)ˣ, Formalism.L2.Host.IsUnitAt v x → ∀ P : HeightOneSpectrum (𝓞 E),
      Valued.v ((upIdele K E (single v x) : Af E) P) ≤ 1 := fun x hx P => by
    refine GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.finiteCompletionMap_mapsTo K E P (x := (single v x : Af K) (P.under (𝓞 K))) ?_
    show Valued.v ((single v x : Af K) (P.under (𝓞 K))) ≤ 1
    by_cases h : P.under (𝓞 K) = v
    · subst h
      rw [single_self]
      exact le_of_eq hx
    · rw [suppAt_single v x _ h, map_one]
  refine fun P => ⟨le_antisymm (key x hx P) ?_, fun hP => ?_⟩
  · have h1 := key x⁻¹ (by
      show Valued.v _ = 1
      rw [Units.val_inv_eq_inv_val, map_inv₀, show Valued.v (x : v.adicCompletion K) = 1 from hx, inv_one]) P
    rw [map_inv, map_inv, ← coe_coord, Fibre.coord_inv', Units.val_inv_eq_inv_val, map_inv₀,
      inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Units.ne_zero _)))] at h1
    exact h1
  · show GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.finiteCompletionMap K E P ((single v x : Af K) (P.under (𝓞 K))) = 1
    rw [suppAt_single v x _ fun h => hP ?_, map_one]
    subst h
    rw [← map_natCast (algebraMap (𝓞 K) (𝓞 E))]
    exact hv
end GlobalTheory.ToricRational
