-- Prove2me | solution 1 for GlobalTheory.HeckeKeepsGood.mem_of_typePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:26:40.658058+00:00
-- url     : https://prove2.me/submissions/95d0bbc7-a870-424d-8af7-91d18591936f

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalOperatorCommuteLevelFiniteGroup
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeKeepsGood
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading
variable {D : D7}
namespace GlobalTheory.HeckeKeepsGood
theorem _root_.solution {pb : Fin 2 → 𝓞 D.host.E} {Pg : Finset (Formalism.L2.DIV.Pl D.host.E)}
    (h : IsTypePlaces D.host.g pb Pg) {PP : Formalism.L2.DIV.Pl D.host.E} (hPP : PP ∈ Pg) :
    ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by
  rw [h.2, Formalism.L2.DIV.mem_primesOf] at hPP
  obtain ⟨c₀, h₀⟩ := GlobalTheory.LevSplit.exists_conj (pb 0)
  obtain ⟨c₁, h₁⟩ := GlobalTheory.LevSplit.exists_conj (pb 1)
  have e : ∀ i (c : 𝓞 D.host.E), (c : D.host.E) = star (pb i : D.host.E) → (D.host.g i : 𝓞 D.host.E) = pb i * c := by
    intro i c hc
    apply RingOfIntegers.coe_injective
    rw [map_natCast, map_mul, ← h.1.norm i, ← hc]
  rw [Nat.cast_mul, e 0 c₀ h₀, e 1 c₁ h₁, mul_mul_mul_comm]
  exact PP.asIdeal.mul_mem_right _ hPP.2
end GlobalTheory.HeckeKeepsGood
