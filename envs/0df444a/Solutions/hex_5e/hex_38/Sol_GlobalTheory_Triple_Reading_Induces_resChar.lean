-- Prove2me | solution 1 for GlobalTheory.Triple.Reading.Induces.resChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:40:15.558214+00:00
-- url     : https://prove2.me/submissions/7968b02a-dee9-401d-b863-92cad8e9429b

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary (embOver)
variable {D : D7}
variable {X : NTw D.R D.host D.what₂ D.LL0 D.nd} {i : X.Tw} {b : Bool}
namespace GlobalTheory.Triple
namespace Reading.Induces
theorem _root_.solution {ρ : Reading X i b} {w : D.what₂.places.Pl} (h : ρ.Induces w) :
    D.what₂.places.resChar w = X.l i := by
  by_contra hne
  have hp := D.what₂.places.resChar_prime w
  have h1 : ‖((D.what₂.places.resChar w : ℕ) : Qbar (X.l i))‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[X.l i] (Qbar (X.l i))), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (X.lPrime i).out hp).2 (Ne.symm hne)
  have h2 := (h ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)⁻¹).2 (by
    rw [map_inv₀, map_inv₀, map_natCast, map_natCast, norm_inv, h1, inv_one])
  have h3 := (D.what₂.places.val w).map_mul ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)
    ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)⁻¹
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), AddValuation.map_one, D.what₂.places.val_resChar] at h3
  have h4 : (0 : WithTop ℤ) < (((D.what₂.places.ramIdx w : ℕ) : ℤ) : WithTop ℤ) := by
    exact_mod_cast D.what₂.places.ramIdx_pos w
  exact absurd h3 (lt_of_lt_of_le h4 (le_add_of_nonneg_right h2)).ne
end Reading.Induces
end GlobalTheory.Triple
