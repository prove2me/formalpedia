-- Prove2me | solution 1 for GlobalTheory.T.ringEquiv_sub_mem_maximalIdeal_of_purelyInsep_residue
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:29:03.29008+00:00
-- url     : https://prove2.me/submissions/a2310b3f-8ca0-47ca-8ee0-75b150f792a1

import Mathlib
import Definitions.hex_f6.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivSubMemMaximalIdealOfPurelyInsepResidue
import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivSubMemMaximalIdealOfPurelyInsepResidueStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (A R R' : Type) [CommRing A] [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (b : A →+* R) (θ : R →+* R') [IsLocalHom θ] (q : ℕ) [ExpChar (ResidueField R) q] (σ : R' ≃+* R'), (∀ x : ResidueField R, ∃ n : ℕ, ∃ a : A, x ^ q ^ n = residue R (b a)) → (∀ a, σ (θ (b a)) = θ (b a)) → ∀ r, σ (θ r) - θ r ∈ maximalIdeal R' := by
  intro A R R' _ _ _ _ _ b θ _ q _ σ hres hfix r
  obtain ⟨n, a, h⟩ := hres (residue R r)
  have hq' : ExpChar (ResidueField R') q :=
    expChar_of_injective_ringHom (ResidueField.map θ).injective q
  rw [← Ideal.Quotient.eq]
  change residue R' (σ (θ r)) = residue R' (θ r)
  have key : ∀ y : R, residue R' (θ y) = ResidueField.map θ (residue R y) := fun y =>
    (ResidueField.map_residue θ y).symm
  have keyσ : ∀ y : R', residue R' (σ y) = ResidueField.map (σ : R' →+* R') (residue R' y) := fun y =>
    (ResidueField.map_residue (σ : R' →+* R') y).symm
  have ht : residue R' (θ r) ^ q ^ n = residue R' (θ (b a)) := by
    rw [key, key, ← map_pow, h]
  have hs : residue R' (σ (θ r)) ^ q ^ n = residue R' (θ (b a)) := by
    rw [keyσ, ← map_pow, ht, ← keyσ, hfix a]
  have hd : (residue R' (σ (θ r)) - residue R' (θ r)) ^ q ^ n = 0 := by
    rw [sub_pow_expChar_pow, hs, ht, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_pos (expChar_pos (ResidueField R') q) n).ne' |>.mp hd)
