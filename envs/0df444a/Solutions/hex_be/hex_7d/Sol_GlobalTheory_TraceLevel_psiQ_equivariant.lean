-- Prove2me | solution 1 for GlobalTheory.TraceLevel.psiQ_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:37.804247+00:00
-- url     : https://prove2.me/submissions/d21141b1-6745-46c4-8500-862a8b48ccee

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePairingInjectiveEquivariantLevelMap
import Theorems.hex_d8.hex_64.Thm_GlobalTheory_TraceLevel_psiQ_mk
import Theorems.hex_60.hex_88.Thm_GlobalTheory_TraceLevel_uv_act
import Theorems.hex_e0.hex_bd.Thm_P2M_GlobalTheory_TraceLevel_actQ_mk__80f89773b8ba
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.TraceLevel
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
  {A A' : GRep ↥(GK K) ℚ_[l] LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
  {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} {lam : LL →ₗ[ℚ_[l]] ℚ_[l]}
  (h2 : ∀ y, y ∈ LA'.T ↔ ∀ x ∈ LA.T, ∃ a : O, m x y = algebraMap O LL a)
  (hlam : ∀ a : LL, (∀ b : O, ∃ u : ℤ_[l], lam (a * algebraMap O LL b) = (u : ℚ_[l])) ↔
      ∃ b : O, algebraMap O LL b = a)
variable {r : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod (l ^ r)) M]
  (e : (↥LA.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)) ≃+ M)
include e
namespace GlobalTheory.TraceLevel
theorem _root_.solution (c : ↥(GK K) → LL)
    (h1 : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = c g * m x y)
    (hc : ∀ g : ↥(GK K), ∃ w : ℤ_[l], c g = algebraMap ℚ_[l] LL (w : ℚ_[l]) ∧
      (PadicInt.toZModPow r w : ZMod (l ^ r)) =
        ((Formalism.GaloisCohomology.cycK l K.1 r (IntermediateField.fixingSubgroupEquiv K.1 g) : (ZMod (l ^ r))ˣ) :
          ZMod (l ^ r)))
    (hI : StableSub LA (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T))
    (hI' : StableSub LA' (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T))
    (rho : Representation (ZMod (l ^ r)) (Formalism.GaloisCohomology.GK l K.1) M)
    (hrho : ∀ g x, rho g (e x) = e (actQ LA _ hI ((IntermediateField.fixingSubgroupEquiv K.1).symm g) x))
    (g : Formalism.GaloisCohomology.GK l K.1) (q : ↥LA'.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) :
    psiQ h2 hlam e (actQ LA' _ hI' ((IntermediateField.fixingSubgroupEquiv K.1).symm g) q) =
      ReciprocityTheory.Gal.twDual (Formalism.GaloisCohomology.cycK l K.1 r) rho g (psiQ h2 hlam e q) := by
  induction q using Submodule.Quotient.induction_on with
  | H y =>
  apply tracePairingLevelDual_ext e
  intro x
  have key : psiQ h2 hlam e (Submodule.Quotient.mk
        (actT LA' ((IntermediateField.fixingSubgroupEquiv K.1).symm g) y))
        (e (Submodule.Quotient.mk x)) =
      ((Formalism.GaloisCohomology.cycK l K.1 r g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
        psiQ h2 hlam e (Submodule.Quotient.mk y) (e (Submodule.Quotient.mk
          (actT LA ((IntermediateField.fixingSubgroupEquiv K.1).symm g)⁻¹ x))) := by
    rw [psiQ_mk h2 hlam e, psiQ_mk h2 hlam e]
    exact uv_act h2 hlam c h1 hc g x y
  have hinv : (IntermediateField.fixingSubgroupEquiv K.1).symm g⁻¹ =
      ((IntermediateField.fixingSubgroupEquiv K.1).symm g)⁻¹ := map_inv _ g
  have hr : rho g⁻¹ (e (Submodule.Quotient.mk x)) = e (Submodule.Quotient.mk
      (actT LA ((IntermediateField.fixingSubgroupEquiv K.1).symm g)⁻¹ x)) := by
    have h0 := hrho g⁻¹ (Submodule.Quotient.mk x)
    rw [hinv] at h0
    exact h0.trans (congrArg e (actQ_mk' LA _ hI _ x))
  have hA' := actQ_mk' LA' _ hI' ((IntermediateField.fixingSubgroupEquiv K.1).symm g) y
  have s1 := congrArg (fun q => psiQ h2 hlam e q (e (Submodule.Quotient.mk x))) hA'
  have s2 := congrArg (fun t => ((Formalism.GaloisCohomology.cycK l K.1 r g : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) *
    psiQ h2 hlam e (Submodule.Quotient.mk y) t) hr
  have s3 := ReciprocityTheory.Gal.twDual_apply (Formalism.GaloisCohomology.cycK l K.1 r) rho g
    (psiQ h2 hlam e (Submodule.Quotient.mk y)) (e (Submodule.Quotient.mk x))
  beta_reduce at s1 s2
  exact s1.trans (key.trans (s2.symm.trans s3.symm))
end GlobalTheory.TraceLevel
