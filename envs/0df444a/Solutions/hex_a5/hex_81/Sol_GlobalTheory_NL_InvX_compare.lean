-- Prove2me | solution 1 for GlobalTheory.NL.InvX.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:14:32.368161+00:00
-- url     : https://prove2.me/submissions/664c6b55-211e-40b6-ba34-94edcd055d97

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinf
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityTensorAinfCoefficients
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertX
import Theorems.hex_87.hex_94.Thm_GlobalTheory_NL_InvX_basis_rank
import Theorems.hex_e8.hex_75.Thm_GlobalTheory_NL_InvX_sand_of
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.InvX
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    {W : LocWach PD LL O v n} (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.NL.InvX
theorem _root_.solution
    (hA : ∀ (p q : Type) [Fintype p] [Fintype q] (Z : Matrix p q RW) (P : Matrix p p RA)
      (P' : Matrix q q RA) (Y : Matrix p q RA),
      Z.map φR = P.map inclR * Z * P'.map inclR + Y.map inclR → ∀ a b, Z a b ∈ Set.range inclR)
    (hφ : ∀ a, inclR (E.io (W.φA a)) = φR (inclR (E.io a)))
    (hE : ∀ x : W.EE, (∃ y, inclR y = E.ioE x) → ∃ a : LetA O n, algebraMap _ W.EE a = x)
    (T : LocLat G Qp LL O) [Nontrivial O] (hT : IsCrys PD T.ρ)
    (hb : Nonempty (Basis (Fin (Module.finrank O ↥T.L.T)) (LetA O n) ↥(W.N T)))
    (S : Submodule (LetA O n) (W.DD T)) (hS : FreeA W T S)
    (hB : IsBaseChange W.EE S.subtype)
    (hS1 : ∀ x ∈ S, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ S)
    (hS2 : ∀ y ∈ S, ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T S) :
    ∃ a : ℕ, (∀ x ∈ S, W.X ^ a • x ∈ W.N T) ∧ ∀ x ∈ W.N T, W.X ^ a • x ∈ S := by
  have : Nontrivial W.EE := W.EE_inj.nontrivial
  obtain ⟨b⟩ := hb
  obtain ⟨b₁⟩ := basis_rank T S hS hB
  obtain ⟨m, h1, h2⟩ := sand_of E hA hφ hE T (W.N T) b (W.N_base T hT) (W.N_φ T) (W.N_φinv T)
  obtain ⟨m', h1', h2'⟩ := sand_of E hA hφ hE T S b₁ hB hS1 hS2
  refine ⟨m + m', fun x hx => ?_, fun x hx => ?_⟩
  · rw [pow_add, mul_smul]
    exact h2 _ (h1' x hx)
  · rw [add_comm, pow_add, mul_smul]
    exact h2' _ (h1 x hx)
end GlobalTheory.NL.InvX
