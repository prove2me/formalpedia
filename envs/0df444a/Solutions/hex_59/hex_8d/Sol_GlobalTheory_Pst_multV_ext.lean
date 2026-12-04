-- Prove2me | solution 1 for GlobalTheory.Pst.multV_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:21:56.940243+00:00
-- url     : https://prove2.me/submissions/bc92906b-0f5f-467a-9711-a1d4f65e1d94

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_de.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemFiniteCocyclesIffBcrisTensorCoboundary
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Theorems.hex_a4.hex_8f.Thm_GlobalTheory_Pst_finrank_eq_of_coord
import Theorems.hex_94.hex_67.Thm_GlobalTheory_Pst_vecCoord_rep
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_CoeffExt_mem_FildR_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CoeffExt
open Formalism.MainNotions.N (mapRep iotaOQ LocTie)
open GlobalTheory GlobalTheory.Pst
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
variable {LL' : Type} [Field LL'] [Algebra Qp LL'] [Algebra LL LL'] [IsScalarTower Qp LL LL']
  [FiniteDimensional LL LL'] {m : ℕ}
variable {ρ : Representation LL G (Fin m → LL)} {ρ' : Representation LL' G (Fin m → LL')}
  (hρ : ∀ g, ∃ M : Matrix (Fin m) (Fin m) LL, (∀ x, ρ g x = M.mulVec x) ∧
    ∀ x, ρ' g x = (M.map (algebraMap LL LL')).mulVec x)
include hρ
namespace GlobalTheory.Pst
theorem _root_.solution (τ : K →ₐ[Qp] LL) (τ' : K →ₐ[Qp] LL') (hτ : ∀ c, τ' c = algebraMap LL LL' (τ c))
    (a : ℤ) : multV PD ρ' τ' a = multV PD ρ τ a := by
  have h := fun b => finrank_eq_of_coord (tensCoord (vecCoord LL LL' m) BdR) _ _
    (mem_FildR_iff PD (vecCoord_rep hρ) τ τ' hτ b)
  rw [multV, multV, h, h]
end GlobalTheory.Pst
