-- Prove2me | solution 1 for GlobalTheory.BKGal.CrysInteg.factorial_mul_coeff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:14.853123+00:00
-- url     : https://prove2.me/submissions/8231c66d-a575-49e4-abdf-21ed19bb10b9

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCrystalCoordCoeffMem
import Theorems.hex_d5.hex_b3.Thm_GlobalTheory_BKGal_CrysInteg_mem_of_semiBC
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_37.hex_1e.Thm_GlobalTheory_BK_frob_mem_A
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.CrysInteg
namespace GlobalTheory.BKGal.CrysInteg
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod O K l e a ι) (EE : FCrys l ↥(OL (ϖ.field a))) (c : EE.M (ϖ.prism a) →+ Vec K a ι), (∀ x, c x ∈ P.M) → ∀ (PP : Obj l ↥(OL (ϖ.field a))) (p : GlobalTheory.Prism.Hom (ϖ.prism a) PP) (J : ZMod a → PP.A →+* K⟦X⟧⟦X⟧), (∀ τ y (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (J τ y) ∈ S O K e) → ∀ lam : EE.M PP →+ (ZMod a → ι → K⟦X⟧⟦X⟧), (∀ (r : PP.A) (y : EE.M PP) τ i, lam (r • y) τ i = J τ r * lam y τ i) → (∀ x τ i, lam (EE.tr p x) τ i = PowerSeries.C (frob K l (c x (τ - 1) i))) → ∀ y τ i (k : ℕ), (k.factorial : K⟦X⟧) * coeff k (lam y τ i) ∈ S O K e := by
  intro l _ a e _ _ O K _ _ _ _ _ _ _ _ _ t ϖ ι _ _ P EE c hc PP p J hJ lam hsm htr y τ i k
  refine mem_of_semiBC (EE.tr_bc p) lam (divSub (S O K e).toSubring τ i k) (fun r x => ?_) y
  change (k.factorial : K⟦X⟧) * coeff k (lam (r • EE.tr p x) τ i) ∈ S O K e
  rw [hsm, htr, PowerSeries.coeff_mul_C, ← mul_assoc]
  exact mul_mem (hJ τ r k) (A_le_S l e (frob_mem_A l (mem_tot.1 (hc x) (τ - 1) i)))
end GlobalTheory.BKGal.CrysInteg
