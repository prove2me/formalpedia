-- Prove2me | solution 1 for GlobalTheory.CuspCoef.eventually_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:49:13.024515+00:00
-- url     : https://prove2.me/submissions/703e8a0e-ed62-4463-9f20-060a49a7e3bc

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitone
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Theorems.hex_6d.hex_e7.Thm_GlobalTheory_CuspCoef_vanishing
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CuspCoef
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CuspCoef
theorem _root_.solution {N : ℕ} {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
    (hJ : ∀ (r t : ℕ) (h : r + t = N), 0 < r → 0 < t →
      Subsingleton (Jacquet π (unipRad k (two (stdSum h)))))
    (x : V) (m : Module.Dual ℂ V) (hm : IsOpen {g | π.dual g m = m}) (r : ℕ) (hr0 : 0 < r) (hrN : r < N) :
    ∀ᶠ M : ℕ in atTop, ∀ ν : Fin N → ℤ, Antitone ν → (M : ℤ) ≤ ν ⟨r - 1, by omega⟩ - ν ⟨r, hrN⟩ →
      m (π (GlobalTheory.GLDoubling.torusElt k (Fin N) ϖ ν) x) = 0 := by
  have h : r + (N - r) = N := by omega
  obtain ⟨M0, hM0⟩ := vanishing h hϖ π
    (Submodule.Quotient.subsingleton_iff.1 (hJ r (N - r) h hr0 (by omega))) m hm x
  filter_upwards [eventually_ge_atTop M0] with M hM ν hν hgap
  refine hM0 ν fun i j hi hj => ?_
  have h1 : ν ⟨r - 1, by omega⟩ ≤ ν i := hν (Fin.mk_le_mk.2 (by omega))
  have h2 : ν j ≤ ν ⟨r, hrN⟩ := hν (Fin.mk_le_mk.2 (by omega))
  have h3 : (M0 : ℤ) ≤ M := by exact_mod_cast hM
  omega
end GlobalTheory.CuspCoef
