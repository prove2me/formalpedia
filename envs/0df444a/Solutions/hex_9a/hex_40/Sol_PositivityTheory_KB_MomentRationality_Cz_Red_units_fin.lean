-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Red.units_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:52.860051+00:00
-- url     : https://prove2.me/submissions/e7168c6e-9a19-467a-bd13-e8a91d2eefe2

import Mathlib
import Definitions.hex_5b.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_DdMemUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Red
open NumberField
namespace PositivityTheory.KB.MomentRationality.Cz.Red
theorem _root_.solution {L : Type*} [Field L] [NumberField L] (N : ℕ) (hN : 0 < N) :
    ∃ S : Finset (𝓞 L)ˣ, ∀ u : (𝓞 L)ˣ, ∃ v : (𝓞 L)ˣ, ∃ u0 ∈ S, u = v ^ N * u0 := by
  classical
  let f : Units.torsion L × (Fin (Units.rank L) → Fin N) → (𝓞 L)ˣ :=
    fun p => (p.1 : (𝓞 L)ˣ) * ∏ i, Units.fundSystem L i ^ ((p.2 i : ℕ) : ℤ)
  refine ⟨(Set.finite_range f).toFinset, fun u => ?_⟩
  obtain ⟨⟨ζ, e⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod L u
  have h1 : ∀ i, 0 ≤ e i % N := fun i => Int.emod_nonneg (e i) (by omega)
  have h2 : ∀ i, e i % N < N := fun i => Int.emod_lt_of_pos (e i) (by omega)
  refine ⟨∏ i, Units.fundSystem L i ^ (e i / N), f (ζ, fun i => ⟨(e i % N).toNat, by
    have := h2 i; have := h1 i; omega⟩), by simp, ?_⟩
  have hsplit : ∀ i, Units.fundSystem L i ^ e i =
      (Units.fundSystem L i ^ (e i / N)) ^ N * Units.fundSystem L i ^ (((e i % N).toNat : ℕ) : ℤ) := by
    intro i
    rw [Int.toNat_of_nonneg (h1 i), ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]
    congr 1
    linarith [Int.mul_ediv_add_emod (e i) N]
  rw [hu]
  simp only [f]
  rw [Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_mul_distrib, Finset.prod_pow]
  ac_rfl
end PositivityTheory.KB.MomentRationality.Cz.Red
