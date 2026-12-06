-- Prove2me | solution 1 for GlobalTheory.T.exists_lattice_bound_integers
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:25:21.376231+00:00
-- url     : https://prove2.me/submissions/9dbb467d-83ce-473a-b007-19431af70ce5

import Mathlib
import Definitions.hex_d0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegers
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_CompanionTheory_LatCZp_padicInt_mem_sub
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_CompanionTheory_LatOKElem_bdr_eval
import Theorems.hex_35.hex_5e.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_data
import Theorems.hex_c2.hex_fd.Thm_GlobalTheory_CompanionTheory_LatOKElem_fk_xi_pow
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_CompanionTheory_LatOKElem_mem_sub_of_root
import Theorems.hex_02.hex_6e.Thm_GlobalTheory_CompanionTheory_LatOKElem_sub_mem_span
import Theorems.hex_d1.hex_2b.Thm_GlobalTheory_CompanionTheory_LocalIntegers_exists_finset_generators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem ok_mem_sub : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K], ∀ x : OK l K, ∃ c : ℕ, ∀ M k : ℕ, 2 * c ≤ M →
      Lat.pk l k (Lat.kP l K x) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  intro l _ K _ x
  have hx : ‖((x : K) : PadicAlgCl l)‖ ≤ 1 := mem_normInteger.1 x.2
  obtain ⟨E₀, a, v, w, e, c, h0, ha, he, huv⟩ := exists_data l _ hx
  refine ⟨c, fun M k hM => ?_⟩
  refine mem_sub_of_root (fk l k) (xi0 l) l M c k (Fact.out : l.Prime).ne_zero hM (fk_xi_pow l k)
    _ a v w e _ ?_ (sub_mem_span l k _ a ha) he huv
  have h1 : kP l K (x : K) = algClToBdR l ((x : K) : PadicAlgCl l) := rfl
  have h2 : fk l k = (pk l k).comp (wittToBDeRhamPlus (normInteger ℂ_[l]) l) := rfl
  rw [h1, h2, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, bdr_eval, h0,
    map_zero, map_zero]
end GlobalTheory.CompanionTheory.LatOKElem
end
end
section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.integer_mem_lattice_sub_bound : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], ∀ x : OK l K, ∃ c : ℕ, ∀ M k : ℕ, 2 * c ≤ M → Lat.pk l k (Lat.kP l K x) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub | exact GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub | (intros; apply GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub <;> assumption)
end
section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
namespace GlobalTheory.CompanionTheory.LatCOK
theorem exists_uniform_mem_sub : ∀ (l : ℕ) [Fact l.Prime]
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
    ∃ M : ℕ, ∀ (k : ℕ) (a : OK l K),
      Lat.pk l k (Lat.kP l K a) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  intro l _ K _
  classical
  obtain ⟨s, hs⟩ := GlobalTheory.CompanionTheory.LocalIntegers.exists_finset_generators l K
  choose c hc using GlobalTheory.T.integer_mem_lattice_sub_bound l K
  refine ⟨2 * s.sup c, fun k a => ?_⟩
  obtain ⟨d, hd⟩ := hs a
  have h1 : Lat.kP l K a = ∑ i ∈ s, algClToBdR l (algebraMap ℚ_[l] (PadicAlgCl l) (d i : ℚ_[l])) *
      Lat.kP l K i := by
    have h2 : Lat.kP l K a = algClToBdR l (((a : K) : PadicAlgCl l)) := rfl
    rw [h2, hd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    rfl
  rw [h1, map_sum]
  refine Subring.sum_mem _ fun i hi => ?_
  rw [map_mul]
  exact Subring.mul_mem _ (GlobalTheory.CompanionTheory.LatCZp.padicInt_mem_sub l _ k (d i))
    (hc i _ k (Nat.mul_le_mul_left 2 (Finset.le_sup hi)))
end GlobalTheory.CompanionTheory.LatCOK
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], ∃ M : ℕ, ∀ (k : ℕ) (a : OK l K), Lat.pk l k (Lat.kP l K a) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  first | exact @GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub | exact GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub | (intros; apply GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub <;> assumption)
