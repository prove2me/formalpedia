-- Prove2me | solution 1 for GlobalTheory.PDiv.exists_compatible_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:10:58.226249+00:00
-- url     : https://prove2.me/submissions/b9ecf9b1-9ebe-4113-80fd-290388d9f756

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_94.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatiblePDivGroupLevelCoordinates
import Theorems.hex_f5.hex_5d.Thm_GlobalTheory_PDiv_exists_compatible_dUnit_eq
import Theorems.hex_37.hex_d4.Thm_GlobalTheory_PDiv_omega_finite_projective
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PDivGroup
open scoped TensorProduct
open GlobalTheory GlobalTheory.PDiv
namespace GlobalTheory.PDiv
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] (hv : v.Integers O) (G : PDivGroup p O) :
    ∃ (d : ℕ) (x : ∀ n, Fin d → G.A n), (∀ n i, Coalgebra.counit (R := O) (x n i) = 0) ∧
      (∀ n i, G.res n (x (n + 1) i) = x n i) ∧
      (∀ n, Submodule.span O (Set.range fun i => PDiv.dUnit O (x n i)) = ⊤) ∧
      ∀ n, ∃ l : Fin d → (PDiv.Cot O (G.A n) →ₗ[O] O ⧸ Ideal.span {(p : O) ^ n}),
        ∀ i j, l i (PDiv.dUnit O (x n j)) = if i = j then 1 else 0 := by
  have : ValuationRing O := ValuationRing.of_integers v hv
  obtain ⟨h1, h2⟩ := omega_finite_projective p C v O hv G
  have : Module.Free O G.omega := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis O G.omega
  choose x hx0 hx1 hx2 using fun i => exists_compatible_dUnit_eq G (b i)
  refine ⟨_, fun n i => x i n, fun n i => hx0 i n, fun n i => hx1 i n, fun n => ?_, fun n => ?_⟩
  · have : (fun i => dUnit O (x i n)) = G.omegaLevel n ∘ b := funext fun i => hx2 i n
    rw [this, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.2 (G.omegaLevel_surjective n)]
  · have hker : ∀ i, LinearMap.ker (G.omegaLevel n) ≤
        LinearMap.ker ((Ideal.span {(p : O) ^ n}).mkQ ∘ₗ b.coord i) := fun i w hw => by
      obtain ⟨u, rfl⟩ := (G.omega_val_eq_zero_iff n w).1 hw
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    refine ⟨fun i => ((LinearMap.ker (G.omegaLevel n)).liftQ _ (hker i)) ∘ₗ
      ((G.omegaLevel n).quotKerEquivOfSurjective (G.omegaLevel_surjective n)).symm.toLinearMap, fun i j => ?_⟩
    have h : ((G.omegaLevel n).quotKerEquivOfSurjective (G.omegaLevel_surjective n)).symm (dUnit O (x j n)) =
        Submodule.Quotient.mk (b j) := by
      rw [LinearEquiv.symm_apply_eq, hx2]
      rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply, LinearMap.comp_apply,
      Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij.symm]; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij), map_zero]
end GlobalTheory.PDiv
