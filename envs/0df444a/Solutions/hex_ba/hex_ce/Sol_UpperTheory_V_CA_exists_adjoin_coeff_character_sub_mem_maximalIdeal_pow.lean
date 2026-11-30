-- Prove2me | solution 1 for UpperTheory.V.CA.exists_adjoin_coeff_character_sub_mem_maximalIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:34.669775+00:00
-- url     : https://prove2.me/submissions/40d04cb1-9b04-423b-9daf-a7294528c839

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_59.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_UGenApprox
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_2a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_PairMap
import Definitions.hex_0e.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsAdjoinCoeffCharacterSubMemMaximalIdealPow
import Theorems.hex_6f.hex_16.Thm_UpperTheory_V_CA_d_gext
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_a9.hex_e4.Thm_UpperTheory_V_CA_pair_map
import Theorems.hex_98.hex_d1.Thm_UpperTheory_V_CA_u_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) l] [Algebra ℤ_[l] O] {n : ℕ} (r : Resid F O n) (B : UniversalOrdinaryDeterminantRing r) (N : ℕ) (x : B.B), ∃ y ∈ Algebra.adjoin O ({a | ∃ (i : ℕ) (g : F.G₀), 1 ≤ i ∧ i ≤ n ∧ a = B.u.D.lam i (MonoidAlgebra.single g 1)} ∪ {a | ∃ v i g, a = ((B.u.ψ v i g : B.Bˣ) : B.B)}), x - y ∈ maximalIdeal B.B ^ N := by
  intro l _ F O _ _ _ _ _ _ _ n r B N x
  refine u_gen O B.B _ ?_ N x
  intro R' _ _ _ f f' h
  obtain ⟨p, hp⟩ := pair_map r B.u f
  refine (B.univ R' p).unique hp ⟨?_, fun v i => ?_⟩
  · rw [← hp.1]
    refine d_gext _ _ fun g i h1 h2 => ?_
    have e : ∀ φ : B.B →+* R', (B.u.D.map φ).lam i (MonoidAlgebra.single g 1) =
        φ (B.u.D.lam i (MonoidAlgebra.single g 1)) := fun φ => by
      have := ((d_gmap B.u.D).2.2.1 φ (MonoidAlgebra.single g 1)).2 i
      rwa [MonoidAlgebra.mapRingHom_single, map_one] at this
    rw [e, e]
    exact (h _ (Or.inl ⟨i, g, h1, h2, rfl⟩)).symm
  · rw [← hp.2 v i]
    ext g
    exact (h _ (Or.inr ⟨v, i, g, rfl⟩)).symm
end UpperTheory.V.CA
