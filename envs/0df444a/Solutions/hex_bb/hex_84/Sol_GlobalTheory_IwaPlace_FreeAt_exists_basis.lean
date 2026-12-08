-- Prove2me | solution 1 for GlobalTheory.IwaPlace.FreeAt.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:41:16.289093+00:00
-- url     : https://prove2.me/submissions/99614396-9e78-447b-8304-eaeefe515e79

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Theorems.hex_18.hex_dd.Thm_GlobalTheory_IwaPlace_FreeAt_exists_basis_of_dense
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_IwaPlace_FreeAt_idem_mul_int
import Theorems.hex_9c.hex_8b.Thm_GlobalTheory_IwaPlace_FreeAt_idem_mul_inv
import Theorems.hex_d9.hex_ef.Thm_GlobalTheory_IwaPlace_FreeAt_intAt_dense
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_SemiLocalFrame_exists_frame_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace
open GlobalTheory.FinPlLoc
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.FreeAt
variable {D : D7}
namespace GlobalTheory.IwaPlace.FreeAt
theorem _root_.solution : ∀ (D : D7) (n : ℕ) (v : Pl D) (ε : AE D) (Λ : AddSubgroup (Fin n → AE D)), Tame D v → ε * ε = ε → cA D ε = ε → ε ∈ intAt D (· = v) → (∀ a, a ∈ idAt D (· = v) ↔ ε * a = a) → (∀ y ∈ Λ, ∀ i, y i ∈ idAt D (· = v)) → (∀ a ∈ intAt D (· = v), ∀ y ∈ Λ, a • y ∈ Λ) → (∃ m : ℕ, 0 < m ∧ ∀ y : Fin n → AE D, (∀ i, y i ∈ intAt D (· = v)) → (m : AE D) • y ∈ Λ) → (∃ N : ℕ, 0 < N ∧ ∀ y ∈ Λ, ∀ i, (N : AE D) * y i ∈ intAt D (· = v)) → ∃ β β' : Matrix (Fin n) (Fin n) (AE D), (∀ i j, β i j ∈ idAt D (· = v)) ∧ (∀ i j, β' i j ∈ idAt D (· = v)) ∧ β * β' = ε • (1 : Matrix (Fin n) (Fin n) (AE D)) ∧ β' * β = ε • (1 : Matrix (Fin n) (Fin n) (AE D)) ∧ (∀ y : Fin n → AE D, (∀ i, y i ∈ idAt D (· = v)) → (y ∈ Λ ↔ ∀ i, (β' *ᵥ y) i ∈ intAt D (· = v))) := by
  intro D n v ε Λ _ hε _ hεO hI _ hst ⟨m, hm, hmΛ⟩ ⟨N, hN, hNΛ⟩
  have he : ε = idem D (· = v) := by
    rw [← (mem_idAt_iff _ ε).1 hεO.1, mul_comm]
    exact (hI _).1 (idem_mem_idAt _)
  subst he
  obtain ⟨β, β', h1, h2, h3, h4, h5⟩ := exists_basis_of_dense (incA D) (idem D (· = v)) (intRing D (· = v)) n Λ hε
    (fun a ha => (hI a).1 ha.1) (idem_mul_int _) (intAt_dense _)
    (fun L hL hsp => by
      obtain ⟨B, c, hc, hB1, hB2⟩ := GlobalTheory.SemiLocalFrame.exists_frame_denominator D.host.F D.host.E n L
        (Module.Finite.iff_fg.2 hL) hsp v
      refine ⟨B, _, ?_, idem_mul_inv v c hc, hB1, hB2⟩
      rw [map_ne_zero, RingOfIntegers.coe_ne_zero_iff]
      rintro rfl
      exact hc (zero_mem _))
    hst m hm hmΛ N hN hNΛ
  exact ⟨β, β', fun i j => (hI _).2 (h1 i j), fun i j => (hI _).2 (h2 i j), h3, h4,
    fun y hy => h5 y fun i => (hI _).1 (hy i)⟩
end GlobalTheory.IwaPlace.FreeAt
