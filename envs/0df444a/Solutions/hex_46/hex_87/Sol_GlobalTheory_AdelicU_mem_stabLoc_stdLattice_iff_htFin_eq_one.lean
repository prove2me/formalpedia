-- Prove2me | solution 1 for GlobalTheory.AdelicU.mem_stabLoc_stdLattice_iff_htFin_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:27.674512+00:00
-- url     : https://prove2.me/submissions/c2ed1284-d690-46f4-aa64-d8b0d01dfc57

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Theorems.hex_43.hex_40.Thm_GlobalTheory_AdelicU_normFin_le_one_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_AdelicU_isLatticeFrame_one
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_AdelicU_mem_stabLoc
import Theorems.hex_ee.hex_2a.Thm_GlobalTheory_AdelicU_normFin_conj_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicU
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {v : HeightOneSpectrum (𝓞 F)} {g : GLoc σ J v} :
    g ∈ stabLoc σ J (stdLattice E n) v ↔ htFin F v (matHom _ σ J g) = 1 := by
  rw [htFin, htOf_eq_one]
  constructor
  · intro hg
    have h1 := normFin_conj_le_one isLatticeFrame_one hg
    have h2 := normFin_conj_le_one isLatticeFrame_one (inv_mem hg)
    rw [map_one, inv_one, one_mul, mul_one] at h1 h2
    rw [map_inv] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have key : ∀ (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)), normFin F v M ≤ 1 → ∀ y,
        y ∈ latLoc F (stdLattice E n) v → M *ᵥ y ∈ latLoc F (stdLattice E n) v := fun M hM y hy =>
      mem_latLoc_stdLattice.2 fun i => by
        change ∑ j, M i j * y j ∈ _
        exact sum_mem fun j _ => mul_mem (normFin_le_one_iff.1 hM i j) (mem_latLoc_stdLattice.1 hy j)
    refine mem_stabLoc.2 fun y => ⟨key _ h1 y, fun hy => ?_⟩
    have := key _ h2 _ hy
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
end GlobalTheory.AdelicU
