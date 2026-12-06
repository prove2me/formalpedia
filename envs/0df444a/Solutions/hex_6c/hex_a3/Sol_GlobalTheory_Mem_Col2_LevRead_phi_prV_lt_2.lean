-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.LevRead.phi_prV_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:55.522766+00:00
-- url     : https://prove2.me/submissions/b2745474-9299-4bbf-a0e2-267d2cba78d0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_Mem_Col2_LevRead_valued_natCast
import Theorems.hex_df.hex_93.Thm_GlobalTheory_Mem_Col2_LevRead_phi_mem
import Theorems.hex_a2.hex_95.Thm_GlobalTheory_Mem_Col2_LevRead_phi_lt_of_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE
import Theorems.hex_52.hex_55.Thm_GlobalTheory_Mem_Col2_exists_approx_small
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap
import Theorems.hex_7a.hex_36.Thm_GlobalTheory_Mem_Col2_valued_nat_mul_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
variable {w : HeightOneSpectrum (𝓞 E)}
  (hw : ∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1)
include hφ hw
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {z : AfE F E} (hz : Valued.v (adAt F w z) < 1) : Valued.v (φ (prV (E := E) v z)) < 1 := by
  obtain ⟨y, N, r, hr, hN, e⟩ := exists_approx_small z {w} (γ := 1) one_ne_zero
  have hN' := hN w (Finset.mem_singleton_self w)
  have h1 : w.valuation E y < 1 := by
    rw [← valued_algebraMap, ← adAt_inclE F, ← sub_eq_iff_eq_add.2 e, map_sub]
    exact Valuation.map_sub_lt _ hz (valued_nat_mul_lt hr hN')
  have h2 : Valued.v (N : v.adicCompletion F) < 1 := by
    rw [valued_natCast] at hN'
    have := phi_lt_of_lt φ hw hN'
    rwa [map_natCast (algebraMap (𝓞 E) E), map_natCast (inclE (F := F) (v.adicCompletion F)), map_natCast φ] at this
  have h3 : Valued.v (φ (prV (E := E) v r)) ≤ 1 := phi_mem φ hφ (afsplit_prV_int v r hr)
  have e2 : φ (prV (E := E) v z) = φ (inclE (F := F) (v.adicCompletion F) y) + N * φ (prV (E := E) v r) := by
    rw [e, map_add (prV (E := E) v), map_add φ, afsplit_prV_inclE, map_mul (prV (E := E) v), map_mul φ,
      map_natCast (prV (E := E) v), map_natCast φ]
  rw [e2]
  refine Valuation.map_add_lt _ (phi_lt_of_lt φ hw h1) ?_
  rw [Valuation.map_mul]
  exact (mul_le_of_le_one_right' h3).trans_lt h2
end GlobalTheory.Mem.Col2.LevRead
