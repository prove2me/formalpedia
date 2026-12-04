-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.phi_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:22:01.043281+00:00
-- url     : https://prove2.me/submissions/2ca03c6b-4ed8-4be3-80fb-1eb428b4f08a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ZH_RatModel_val_of_notMem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
include hw
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {y : E} (hy : w.valuation E y < 1) : Valued.v (φ (inclE (F := F) (v.adicCompletion F) y)) < 1 := by
  obtain ⟨r, d, e⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w y hy.le
  have hd : Valued.v (φ (inclE (F := F) (v.adicCompletion F) ((d : 𝓞 E) : E))) = 1 :=
    le_antisymm (phi_int φ _) (not_lt.1 fun h => d.2 ((hw _).2 h))
  have hr : r ∈ w.asIdeal := by
    refine (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) w r).1 ?_
    show w.valuation E (algebraMap (𝓞 E) E r) < 1
    rw [← e, map_mul, CharValCompare.val_of_notMem d.2, mul_one]
    exact hy
  have := (hw r).1 hr
  rwa [show (r : E) = y * ((d : 𝓞 E) : E) from e.symm, map_mul, map_mul, map_mul, hd, mul_one] at this
end GlobalTheory.Mem.Col2.LevRead
