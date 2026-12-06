-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Model.exists_levOf_empty
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:40:40.298983+00:00
-- url     : https://prove2.me/submissions/eb4ac62a-fd91-4d2b-9106-0cd0566196a9

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Theorems.hex_ec.hex_63.Thm_Formalism_L2_Host_isPsi_one
import Theorems.hex_91.hex_a8.Thm_GlobalTheory_LevelChoices_exists_levCh
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty
import Theorems.hex_71.hex_c9.Thm_GlobalTheory_Mem_R3_Model_exists_levOf_of
import Theorems.hex_28.hex_8f.Thm_GlobalTheory_Mem_R3_Model_ixOf_empty
import Theorems.hex_5e.hex_b3.Thm_GlobalTheory_Mem_R3_ixOf_injective
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
variable (σ)
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
attribute [local instance] ColIn.finι
namespace ColIn
variable {B : Base} {X : PreX B.toPre} (I : ColIn B X)
variable {I}
end ColIn
end GlobalTheory.Mem.Col2
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px)
theorem solution (h : I.Ok) : ∃ L, LevOf X I ∅ L := by
  have hx : ∀ t : TupU I ∅, I.xi (ixOf I ∅ t) = 1 := fun t => by rw [ixOf_empty, h.trueColumnChoices_heckeChar_reference_eq_one]
  have hQ : ∀ t : TupU I ∅, I.Q (ixOf I ∅ t) = ∅ := fun t => by rw [ixOf_empty, I.twistPrimes_reference_tuple_eq_empty]
  have hn : ∀ (t : TupU I ∅) (P : Pl X.toD7.host.E), P ∉ I.Q (ixOf I ∅ t) := fun t P => by
    rw [hQ]; exact Finset.notMem_empty _
  obtain ⟨L, h1, h2, h3, -, h4⟩ := GlobalTheory.LevelChoices.exists_levCh X.toD7 (Top.Fr.at X I.C) (TupU I ∅)
    (mu0F (X := X.B.fields) (tuOf I ∅)) (fun t => I.xi (ixOf I ∅ t)) (fun t => I.Q (ixOf I ∅ t))
    (h.xi_inj.comp (ixOf_injective I ∅)) (hx _)
    (fun t => ⟨1, one_pos, by rw [hx]; exact one_pow 1⟩)
    (fun t => by rw [hx]; exact (Formalism.L2.Host.isPsi_one (H := X.toD7.host) 2).triv)
    (fun t => by rw [hx]; exact fun _ _ _ _ => rfl)
    (fun t P hP => absurd hP (hn t P)) (fun t P hP => absurd hP (hn t P))
    (fun _ _ => ⟨I.C.P.pb 0, fun t P hP => absurd hP (hn t P)⟩)
    (fun t P => by
      rw [hx]
      exact iff_of_false (fun h => h fun _ _ => rfl) (by
        rintro (e | ⟨P', e, -⟩)
        exacts [hn t _ e, hn t _ e]))
  exact exists_levOf_of X I h ∅ L h1 h2 h3 h4
