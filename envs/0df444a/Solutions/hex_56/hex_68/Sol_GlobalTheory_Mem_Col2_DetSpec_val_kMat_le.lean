-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DetSpec.val_kMat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:57.721479+00:00
-- url     : https://prove2.me/submissions/4e7b3713-d2a1-4990-bdb6-2c1d32913cdc

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Theorems.hex_0e.hex_05.Thm_GlobalTheory_Mem_Col2_DetSpec_adAt_pullV_smul
import Theorems.hex_98.hex_17.Thm_GlobalTheory_Mem_Col2_DetSpec_val_le_of_mem_hatL
import Theorems.hex_e6.hex_02.Thm_GlobalTheory_CharValCompare_single_mem_stdAt
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E]
namespace GlobalTheory.Mem.Col2.DetSpec
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {g : GL (Fin n) (AfE F E)} {f : Sp E n ≃ₗ[E] Sp E n}
    {N : Submodule (𝓞 E) (Sp E n)} (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) (hf : IsFr P N f) (i j : Fin n) :
    Valued.v (kMat P g f i j) ≤ 1 := by
  obtain ⟨s, hs, hx⟩ := (mem_locP _ _ _).1 ((hf _).2 (CharValCompare.single_mem_stdAt P j))
  have h1 : pullV g (s • f (Pi.single j 1)) ∈ Formalism.L2.Herm.hatL (F := F) (stdLat E n) :=
    (hg _).1 (Submodule.subset_span ⟨_, hx, rfl⟩)
  have h2 := val_le_of_mem_hatL P h1 i
  rwa [adAt_pullV_smul, map_mul, valued_algebraMap, CharValCompare.val_of_notMem hs, one_mul] at h2
end GlobalTheory.Mem.Col2.DetSpec
