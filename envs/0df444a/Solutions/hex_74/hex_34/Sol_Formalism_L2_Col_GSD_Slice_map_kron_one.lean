-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Slice.map_kron_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:21:23.350837+00:00
-- url     : https://prove2.me/submissions/56b00e9f-6b95-41ab-af70-c4292de252be

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Theorems.hex_9b.hex_c4.Thm_Formalism_L2_Col_T2_kronMap_one
import Theorems.hex_77.hex_8d.Thm_Formalism_L2_Col_GSD_Slice_split_kron
import Theorems.hex_04.hex_04.Thm_Formalism_L2_Col_GSD_Slice_split_mem_intDel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
  {A : Type} [Group A] [MulAction A S.D] [SMulCommClass A S.G S.D]
namespace Formalism.L2.Col.GSD
namespace Slice
theorem _root_.solution [Fintype A] [DecidableEq A] (σ : S.Slice A)
    (hN : ∀ (b : A) (d : S.D), S.Del (b • d) = S.Del d) :
    (T2.piL A (S.restr σ.T).intDel).map ((σ.kron (1 : Matrix A A ℤ)).restrictScalars (𝓞 K)) = S.intDel := by
  ext φ
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [σ.split_mem_intDel hN]
    intro b
    show σ.split (σ.kron 1 F) b ∈ _
    rw [σ.split_kron, T2.kronMap_one]
    exact hF b (Set.mem_univ b)
  · intro hφ
    refine ⟨σ.split φ, fun b _ => (σ.split_mem_intDel hN φ).1 hφ b, ?_⟩
    show σ.kron 1 (σ.split φ) = φ
    unfold Slice.kron
    rw [T2.kronMap_one]
    exact σ.split.symm_apply_apply φ
end Slice
end Formalism.L2.Col.GSD
