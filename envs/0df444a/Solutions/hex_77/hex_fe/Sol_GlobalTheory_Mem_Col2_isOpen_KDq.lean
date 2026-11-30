-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.isOpen_KDq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:13:37.650061+00:00
-- url     : https://prove2.me/submissions/e77b0aba-b4cd-4093-a49f-2fd822f52c52

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Theorems.hex_30.hex_d7.Thm_GlobalTheory_Mem_UnitOpen_unit_open_and_congr_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : IsOpen (KDq H SQ : Set (Ideles H.E)) := by
  have ho := (GlobalTheory.Mem.UnitOpen.unit_open_and_congr_open H.E).2 (finite_level H SQ).toFinset 1
  have hlt : WithZero.exp (-((1 : ℕ) : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ho.mem_nhds ⟨one_mem _, fun v _ => ?_⟩) ?_)
  · show Valued.v ((1 : v.adicCompletion H.E) - 1) ≤ _
    rw [sub_self, map_zero]
    exact zero_le
  · intro a ha
    refine mem_KDq_of_congQ H SQ ⟨ha.1, fun k v hv => (ha.2 v ?_).trans_lt hlt, fun v hv => (ha.2 v ?_).trans_lt hlt⟩
    · exact (Set.Finite.mem_toFinset _).2 (Or.inl ⟨k, hv⟩)
    · exact (Set.Finite.mem_toFinset _).2 (Or.inr hv)
end GlobalTheory.Mem.Col2
