-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_nprime_of_5f5d6d647597
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:31.795499+00:00
-- url     : https://prove2.me/submissions/4f09a309-8843-43b8-b9b8-93f865ae87ff

import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (L : SizeData₂ D) (hs : L.supp = ∅) (hN : ∀ u, L.NuLat u = (D.div.Nu u).L) : DV.NprimeDef D L := by
  intro u
  have hI : DV.Iu D L u = 1 := by
    unfold DV.Iu
    rw [hs, Finset.prod_empty]
  rw [hI, ← hN u]
  apply le_antisymm
  · intro y hy
    exact Submodule.subset_span ⟨1, FractionalIdeal.one_mem_one _, y, hy, (one_smul _ _).symm⟩
  · rw [Submodule.span_le]
    rintro x ⟨a, ha, y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ hy
end Formalism.BasicNotions.Examples₂.NZ
