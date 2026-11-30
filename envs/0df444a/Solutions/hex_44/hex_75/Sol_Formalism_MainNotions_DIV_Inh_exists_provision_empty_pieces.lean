-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.exists_provision_empty_pieces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:30.666619+00:00
-- url     : https://prove2.me/submissions/145c1934-f4a6-438c-b4be-2da21483a0f3

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Theorems.hex_c3.hex_4b.Thm_Formalism_MainNotions_DIV_Inh_PJ_forces_Mlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (h : OsRingOfIntegers D) :
    ∃ B : WeightFamilies.Prov D, ∀ (P : ModuliIntegralCharts.Prov D) (j : ℕ), IsEmpty (WeightAlgebra.PJ D B P j) := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := h
  refine ⟨provBad D K e, fun P j => ⟨fun X => ?_⟩⟩
  let w : WeightFamilies.Wt D j := WeightAlgebra.wscalar D j 2 ⟨1, rfl⟩
  have hs : Subsingleton ((provBad D K e).Cusp j (WeightAlgebra.wadd w w)) := by
    change Subsingleton ((if (2 + 2 : ℕ) = 2 then ⊤ else ⊥ : Submodule K K) : Type)
    rw [if_neg (by norm_num)]
    infer_instance
  let F : (provBad D K e).Cusp j w :=
    (⟨(1 : K), by rw [if_pos rfl]; trivial⟩ :
      ((if (2 : ℕ) = 2 then ⊤ else ⊥ : Submodule K K) : Type))
  have hF : F ∈ (provBad D K e).Mlat j w := PJ_forces_Mlat X w hs F
  have hF0 : F = 0 := (Submodule.mem_bot (𝓞 (provBad D K e).KO)).1 hF
  have : (1 : K) = 0 := congrArg (fun z : ((if (2 : ℕ) = 2 then ⊤ else ⊥ : Submodule K K) : Type) => (z : K)) hF0
  exact one_ne_zero this
end Formalism.MainNotions.DIV.Inh
