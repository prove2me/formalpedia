-- Prove2me | solution 1 for P2M_GlobalTheory_ThKLocSS_opStable_sup__5b8c799734d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:19.968761+00:00
-- url     : https://prove2.me/submissions/9fa3f1a2-5dbe-43da-bb0b-dc200db2477a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThKLocSS
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ThKLocSS
theorem _root_.solution {T : Set (Module.End ℂ V)} {A B : Submodule ℂ V} (hA : OpStable T A) (hB : OpStable T B) :
    OpStable T (A ⊔ B) := by
  intro t ht x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (hA t ht a ha) (hB t ht b hb)
end GlobalTheory.ThKLocSS
