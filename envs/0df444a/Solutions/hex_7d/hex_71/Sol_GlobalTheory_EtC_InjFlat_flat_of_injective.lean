-- Prove2me | solution 1 for GlobalTheory.EtC.InjFlat.flat_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:36:32.270017+00:00
-- url     : https://prove2.me/submissions/14c2421d-cb77-43d2-a760-ee195589f091

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf
import Theorems.hex_13.hex_05.Thm_GlobalTheory_EtC_InjFlat_sec_injective
import Theorems.hex_74.hex_1b.Thm_GlobalTheory_EtC_InjFlat_div_of_injective
import Theorems.hex_3c.hex_d6.Thm_GlobalTheory_ZModFlat_flat_of_divisibility


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjFlat
namespace GlobalTheory.EtC.InjFlat
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (M : Shv (ZMod q)) [Injective M],
    (∀ U : Scheme.{0}, Module.Flat (ULift.{1} (ZMod q)) (Sec M U)) ∧ FlatS M := by
  intro q _ M _
  have hflat : ∀ U : Scheme.{0}, Module.Flat (ULift.{1} (ZMod q)) (Sec M U) := fun U => by
    have := sec_injective (ZMod q) M U
    exact GlobalTheory.ZModFlat.flat_of_divisibility q (Sec M U) (div_of_injective q (M.obj.obj (op U)))
  refine ⟨hflat, M.obj, 𝟙 _, ?_, ?_, fun U _ => hflat U⟩
  · intro U y
    exact ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => ⟨(M.obj.map g.op).hom y, rfl⟩⟩
  · intro U x hx
    have hx0 : x = 0 := hx
    exact ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => by beta_reduce; rw [hx0, map_zero]⟩
end GlobalTheory.EtC.InjFlat
