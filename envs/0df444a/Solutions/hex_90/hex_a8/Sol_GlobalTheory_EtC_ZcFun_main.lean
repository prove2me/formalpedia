-- Prove2me | solution 1 for GlobalTheory.EtC.ZcFun.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:27.755824+00:00
-- url     : https://prove2.me/submissions/83d72360-f605-41e5-8b7c-5a3d236eed48

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_29.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorial
import Theorems.hex_ab.hex_1f.Thm_GlobalTheory_EtC_ZcFun_cpull_id
import Theorems.hex_8d.hex_c4.Thm_GlobalTheory_EtC_ZcFun_cpull_comp
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_EtC_ZcFun_cpull_cpush
import Theorems.hex_a4.hex_62.Thm_GlobalTheory_EtC_ZcFun_cpull_homotopy
import Theorems.hex_13.hex_c0.Thm_GlobalTheory_EtC_InjResCmp_cpush_comp
import Theorems.hex_6e.hex_ea.Thm_GlobalTheory_EtC_InjResCmp_cpush_homotopy
import Theorems.hex_0d.hex_10.Thm_GlobalTheory_EtC_InjResCmp_cpush_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ZcFun
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ZcFun
theorem _root_.solution : ∀ (R : Type) [CommRing R] , (∀ (K I : Cx R) (n : ℤ) x, cpull (𝟙 K) I n x = x ∧ cpush K (𝟙 I) n x = x) ∧ (∀ {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (I : Cx R) (n : ℤ) x, cpull (f ≫ g) I n x = cpull f I n (cpull g I n x)) ∧ (∀ (K : Cx R) {I J M : Cx R} (f : I ⟶ J) (g : J ⟶ M) (n : ℤ) x, cpush K (f ≫ g) n x = cpush K g n (cpush K f n x)) ∧ (∀ {K L I J : Cx R} (f : K ⟶ L) (g : I ⟶ J) (n : ℤ) x, cpull f J n (cpush L g n x) = cpush K g n (cpull f I n x)) ∧ (∀ {K L : Cx R} (f g : K ⟶ L), Nonempty (Homotopy f g) → ∀ (I : Cx R) (n : ℤ), cpull f I n = cpull g I n ∧ cpush I f n = cpush I g n) := by
  intro R _
  refine ⟨fun K I n x => ⟨cpull_id K I n x, InjResCmp.cpush_id K I n x⟩, fun f g I n x => cpull_comp f g I n x,
    fun K _ _ _ f g n x => InjResCmp.cpush_comp K f g n x, fun f g n x => cpull_cpush f g n x, ?_⟩
  rintro K L f g ⟨h⟩ I n
  exact ⟨AddMonoidHom.ext fun x => cpull_homotopy h I n x, AddMonoidHom.ext fun x => InjResCmp.cpush_homotopy I h n x⟩
end GlobalTheory.EtC.ZcFun
