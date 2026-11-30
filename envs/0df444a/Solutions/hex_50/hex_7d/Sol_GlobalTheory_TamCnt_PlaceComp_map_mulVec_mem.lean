-- Prove2me | solution 1 for GlobalTheory.TamCnt.PlaceComp.map_mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:41:47.453551+00:00
-- url     : https://prove2.me/submissions/72979aab-94aa-4c2f-b58b-99b773b7dec6

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_2d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHomMapsCongruenceSubgroup
import Theorems.hex_15.hex_17.Thm_GlobalTheory_TamCnt_PlaceComp_piV_mem_compLat
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_TamCnt_PlaceComp_sTen_mem_latHat
import Theorems.hex_ab.hex_cf.Thm_GlobalTheory_TamCnt_PlaceComp_map_mulVec_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.PlaceComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}
namespace GlobalTheory.TamCnt.PlaceComp
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (L L' : Set (Fin M → E))
    (m : Matrix (Fin M) (Fin M) (Af F ⊗[F] E)) (hm : ∀ z ∈ latHat F E L, m *ᵥ z ∈ latHat F E L')
    {y : Fin M → Fv F v ⊗[F] E} (hy : y ∈ compLat v L) : m.map (piV v) *ᵥ y ∈ compLat v L' := by
  rw [map_mulVec_eq]
  exact piV_mem_compLat v L' (hm _ (sTen_mem_latHat v L hy))
end GlobalTheory.TamCnt.PlaceComp
