-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.unipB_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:01.711629+00:00
-- url     : https://prove2.me/submissions/c3a08ca9-c44c-48f4-9cc0-c2255679d551

import Mathlib
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local notation "NK₁[" k ", " m "]" =>
  ((unipB k (Fin m) : Set (GL (Fin m) k)) * (KOne k (Fin m) : Set (GL (Fin m) k)))
variable {m : ℕ}
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {x : GL (Fin m) R} (hx : Matrix.GeneralLinearGroup.map f x ∈ unipB S (Fin m)) : x ∈ unipB R (Fin m) := by
  rw [mem_unipB] at hx ⊢
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have h0 : f ((x : Matrix (Fin m) (Fin m) R) a b) = 0 := hx.1 a b hab
    exact (map_eq_zero_iff f hf).1 h0
  · have h1 : f ((x : Matrix (Fin m) (Fin m) R) a a) = f 1 := by rw [map_one]; exact hx.2 a
    exact hf h1
end DiscreteGroups.sglob.DzRed
