-- Prove2me | solution 1 for GlobalTheory.RingCls.finiteIndex_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:02:40.749973+00:00
-- url     : https://prove2.me/submissions/900f1ccd-115e-4180-be86-73ada6a952a2

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Theorems.hex_ac.hex_87.Thm_GlobalTheory_RingCls_red_eq_one
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e8.hex_79.Thm_Formalism_UG_P_glint_finite_residueField
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_Mem_UnitIndex_finiteIndex_unitIdl_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E : Type} [Field E] [NumberField E]
variable {B : Type} [CommGroup B]
namespace GlobalTheory.RingCls
theorem _root_.solution (Q : Finset (HeightOneSpectrum (𝓞 E))) (K : Subgroup (Ideles E))
    (hD : ∀ k, diagUnits E k ∈ K)
    (hU : ∀ a ∈ unitIdl E, (∀ v ∈ Q, Valued.v ((a : AdeleRing (𝓞 E) E).2 v - 1) < 1) → a ∈ K) :
    K.FiniteIndex := by
  have := fun v : Q => Formalism.UG.P.glint_finite_residueField (F := E) v.1
  let ρ := (MonoidHom.pi fun v : Q => red (E := E) v.1).toHomUnits
  have h1 : ρ.ker.FiniteIndex := Subgroup.finiteIndex_ker _
  have h2 : (K.subgroupOf (unitIdl E)).FiniteIndex := by
    refine Subgroup.finiteIndex_of_le (H := ρ.ker) fun a ha => hU a a.2 fun v hv => red_eq_one ?_
    exact congrFun (congrArg Units.val (MonoidHom.mem_ker.1 ha)) ⟨v, hv⟩
  have := GlobalTheory.Mem.UnitIndex.finiteIndex_unitIdl_sup E
  have h3 : (unitIdl E ⊔ K).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := unitIdl E ⊔ (diagUnits E).range)
      (sup_le_sup_left (by rintro _ ⟨k, rfl⟩; exact hD k) _)
  refine ⟨?_⟩
  rw [← Subgroup.relIndex_mul_index (le_sup_right : K ≤ unitIdl E ⊔ K), Subgroup.relIndex_sup_right]
  exact mul_ne_zero h2.1 h3.1
end GlobalTheory.RingCls
