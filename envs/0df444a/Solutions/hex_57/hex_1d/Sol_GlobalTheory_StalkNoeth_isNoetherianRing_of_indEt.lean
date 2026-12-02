-- Prove2me | solution 1 for GlobalTheory.StalkNoeth.isNoetherianRing_of_indEt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:43:44.90324+00:00
-- url     : https://prove2.me/submissions/508cca9b-7b9a-482e-8f02-30cec35b1526

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsNoetherianRingOfDirectedPureUnionStatement
import Definitions.hex_a7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtaleStatement
import Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
import Theorems.hex_91.hex_71.Thm_GlobalTheory_StalkNoeth_noeth_of_directed_subrings
import Theorems.hex_c8.hex_4b.Thm_GlobalTheory_StalkNoeth_stageHom_algebraMap
import Theorems.hex_56.hex_ea.Thm_GlobalTheory_StalkNoeth_stage_props
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_StalkNoeth_stage_le
import Theorems.hex_d6.hex_92.Thm_GlobalTheory_IndEtaleLocal_exists_etale_factor
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC IsLocalRing
open GlobalTheory GlobalTheory.StalkNoeth
namespace GlobalTheory.StalkNoeth
theorem _root_.solution : ∀ (A O : Type) [CommRing A] [IsNoetherianRing A] [CommRing O] [IsLocalRing O]
    [Algebra A O], IndEt A O → IsNoetherianRing O := by
  intro A O _ _ _ _ _ hO
  let ι := {T : Subring O // ∃ (W : Type) (_ : CommRing W) (_ : Algebra A W) (_ : Algebra.Etale A W) (v : W →ₐ[A] O),
    T = (stageHom v).range}
  have fac : ∀ (Z : Type) [CommRing Z] [Algebra A Z] [Algebra.FinitePresentation A Z] (g : Z →ₐ[A] O),
      ∃ (W : Type) (_ : CommRing W) (_ : Algebra A W) (_ : Algebra.Etale A W) (u : Z →ₐ[A] W) (v : W →ₐ[A] O),
        v.comp u = g := fun Z _ _ _ g => GlobalTheory.IndEtaleLocal.exists_etale_factor hO g
  have mem : ∀ x : O, ∃ T : ι, x ∈ T.1 := by
    intro x
    obtain ⟨W, _, _, _, u, v, huv⟩ := fac (Polynomial A) (Polynomial.aeval x)
    refine ⟨⟨_, W, inferInstance, inferInstance, inferInstance, v, rfl⟩, algebraMap W _ (u Polynomial.X), ?_⟩
    rw [stageHom_algebraMap]
    have := DFunLike.congr_fun huv Polynomial.X
    simpa using this
  haveI : Nonempty ι := ⟨(mem 0).choose⟩
  haveI : IsDirected ι (· ≤ ·) := by
    refine ⟨fun T1 T2 => ?_⟩
    obtain ⟨T1, W1, _, _, _, v1, rfl⟩ := T1
    obtain ⟨T2, W2, _, _, _, v2, rfl⟩ := T2
    haveI : Algebra.FinitePresentation A (TensorProduct A W1 W2) := Algebra.FinitePresentation.trans A W1 _
    obtain ⟨W3, _, _, _, u, v3, huv⟩ := fac (TensorProduct A W1 W2) (Algebra.TensorProduct.productMap v1 v2)
    refine ⟨⟨_, W3, inferInstance, inferInstance, inferInstance, v3, rfl⟩, ?_, ?_⟩
    · exact stage_le v1 v3 (u.comp Algebra.TensorProduct.includeLeft) (by
        rw [← AlgHom.comp_assoc, huv]; exact Algebra.TensorProduct.productMap_left v1 v2)
    · exact stage_le v2 v3 (u.comp Algebra.TensorProduct.includeRight) (by
        rw [← AlgHom.comp_assoc, huv]; exact Algebra.TensorProduct.productMap_right v1 v2)
  refine noeth_of_directed_subrings O ι (fun T => T.1) (fun _ _ h => h) mem ?_ ?_ ?_
  · rintro ⟨T, W, _, _, _, v, rfl⟩
    haveI : IsNoetherianRing W := Algebra.FiniteType.isNoetherianRing A W
    haveI : IsNoetherianRing (Localization.AtPrime ((maximalIdeal O).comap (v : W →+* O))) :=
      IsLocalization.isNoetherianRing ((maximalIdeal O).comap (v : W →+* O)).primeCompl _ inferInstance
    exact isNoetherianRing_range (stageHom v)
  · rintro ⟨T, W, _, _, _, v, rfl⟩
    obtain ⟨-, hmax⟩ := stage_props hO v
    refine le_antisymm Ideal.map_comap_le ?_
    conv_lhs => rw [← hmax]
    rw [Ideal.map_le_iff_le_comap]
    intro l hl
    have h1 : stageHom v l ∈ maximalIdeal O := hmax.le (Ideal.mem_map_of_mem _ hl)
    have h2 : (⟨stageHom v l, l, rfl⟩ : (stageHom v).range) ∈ (maximalIdeal O).comap (stageHom v).range.subtype := h1
    exact Ideal.mem_map_of_mem _ h2
  · rintro ⟨T, W, _, _, _, v, rfl⟩ J
    obtain ⟨hc, -⟩ := stage_props hO v
    refine le_antisymm ?_ Ideal.le_comap_map
    intro x hx
    obtain ⟨y, rfl⟩ := (stageHom v).rangeRestrict_surjective x
    have hJ : J = (J.comap (stageHom v).rangeRestrict).map (stageHom v).rangeRestrict :=
      (Ideal.map_comap_of_surjective _ (stageHom v).rangeRestrict_surjective J).symm
    have h2 : stageHom v y ∈ (J.comap (stageHom v).rangeRestrict).map (stageHom v) := by
      rw [hJ, Ideal.map_map] at hx
      exact hx
    have h3 := (hc (J.comap (stageHom v).rangeRestrict)).le h2
    exact h3
end GlobalTheory.StalkNoeth
