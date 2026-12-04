-- Prove2me | solution 1 for GlobalTheory.CartanFinite.exists_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:54.670615+00:00
-- url     : https://prove2.me/submissions/6b57aea8-a149-4ff5-af9a-8cf7d7be556a

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCartanSystem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CartanFinite
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace GlobalTheory.CartanFinite
theorem _root_.solution {H ι : Type} [Group H] [Finite ι] {P : Subgroup H → Prop} (R : Subgroup H → ι → Prop)
    (h1 : ∀ T, P T → ∃ i, R T i)
    (h2 : ∀ T T' i, R T i → R T' i → ∃ x, T.map (MulAut.conj x).toMonoidHom = T') :
    ∃ 𝒯 : Finset (Subgroup H), (∀ T ∈ 𝒯, P T) ∧
      ∀ T, P T → ∃! T', T' ∈ 𝒯 ∧ ∃ x, T.map (MulAut.conj x).toMonoidHom = T' := by
  classical
  have hm : ∀ (T : Subgroup H) x y, (T.map (MulAut.conj x).toMonoidHom).map (MulAut.conj y).toMonoidHom =
      T.map (MulAut.conj (y * x)).toMonoidHom := fun T x y => by
    rw [Subgroup.map_map, map_mul]; rfl
  have h0 : ∀ T : Subgroup H, T.map (MulAut.conj (1 : H)).toMonoidHom = T := fun T => by
    rw [map_one]; exact T.map_id
  let S : Setoid {T // P T} := ⟨fun T T' => ∃ x, T.1.map (MulAut.conj x).toMonoidHom = T'.1,
    fun T => ⟨1, h0 _⟩, fun ⟨x, hx⟩ => ⟨x⁻¹, by rw [← hx, hm, inv_mul_cancel, h0]⟩,
    fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨y * x, by rw [← hm, hx, hy]⟩⟩
  choose f hf using h1
  have : Finite (Quotient S) := Finite.of_injective (fun q : Quotient S => f q.out.1 q.out.2) fun q q' e =>
    Quotient.out_equiv_out.1 (h2 _ _ _ (hf q.out.1 q.out.2)
      ((congrArg (R q'.out.1) e).mpr (hf q'.out.1 q'.out.2)))
  have := Fintype.ofFinite (Quotient S)
  refine ⟨Finset.univ.image fun q : Quotient S => q.out.1, fun T hT => ?_, fun T hT =>
    ⟨(Quotient.mk S ⟨T, hT⟩).out.1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      S.symm (Quotient.mk_out (s := S) ⟨T, hT⟩)⟩, ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT
    exact q.out.2
  · rintro T' ⟨hT', hx⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT'
    rw [Quotient.sound (s := S) (a := ⟨T, hT⟩) (b := q.out) hx, q.out_eq]
end GlobalTheory.CartanFinite
