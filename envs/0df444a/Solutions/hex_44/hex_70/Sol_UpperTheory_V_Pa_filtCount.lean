-- Prove2me | solution 1 for UpperTheory.V.Pa.filtCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:27:14.344834+00:00
-- url     : https://prove2.me/submissions/a0ec4670-1a6b-46a4-9660-1ab1f64ede4a

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FiltCount
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LocGL_HasSupport_of_equiv
import Theorems.hex_95.hex_82.Thm_GlobalTheory_LocGL_InertEquiv_of_equiv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_LocGL_IsCosocle_of_equiv
import Theorems.hex_89.hex_2f.Thm_GlobalTheory_LocGL_IsLSeg_of_equiv
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_LocGL_IsL_of_equiv
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_LocGL_IsSocle_of_equiv
import Theorems.hex_6f.hex_46.Thm_GlobalTheory_LocGL_IsZSeg_of_equiv
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_LocGL_IsZ_of_equiv
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
import Theorems.hex_81.hex_7b.Thm_GlobalTheory_Published_TameSymbol_of_equiv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_67.Thm_GlobalTheory_SmGL_HasFiniteLength_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_bf.hex_24.Thm_GlobalTheory_WeilDeligne_IsPurePair_of_equiv
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (Z Y : Type) [AddCommGroup Z] [AddCommGroup Y] (r : ℕ) (f : Fin r → Z →+ Y) (P : Fin r → Set Y), (∀ z, (∀ i, f i z = 0) → z = 0) → (∀ i, (P i).Finite) → (∀ i z, (∀ j, j < i → f j z = 0) → f i z ∈ P i) → Finite Z ∧ Nat.card Z ≤ ∏ i, (P i).ncard := by
  intro Z Y _ _ r
  induction r generalizing Z with
  | zero =>
    intro f P hinj _ _
    have hsub : Subsingleton Z := ⟨fun a b => by
      rw [hinj a (fun i => i.elim0), hinj b (fun i => i.elim0)]⟩
    refine ⟨inferInstance, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact Finite.card_le_one_iff_subsingleton.2 hsub
  | succ r ih =>
    intro f P hinj hP hfilt
    obtain ⟨hKfin, hKcard⟩ := ih (f 0).ker (fun i => (f i.succ).comp (f 0).ker.subtype)
      (fun i => P i.succ)
      (by
        intro z hz
        have h0 : f 0 z.1 = 0 := AddMonoidHom.mem_ker.1 z.2
        apply Subtype.ext
        apply hinj
        intro i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact hz j)
      (fun i => hP i.succ)
      (by
        intro i z hz
        apply hfilt i.succ z.1
        intro j hj
        cases j using Fin.cases with
        | zero => exact AddMonoidHom.mem_ker.1 z.2
        | succ j' => exact hz j' (Fin.succ_lt_succ_iff.1 hj))
    have hrange : ((f 0).range : Set Y) ⊆ P 0 := by
      rintro _ ⟨z, rfl⟩
      exact hfilt 0 z (fun j hj => absurd hj (Fin.not_lt_zero j))
    haveI : Finite (f 0).range := ((hP 0).subset hrange).to_subtype
    have e := QuotientAddGroup.quotientKerEquivRange (f 0)
    haveI : Finite (Z ⧸ (f 0).ker) := Finite.of_equiv _ e.toEquiv.symm
    haveI : Finite Z := Finite.of_addSubgroup_quotient (f 0).ker
    refine ⟨inferInstance, ?_⟩
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (f 0).ker, Nat.card_congr e.toEquiv,
      Fin.prod_univ_succ]
    refine Nat.mul_le_mul ?_ hKcard
    calc Nat.card (f 0).range = ((f 0).range : Set Y).ncard := Nat.card_coe_set_eq _
      _ ≤ (P 0).ncard := Set.ncard_le_ncard hrange (hP 0)
end UpperTheory.V.Pa
