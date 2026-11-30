-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.local_patching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:28:49.946531+00:00
-- url     : https://prove2.me/submissions/6a05b4a8-11ca-495b-aa7c-138503af1a1d

import Definitions.hex_a4.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_AlgebraMapIntIntAf
import Definitions.hex_5f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PPatchF
import Theorems.hex_5c.hex_f5.Thm_PI_UnitaryGroupMassFormula_UJClassMass_epsT_idem
import Theorems.hex_6c.hex_66.Thm_PI_UnitaryGroupMassFormula_UJClassMass_finE_epsT
import Theorems.hex_75.hex_02.Thm_PI_UnitaryGroupMassFormula_UJClassMass_finE_one_sub_epsT
import Theorems.hex_43.hex_18.Thm_PI_UnitaryGroupMassFormula_UJClassMass_sigR_epsT
import Theorems.hex_76.hex_96.Thm_PI_UnitaryGroupMassFormula_UJClassMass_floc_gmap
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_04.Thm_PI_UnitaryGroupMassFormula_UJClassFin_tmul_mem_Oh
import Theorems.hex_88.hex_30.Thm_PI_UnitaryGroupMassFormula_UJClassMass_crd_int_smul
import Theorems.hex_b5.hex_ff.Thm_PI_UnitaryGroupMassFormula_UJClassMass_equivFun_linOf_symm
import Theorems.hex_a1.hex_78.Thm_PI_UnitaryGroupMassFormula_UJClassMass_evT_int
import Theorems.hex_6a.hex_b6.Thm_PI_UnitaryGroupMassFormula_UJClassMass_flocHat
import Theorems.hex_17.hex_1e.Thm_PI_UnitaryGroupMassFormula_UJClassMass_latHat_split
import Theorems.hex_7c.hex_8f.Thm_PI_UnitaryGroupMassFormula_UJClassMass_linOf_one_symm_apply
import Theorems.hex_f7.hex_df.Thm_PI_UnitaryGroupMassFormula_UJClassMass_patch_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory IsDedekindDomain PI.UnitaryGroupMassFormula.UJClassFin
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem _root_.solution : PatchF := by
  intro F E _ _ _ _ _ _ σ V _ _ _ _ _ M J b L0 hL hsat γ T
  classical
  let ε : AF F ⊗[F] E := epsT E (T : Set (HeightOneSpectrum (𝓞 F)))
  have hε : ε * ε = ε := epsT_idem _
  let e : Bool → AF F ⊗[F] E := fun i => if i then ε else 1 - ε
  have he : ∀ i j, e i * e j = if i = j then e i else 0 := by
    intro i j
    cases i <;> cases j <;> simp only [e, if_true, if_false, Bool.false_eq_true, ↓reduceIte]
    · calc (1 - ε) * (1 - ε) = 1 - ε - (ε - ε * ε) := by ring
        _ = 1 - ε := by rw [hε, sub_self, sub_zero]
    · calc (1 - ε) * ε = ε - ε * ε := by ring
        _ = 0 := by rw [hε, sub_self]
    · calc ε * (1 - ε) = ε - ε * ε := by ring
        _ = 0 := by rw [hε, sub_self]
    · exact hε
  have hs : ∑ i, e i = 1 := by
    rw [Fintype.sum_bool]
    simp only [e, if_true, Bool.false_eq_true, ↓reduceIte]
    abel
  have hσe : ∀ i, PI.UJClassFin.sigR (AF F) σ (e i) = e i := by
    intro i
    cases i <;> simp only [e, if_true, Bool.false_eq_true, ↓reduceIte]
    · rw [map_sub, map_one, sigR_epsT]
    · exact sigR_epsT σ _
  let γB : Bool → GL (Fin M) E := fun i => if i then (γ : GL (Fin M) E) else 1
  have hγB : ∀ i, γB i ∈ PI.UJClassFin.UJ (σ : E →+* E) J := by
    intro i
    cases i
    · exact (PI.UJClassFin.UJ (σ : E →+* E) J).one_mem
    · exact γ.2
  have hf : ∀ i j, finE F E (e i) * finE F E (e j) = if i = j then finE F E (e i) else 0 := by
    intro i j
    rw [← map_mul, he i j]
    split_ifs <;> simp
  have hfe : ∀ i, finE F E (e i) = evT (if i then (T : Set (HeightOneSpectrum (𝓞 F))) else (↑T)ᶜ) ⊗ₜ[F] (1 : E) := by
    intro i
    cases i
    · exact finE_one_sub_epsT _
    · exact finE_epsT _
  have hO : ∀ i, finE F E (e i) ∈ Oh F E := by
    intro i
    rw [hfe i]
    exact tmul_mem_Oh (evT_int _) isIntegral_one
  refine ⟨patchHA σ J e he hs hσe γB hγB, ?_⟩
  ext x
  rw [Set.mem_setOf_eq]
  show (finMat σ J (patchHA σ J e he hs hσe γB hγB)⁻¹).mulVec
      (PI.UnitaryGroupMassFormula.UJClassFin.vinc (F := F) (b.equivFun x)) ∈ latHat F E (crdOf b L0) ↔ _
  rw [patch_mulVec, latHat_split (crdOf b L0) (crd_int_smul b L0) _ hf hO, Bool.forall_bool]
  have hterm : ∀ i, (((γB i)⁻¹ : GL (Fin M) E) : Matrix (Fin M) (Fin M) E).mulVec (b.equivFun x) =
      b.equivFun ((linOf b (γB i)).symm x) := fun i => (equivFun_linOf_symm b (γB i) x).symm
  rw [hterm, hterm, hfe, hfe]
  have e0 : (linOf b (γB false)).symm x = x := linOf_one_symm_apply b x
  rw [e0, flocHat b L0 hL hsat, flocHat b L0 hL hsat]
  have e1 : γB true = (γ : GL (Fin M) E) := rfl
  rw [e1]
  simp only [if_true, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Finset.mem_coe]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun v hv => (floc_gmap v _ L0 x).2 (h1 v hv), h0⟩
  · rintro ⟨h1, h0⟩
    exact ⟨h0, fun v hv => (floc_gmap v _ L0 x).1 (h1 v hv)⟩
end PI.UnitaryGroupMassFormula.UJClassMass
