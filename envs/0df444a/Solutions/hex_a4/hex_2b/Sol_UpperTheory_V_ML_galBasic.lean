-- Prove2me | solution 1 for UpperTheory.V.ML.galBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:19.47412+00:00
-- url     : https://prove2.me/submissions/e50ce829-0e28-41ce-8e9a-6c4c82e5b8aa

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GalBasic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
import Theorems.hex_f2.hex_6a.Thm_UpperTheory_V_Chr_cls_spec
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
private theorem lifts_cls {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] (b : (ZMod N)ˣ)
    (g : G ℚ Ω) : Lifts N b g ↔ Chr.cls ℚ Ω N g = b := by
  constructor
  · intro h
    exact (Chr.clsFacts ℚ Ω N).2.2.1 g b h
  · rintro rfl x hx
    exact Chr.cls_spec N g x hx
private theorem fix_cls {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] :
    fixMu ℚ Ω N = (Chr.cls ℚ Ω N).ker := by
  have hmod : ∀ x : Ω, x ^ N = 1 → ∀ k : ℕ, x ^ (k % N) = x ^ k := by
    intro x hx k
    conv_rhs => rw [← Nat.mod_add_div k N]
    rw [pow_add, pow_mul, hx, one_pow, mul_one]
  ext g
  rw [MonoidHom.mem_ker, ← lifts_cls N 1 g]
  constructor
  · intro h
    have h' : ∀ x : Ω, x ^ N = 1 → g x = x := h
    show ∀ x : Ω, x ^ N = 1 → g x = x ^ ((1 : (ZMod N)ˣ) : ZMod N).val
    intro x hx
    rw [h' x hx, Units.val_one, ZMod.val_one_eq_one_mod, hmod x hx, pow_one]
  · intro h
    have h' : ∀ x : Ω, x ^ N = 1 → g x = x ^ ((1 : (ZMod N)ˣ) : ZMod N).val := h
    show ∀ x : Ω, x ^ N = 1 → g x = x
    intro x hx
    rw [h' x hx, Units.val_one, ZMod.val_one_eq_one_mod, hmod x hx, pow_one]
private theorem cls_onto {Ω : Type} [Field Ω] [inst : Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ) [NeZero N] :
    Function.Surjective (Chr.cls ℚ Ω N) := by
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap ℚ Ω).injective).mp inferInstance
  convert (Chr.clsOnto Ω N).1
  all_goals first
    | exact Subsingleton.elim (α := Algebra ℚ Ω) _ _
    | (convert ‹IsAlgClosure ℚ Ω›; exact Subsingleton.elim (α := Algebra ℚ Ω) _ _)
private theorem act_eq {Ω : Type} [Field Ω] [Algebra ℚ Ω] {N : ℕ} {x : Ω} (hx : ∀ g ∈ fixMu ℚ Ω N, g x = x)
    {g h : G ℚ Ω} (e : g⁻¹ * h ∈ fixMu ℚ Ω N) : g x = h x := by
  calc g x = g ((g⁻¹ * h) x) := by rw [hx _ e]
    _ = h x := by simp [AlgEquiv.mul_apply]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory.V.ML
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (N : ℕ), N ≠ 0 →
    (fixMu ℚ Ω N).Normal ∧ IsOpen (fixMu ℚ Ω N : Set (G ℚ Ω)) ∧ (∀ g h : G ℚ Ω, g * h * g⁻¹ * h⁻¹ ∈ fixMu ℚ Ω N) ∧
    (∀ b : (ZMod N)ˣ, ∃ g : G ℚ Ω, Lifts N b g) ∧ (∀ g : G ℚ Ω, ∃ b : (ZMod N)ˣ, Lifts N b g) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ g h : G ℚ Ω, g (h x) = h (g x)) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ h : G ℚ Ω, ∀ g ∈ fixMu ℚ Ω N, g (h x) = h x) ∧
    (∀ (x : Ω), (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ (k : ℕ) (g h : G ℚ Ω), Pows N k g → Pows N k h → g x = h x) ∧
    (∀ (M : ℕ), M ∣ N → fixMu ℚ Ω N ≤ fixMu ℚ Ω M) ∧
    ∀ (b c : (ZMod N)ˣ) (g h : G ℚ Ω), Lifts N b g → Lifts N c h → Lifts N (b * c) (g * h) ∧ Lifts N b⁻¹ g⁻¹ ∧ (b = c ↔ g⁻¹ * h ∈ fixMu ℚ Ω N) := by
  intro Ω _ _ _ N hN
  haveI : NeZero N := ⟨hN⟩
  have hnorm : (fixMu ℚ Ω N).Normal := by
    rw [fix_cls]
    infer_instance
  have hopen : IsOpen (fixMu ℚ Ω N : Set (G ℚ Ω)) := by
    rw [fix_cls]
    exact (Chr.clsFacts ℚ Ω N).1
  have hcomm : ∀ g h : G ℚ Ω, g * h * g⁻¹ * h⁻¹ ∈ fixMu ℚ Ω N := by
    intro g h
    rw [fix_cls, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (Chr.cls ℚ Ω N g) (Chr.cls ℚ Ω N h), mul_inv_cancel_right, mul_inv_cancel]
  have h4 : ∀ b : (ZMod N)ˣ, ∃ g : G ℚ Ω, Lifts N b g := by
    intro b
    obtain ⟨g, hg⟩ := cls_onto (Ω := Ω) N b
    exact ⟨g, (lifts_cls N b g).2 hg⟩
  have h5 : ∀ g : G ℚ Ω, ∃ b : (ZMod N)ˣ, Lifts N b g := fun g => ⟨_, (lifts_cls N _ g).2 rfl⟩
  have h6 : ∀ x : Ω, (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ g h : G ℚ Ω, g (h x) = h (g x) := by
    intro x hx g h
    have e : (h * g)⁻¹ * (g * h) ∈ fixMu ℚ Ω N := by
      have := hcomm g⁻¹ h⁻¹
      rwa [inv_inv, inv_inv, mul_assoc (g⁻¹ * h⁻¹), ← mul_inv_rev] at this
    have := act_eq hx e
    simpa [AlgEquiv.mul_apply] using this.symm
  have h7 : ∀ x : Ω, (∀ g ∈ fixMu ℚ Ω N, g x = x) → ∀ h : G ℚ Ω, ∀ g ∈ fixMu ℚ Ω N, g (h x) = h x := by
    intro x hx h g hg
    have e : (g * h)⁻¹ * h ∈ fixMu ℚ Ω N := by
      have := hnorm.conj_mem g⁻¹ (inv_mem hg) h⁻¹
      rwa [inv_inv, ← mul_inv_rev] at this
    simpa [AlgEquiv.mul_apply] using act_eq hx e
  have h8 : ∀ x : Ω, (∀ g ∈ fixMu ℚ Ω N, g x = x) →
      ∀ (k : ℕ) (g h : G ℚ Ω), Pows N k g → Pows N k h → g x = h x := by
    intro x hx k g h hg hh
    apply act_eq hx
    show ∀ ζ : Ω, ζ ^ N = 1 → (g⁻¹ * h) ζ = ζ
    intro ζ hζ
    rw [AlgEquiv.mul_apply, hh ζ hζ, ← hg ζ hζ]
    simp
  have h9 : ∀ M : ℕ, M ∣ N → fixMu ℚ Ω N ≤ fixMu ℚ Ω M := by
    intro M hM g hg
    have hg' : ∀ ζ : Ω, ζ ^ N = 1 → g ζ = ζ := hg
    show ∀ ζ : Ω, ζ ^ M = 1 → g ζ = ζ
    intro ζ hζ
    obtain ⟨j, hj⟩ := hM
    exact hg' ζ (by rw [hj, pow_mul, hζ, one_pow])
  have h10 : ∀ (b c : (ZMod N)ˣ) (g h : G ℚ Ω), Lifts N b g → Lifts N c h →
      Lifts N (b * c) (g * h) ∧ Lifts N b⁻¹ g⁻¹ ∧ (b = c ↔ g⁻¹ * h ∈ fixMu ℚ Ω N) := by
    intro b c g h hb hc
    rw [lifts_cls] at hb hc
    refine ⟨?_, ?_, ?_⟩
    · rw [lifts_cls, map_mul, hb, hc]
    · rw [lifts_cls, map_inv, hb]
    · rw [fix_cls, MonoidHom.mem_ker, map_mul, map_inv, hb, hc, inv_mul_eq_one]
  exact ⟨hnorm, hopen, hcomm, h4, h5, h6, h7, h8, h9, h10⟩
end UpperTheory.V.ML
