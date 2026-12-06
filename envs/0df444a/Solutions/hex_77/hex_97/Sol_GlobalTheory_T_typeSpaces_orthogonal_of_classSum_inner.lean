-- Prove2me | solution 1 for GlobalTheory.T.typeSpaces_orthogonal_of_classSum_inner
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:48.359049+00:00
-- url     : https://prove2.me/submissions/8468bdc4-74ff-47e9-b4ef-4052ee158cef

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_80.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInnerStatement
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Theorems.hex_cf.hex_3f.Thm_GlobalTheory_AlgFormsFin_fixedForms_finite
import Theorems.hex_95.hex_f2.Thm_GlobalTheory_ClassPet_classSum_rt
import Theorems.hex_6f.hex_58.Thm_GlobalTheory_ClassPet_congSub_le_umax
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_ClassPet_isClassReps_conj
import Theorems.hex_86.hex_68.Thm_GlobalTheory_ClassPet_mem_conj_iff
import Theorems.hex_58.hex_ec.Thm_GlobalTheory_ClassPet_norm_eq_one_of_relIndex
import Theorems.hex_d9.hex_42.Thm_GlobalTheory_ClassPet_petForm_apply
import Theorems.hex_7f.hex_ac.Thm_GlobalTheory_ClassPet_petN_conj
import Theorems.hex_93.hex_63.Thm_GlobalTheory_ClassPet_petN_pos
import Theorems.hex_16.hex_e8.Thm_GlobalTheory_ClassPet_relIndex_conj
import Theorems.hex_ff.hex_47.Thm_GlobalTheory_ClassPet_relIndex_ne_zero_of_cover
import Theorems.hex_c1.hex_e4.Thm_GlobalTheory_ClassPet_rt_mem
import Theorems.hex_f5.hex_b6.Thm_GlobalTheory_ClassRefine_classSum_smaller_level
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CoefDuty_Model_exists_isClassReps
import Theorems.hex_5e.hex_b7.Thm_GlobalTheory_CoefDuty_Model_isBounded_umax
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_CompRed_indep_of_orth
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_CompRed_isoTyp_eq
import Theorems.hex_52.hex_af.Thm_GlobalTheory_CompRed_isoTyp_le
import Theorems.hex_d3.hex_b3.Thm_GlobalTheory_CompRed_isoTyp_orth
import Theorems.hex_4e.hex_54.Thm_GlobalTheory_CompRed_isoTyp_subrep
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_CompRed_le_isoTyp
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_CompRed_pos_zero
import Theorems.hex_bc.hex_4d.Thm_GlobalTheory_CompRed_proj_typeSp
import Theorems.hex_8b.hex_4a.Thm_GlobalTheory_CompRed_rt_mem_AFall
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_CongIndex_finite_index_conj
import Theorems.hex_30.hex_04.Thm_GlobalTheory_DefiniteClassFinite_exists_finset_double_cosets_Umax
import Theorems.hex_de.hex_2f.Thm_GlobalTheory_IsotOrth_orbit_finite
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SpanIsot_mem_sSup_irr
import Theorems.hex_33.hex_de.Thm_GlobalTheory_T_doubleCosetMass_eq_relIndex_mul_mass
import Theorems.hex_fd.hex_6d.Thm_GlobalTheory_T_exists_finset_doubleCosets_conj_maxCompact
import Theorems.hex_ad.hex_d7.Thm_GlobalTheory_T_finite_doubleCosets_definiteUnitary_maximalLevel
import Theorems.hex_fb.hex_fe.Thm_GlobalTheory_T_finite_rational_conj_mem_boundedCompact
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_TypeOrthogonality_proj_all
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_UnimodMass_finite_dc_of_cover
import Theorems.hex_e0.hex_57.Thm_GlobalTheory_UnimodMass_finite_dc_of_le
import Theorems.hex_5f.hex_20.Thm_GlobalTheory_UnimodMass_mass_conj
import Theorems.hex_49.hex_7a.Thm_GlobalTheory_UnimodMass_mass_pos
import Theorems.hex_9d.hex_b1.Thm_P2M_GlobalTheory_T_algWt_exists_invForm__2b9a4c6a7ef4
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.CompRed
open GlobalTheory.CoefDuty
theorem mem_sSup_irrRep : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (B : (GAf L n → a.W) →ₗ⋆[ℂ] (GAf L n → a.W) →ₗ[ℂ] ℂ), GlobalTheory.CoefDuty.IsPetersson a B → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g})) → ∀ x ∈ NG.AFall L n a.ρ, x ∈ sSup {S | NG.IsIrrRep a.ρ S} := by
  intro L _ _ _ n a B hB hfin x hx
  classical
  have hG : GlobalTheory.TypeOrthogonality.Good a.ρ B := hB
  set C := NG.AFall L n a.ρ with hCdef
  let ρ := rtHom L n a.W
  have hρ : ∀ h f, ρ h f = NG.rt L n h f := fun _ _ => rfl
  have h1 : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ c : ℂ, B x (y + c • z) = B x y + c * B x z := by
    intro x _ y _ z _ c; simp
  have h2 : ∀ x ∈ C, ∀ y ∈ C, B x y = starRingEnd ℂ (B y x) := fun x hx y hy => (hG x hx y hy).1
  have h3 : ∀ x ∈ C, x ≠ 0 → 0 < (B x x).re := fun x hx h => (hG x hx x hx).2.1 h
  have h4 : ∀ h, ∀ x ∈ C, ρ h x ∈ C := fun h x hx => rt_mem_AFall h hx
  obtain ⟨N, hN, hxN⟩ := hx.2
  let core := GlobalTheory.IsotOrth.coreOf C (fun x y => B x y) h1 h2 h3
  letI : NormedAddCommGroup C := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
  let ρC := GlobalTheory.IsotOrth.rhoC ρ C h4
  have hρC : ∀ g (c : C), ((ρC g c : C) : GAf L n → a.W) = NG.rt L n g c := fun g c => rfl
  have hunit : ∀ g (x y : C), inner ℂ (ρC g x) (ρC g y) = inner ℂ x y :=
    fun g x y => (hG x x.2 y y.2).2.2 g
  let F : Submodule ℂ C :=
    { carrier := {v | ∀ k ∈ GlobalTheory.IsotOrth.congSub L n N, ρC k v = v}
      zero_mem' := fun k _ => map_zero _
      add_mem' := fun ha hb k hk => by rw [map_add, ha k hk, hb k hk]
      smul_mem' := fun c v hv k hk => by rw [map_smul, hv k hk] }
  haveI := hfin N hN
  let ι : F →ₗ[ℂ] ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) :=
    (C.subtype.comp F.subtype).codRestrict _ (fun w => Submodule.subset_span ⟨w.1.2, fun κ hκ g => by
      have := congrArg Subtype.val (w.2 κ hκ)
      exact congrFun this g⟩)
  have hι : Function.Injective ι := fun a b h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  haveI : FiniteDimensional ℂ F := FiniteDimensional.of_injective ι hι
  have hF : ∀ v, v ∈ F ↔ ∀ k ∈ GlobalTheory.IsotOrth.congSub L n N, ρC k v = v := fun v => Iff.rfl
  have horb : ∀ y : C, ((fun k => ρC k y) '' (GlobalTheory.IsotOrth.congSub L n N : Set (GAf L n))).Finite := by
    intro y
    obtain ⟨N', hN', hy⟩ := y.2.2
    refine (GlobalTheory.IsotOrth.orbit_finite ρC hN' y (fun κ hκ => Subtype.ext (funext fun g => hy κ hκ g))).subset ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk.1, rfl⟩
  have hmem := GlobalTheory.SpanIsot.mem_sSup_irr ρC hunit _ F hF horb ⟨x, hx⟩
    (fun κ hκ => Subtype.ext (funext fun g => hxN κ hκ g))
  have hle : sSup {W | GlobalTheory.SpanIsot.IrrSub ρC W} ≤ (sSup {S | NG.IsIrrRep a.ρ S}).comap C.subtype := by
    refine sSup_le fun W hW => ?_
    rw [← Submodule.map_le_iff_le_comap]
    obtain ⟨hW0, hWs, hWi⟩ := hW
    refine le_sSup ⟨⟨Submodule.map_subtype_le _ _, ?_⟩, ?_, ?_⟩
    · rintro h _ ⟨w, hw, rfl⟩
      exact ⟨ρC h w, hWs h w hw, rfl⟩
    · intro h
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      have : ((w : C) : GAf L n → a.W) ∈ W.map C.subtype := ⟨w, hw, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact hw0 (Subtype.ext this)
    · intro W' hW' hW'W
      have hs : GlobalTheory.SpanIsot.Stab ρC (W'.comap C.subtype) := fun g c hc => by
        show ((ρC g c : C) : GAf L n → a.W) ∈ W'
        rw [hρC]
        exact hW'.stable g _ hc
      have hle' : W'.comap C.subtype ≤ W := by
        intro c hc
        obtain ⟨w, hw, e⟩ := hW'W hc
        have : w = c := Subtype.ext e
        rw [← this]
        exact hw
      rcases hWi _ hle' hs with h | h
      · left
        rw [eq_bot_iff]
        intro a ha
        obtain ⟨w, _, rfl⟩ := hW'W ha
        have : w ∈ W'.comap C.subtype := ha
        rw [h, Submodule.mem_bot] at this
        rw [Submodule.mem_bot, this]
        rfl
      · right
        refine le_antisymm hW'W ?_
        rintro _ ⟨w, hw, rfl⟩
        have : w ∈ W'.comap C.subtype := by rw [h]; exact hw
        exact this
  exact hle hmem
end GlobalTheory.CompRed
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory.UnimodMass
theorem GlobalTheory.UnimodMass.umax_relIndex_conj : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (h : GAf L n), ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) ≠ 0 ∧ ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) = (Umax L n).relIndex ((Umax L n).map (MulAut.conj h).toMonoidHom) := by
  intro L _ _ _ n h
  set U := Umax L n with hUdef
  set V := U.map (MulAut.conj h).toMonoidHom with hVdef
  haveI hW : Finite (DC (GQ L n) (U ⊓ V)) := finite_dc_of_cover (GlobalTheory.T.exists_finset_doubleCosets_conj_maxCompact L n h)
  have hb : IsBounded U := ⟨{1}, fun κ hκ => ⟨1, by simp, by simpa using hκ⟩⟩
  have hU : ∀ t : GAf L n, Finite {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ U} := fun t => GlobalTheory.T.finite_rational_conj_mem_boundedCompact L n U hb t
  have hV : ∀ t : GAf L n, Finite {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ V} := by
    intro t
    haveI := hU (t * h)
    refine Finite.of_injective (fun x : {γ : GQ L n // t⁻¹ * (γ : GAf L n) * t ∈ V} =>
      (⟨x.1, ?_⟩ : {γ : GQ L n // (t * h)⁻¹ * (γ : GAf L n) * (t * h) ∈ U})) ?_
    · have hx : t⁻¹ * ((x.1 : GQ L n) : GAf L n) * t ∈ U.map (MulAut.conj h).toMonoidHom := x.2
      rw [Subgroup.mem_map_equiv] at hx
      simpa [MulAut.conj_symm_apply, mul_assoc] using hx
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg Subtype.val hab)
  obtain ⟨h1, e1⟩ := GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass (GAf L n) (GQ L n) (U ⊓ V) U inf_le_left hW hU
  obtain ⟨h2, e2⟩ := GlobalTheory.T.doubleCosetMass_eq_relIndex_mul_mass (GAf L n) (GQ L n) (U ⊓ V) V inf_le_right hW hV
  have e3 : mass (GQ L n) V = mass (GQ L n) U := mass_conj (GQ L n) U h
  haveI : Finite (DC (GQ L n) U) := finite_dc_of_le (Γ := GQ L n) (W := U ⊓ V) inf_le_left
  have hpos := mass_pos (Γ := GQ L n) (K := U) hU
  rw [Subgroup.inf_relIndex_left] at h1 e1
  rw [Subgroup.inf_relIndex_right] at h2 e2
  refine ⟨h1, ?_⟩
  rw [e3] at e2
  have : (V.relIndex U : ℚ) = (U.relIndex V : ℚ) := mul_right_cancel₀ hpos.ne' (e1.symm.trans e2)
  exact_mod_cast this
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.maxCompactUnitary_conj_relIndex_eq : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (h : GAf L n), ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) ≠ 0 ∧ ((Umax L n).map (MulAut.conj h).toMonoidHom).relIndex (Umax L n) = (Umax L n).relIndex ((Umax L n).map (MulAut.conj h).toMonoidHom) := by
  first | exact @GlobalTheory.UnimodMass.umax_relIndex_conj | exact GlobalTheory.UnimodMass.umax_relIndex_conj | (intros; apply GlobalTheory.UnimodMass.umax_relIndex_conj <;> assumption)
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
theorem petForm_rt (hβ : IsInvForm a β) {f f' : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ)
    (hf' : f' ∈ NG.AFall L n a.ρ) (h : GAf L n) :
    petForm a β hβ (NG.rt L n h f) (NG.rt L n h f') = petForm a β hβ f f' := by
  classical
  obtain ⟨p1, i1⟩ := lev_spec hf
  obtain ⟨p2, i2⟩ := lev_spec hf'
  have hN : 0 < lev f * lev f' := Nat.mul_pos p1 p2
  have j1 : InvAt (lev f * lev f') f := i1.mul_right _
  have j2 : InvAt (lev f * lev f') f' := i2.mul_left _
  obtain ⟨⟨N', hN', hc⟩, -, -⟩ := GlobalTheory.CongIndex.finite_index_conj L n (Umax L n) umax_bounded h (lev f * lev f') hN
  obtain ⟨hr1, k1⟩ := rt_mem a hf hN' j1 hc
  obtain ⟨hr2, k2⟩ := rt_mem a hf' hN' j2 hc
  rw [petForm_apply a β hβ hr1 hr2 hN' k1 k2, petForm_apply a β hβ hf hf' hN j1 j2]
  unfold petN
  rw [classSum_rt]
  have hJle : (congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom ≤ congSub L n (lev f * lev f') := by
    intro x hx
    rw [mem_conj_iff] at hx
    have hx' := hc _ hx
    show NG.Cong L n (lev f * lev f') x
    have e : h⁻¹ * (h * x * h⁻¹) * h = x := by group
    rwa [e] at hx'
  have hJU := hJle.trans (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have huni := (GlobalTheory.T.maxCompactUnitary_conj_relIndex_eq L n h⁻¹).2
  have hidx := relIndex_conj h (congSub_le_umax N') hJU huni
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hJle (congSub_le_umax (L := L) (n := n) (lev f * lev f'))
  have hKne := congSub_relIndex_ne_zero (L := L) (n := n) hN'
  have hne : ((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) ≠ 0 := by
    intro h0; apply hKne; rw [← hidx, ← hmul, h0, zero_mul]
  rw [refine_eq a β hβ (congSub_bounded _) hJle hne (reps_spec hN) (isClassReps_conj (reps_spec hN') h) hf hf'
    (fun κ hκ g => by rw [j1 κ hκ g, j2 κ hκ g]), ← hidx, ← hmul, Nat.cast_mul]
  have h1 : (((congSub L n N').map (MulAut.conj h⁻¹).toMonoidHom).relIndex (congSub L n (lev f * lev f')) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 hne
  have h2 : ((congSub L n (lev f * lev f')).relIndex (Umax L n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (congSub_relIndex_ne_zero hN)
  field_simp
end GlobalTheory.ClassPet
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
theorem GlobalTheory.ClassPet.classSum_eq_pet : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n)
    (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ), IsInvForm a β → ∃ B, IsPetersson a B ∧ ∀ (J : Subgroup (GAf L n)) (χ : J →* ℂˣ)
    (T : Finset (GAf L n)), IsBounded J → (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) →
    IsClassReps J T → ∃ c : ℝ, 0 < c ∧ ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ f' ∈ NG.TypeSp a.ρ J χ,
    classSum a β J T f f' = (c : ℂ) * B f f' := by
  intro L _ _ _ n a β hβ
  open GlobalTheory.ClassPet in
  refine ⟨petForm a β hβ, ?_, ?_⟩
  · intro f hf f' hf'
    obtain ⟨p1, i1⟩ := GlobalTheory.ClassPet.lev_spec hf
    obtain ⟨p2, i2⟩ := GlobalTheory.ClassPet.lev_spec hf'
    have hN : 0 < GlobalTheory.ClassPet.lev f * GlobalTheory.ClassPet.lev f' := Nat.mul_pos p1 p2
    have j1 := i1.mul_right (GlobalTheory.ClassPet.lev f')
    have j2 := i2.mul_left (GlobalTheory.ClassPet.lev f)
    refine ⟨?_, fun hne => ?_, fun h => GlobalTheory.ClassPet.petForm_rt a β hβ hf hf' h⟩
    · rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf hf' hN j1 j2, GlobalTheory.ClassPet.petForm_apply a β hβ hf' hf hN j2 j1,
        GlobalTheory.ClassPet.petN_conj a β hβ]
    · rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf hf p1 i1 i1]
      exact GlobalTheory.ClassPet.petN_pos a β hβ p1 hf i1 hne
  · intro J χ T hJ ⟨N, hN, hχ⟩ hT
    have hle : GlobalTheory.ClassPet.congSub L n N ≤ J := fun κ hκ => (hχ κ hκ).1
    have hne : (GlobalTheory.ClassPet.congSub L n N).relIndex J ≠ 0 := GlobalTheory.ClassPet.congSub_relIndex_le hN hJ hle
    have hU : (GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) ≠ 0 := GlobalTheory.ClassPet.congSub_relIndex_ne_zero hN
    refine ⟨((GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) : ℝ) / ((GlobalTheory.ClassPet.congSub L n N).relIndex J : ℝ),
      div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hU)) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)), ?_⟩
    intro f hf f' hf'
    have hχ' : ∀ κ (h : κ ∈ GlobalTheory.ClassPet.congSub L n N), χ ⟨κ, hle h⟩ = 1 := fun κ h => (hχ κ h).2
    have hev : ∀ {u : GAf L n → a.W}, u ∈ NG.TypeSp a.ρ J χ → ∀ (κ : J) g,
        u (g * (κ : GAf L n)) = ((χ κ : ℂˣ) : ℂ) • u g := fun hu κ g => congrFun (hu.2 κ) g
    have hinvN : ∀ {u : GAf L n → a.W}, u ∈ NG.TypeSp a.ρ J χ → GlobalTheory.ClassPet.InvAt N u := by
      intro u hu κ hκ g
      have := hev hu ⟨κ, hle hκ⟩ g
      rw [hχ' κ hκ, Units.val_one, one_smul] at this
      exact this
    have hinvJ : ∀ κ ∈ J, ∀ g, β (f (g * κ)) (f' (g * κ)) = β (f g) (f' g) := by
      intro κ hκ g
      have e1 := hev hf ⟨κ, hκ⟩ g
      have e2 := hev hf' ⟨κ, hκ⟩ g
      simp only at e1 e2
      rw [e1, e2, LinearMap.map_smulₛₗ₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.conj_mul',
        GlobalTheory.ClassPet.norm_eq_one_of_relIndex hle hne χ hχ' ⟨κ, hκ⟩]
      simp
    have hr := GlobalTheory.ClassPet.refine_eq a β hβ hJ hle hne hT (GlobalTheory.ClassPet.reps_spec hN) hf.1 hf'.1 hinvJ
    rw [GlobalTheory.ClassPet.petForm_apply a β hβ hf.1 hf'.1 hN (hinvN hf) (hinvN hf'), GlobalTheory.ClassPet.petN, hr]
    have h1 : ((GlobalTheory.ClassPet.congSub L n N).relIndex J : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hne
    have h2 : ((GlobalTheory.ClassPet.congSub L n N).relIndex (Umax L n) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hU
    push_cast
    field_simp
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.class_sum_eq_const_mul_petersson : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ), IsInvForm a β → ∃ B, IsPetersson a B ∧ ∀ (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (T : Finset (GAf L n)), IsBounded J → (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → IsClassReps J T → ∃ c : ℝ, 0 < c ∧ ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ f' ∈ NG.TypeSp a.ρ J χ, classSum a β J T f f' = (c : ℂ) * B f f' := by
  first | exact @GlobalTheory.ClassPet.classSum_eq_pet | exact GlobalTheory.ClassPet.classSum_eq_pet | (intros; apply GlobalTheory.ClassPet.classSum_eq_pet <;> assumption)
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.CompRed
open GlobalTheory.CoefDuty
theorem typeSp_decomp : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → FiniteDimensional ℂ (NG.TypeSp a.ρ J χ) ∧ ∃ (ι : Type) (_ : Finite ι) (S : ι → Submodule ℂ (GAf L n → a.W)), (∀ i, NG.IsIrrRep a.ρ (S i)) ∧ (∀ i i', NG.IsoRep (S i) (S i') → i = i') ∧ (∀ S', NG.IsIrrRep a.ρ S' → NG.isoTyp a.ρ S' ⊓ NG.TypeSp a.ρ J χ ≠ ⊥ → ∃ i, NG.IsoRep (S i) S') ∧ (∀ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ ≠ ⊥) ∧ iSupIndep (fun i => NG.isoTyp a.ρ (S i)) ∧ ⨆ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ = NG.TypeSp a.ρ J χ := by
  intro L _ _ _ n a J χ hlev
  classical
  obtain ⟨N, hN, hNJ⟩ := hlev
  haveI hW : FiniteDimensional ℂ a.W := a.alg.1
  have hT := GlobalTheory.T.finite_doubleCosets_definiteUnitary_maximalLevel L n
  have hfin : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ
      {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) := by
    intro M hM
    haveI := GlobalTheory.AlgFormsFin.fixedForms_finite L n a.ρ hT hM
    refine Submodule.finiteDimensional_of_le (S₂ := GlobalTheory.AlgFormsFin.fixedForms L n a.ρ M) (Submodule.span_le.2 ?_)
    rintro f ⟨hf, hκ⟩
    exact ⟨hf.1, hκ⟩
  obtain ⟨β, hβ⟩ := GlobalTheory.T.algWt_exists_invForm' L n a
  obtain ⟨B, hB, -⟩ := GlobalTheory.T.class_sum_eq_const_mul_petersson L n a β hβ
  have hG : GlobalTheory.TypeOrthogonality.Good a.ρ B := hB
  set V := NG.TypeSp a.ρ J χ with hVdef
  have hVA : V ≤ NG.AFall L n a.ρ := fun f hf => hf.1
  have hVle : V ≤ Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g} := by
    intro f hf
    refine Submodule.subset_span ⟨hf.1, fun κ hκ g => ?_⟩
    obtain ⟨hJ, h1⟩ := hNJ κ hκ
    have := congrFun (hf.2 ⟨κ, hJ⟩) g
    rw [h1] at this
    simpa [NG.rt] using this
  haveI : FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ NG.AFall L n a.ρ ∧ ∀ κ, NG.Cong L n N κ → ∀ g, f (g * κ) = f g}) := hfin N hN
  haveI hVfd : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVle
  refine ⟨hVfd, ?_⟩

  let P : Set (Submodule ℂ (GAf L n → a.W)) := {q | q ≠ ⊥ ∧ ∃ S, NG.IsIrrRep a.ρ S ∧ q = NG.isoTyp a.ρ S ⊓ V}
  have hPorth : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ∀ x ∈ q, ∀ y ∈ q', B x y = 0 := by
    rintro q ⟨-, S, hS, rfl⟩ q' ⟨-, S', hS', rfl⟩ hne x hx y hy
    by_cases hi : NG.IsoRep S S'
    · exact absurd (by rw [isoTyp_eq hS.1.stable hi]) hne
    · exact isoTyp_orth hG hfin hS hS' hi x hx.1 y hy.1
  have hPfin : Finite P := by
    let t : P → Submodule ℂ V := fun q => (q : Submodule ℂ (GAf L n → a.W)).comap V.subtype
    have hind : iSupIndep t := by
      refine indep_of_orth (fun x : V => (B x).comp V.subtype) t (fun i x _ h0 => ?_) (fun i j hij x hx y hy => ?_)
      · exact Subtype.ext (pos_zero hG (hVA x.2) h0)
      · exact hPorth i i.2 j j.2 (fun e => hij (Subtype.ext e)) x hx y hy
    have hf := Submodule.finite_ne_bot_of_iSupIndep hind
    have hall : ∀ q : P, t q ≠ ⊥ := by
      rintro ⟨q, hq0, S, hS, rfl⟩ h
      apply hq0
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx.2⟩ : V) ∈ t ⟨_, hq0, S, hS, rfl⟩ := hx
      rw [h, Submodule.mem_bot] at this
      exact (Submodule.mem_bot ℂ).2 (congrArg Subtype.val this)
    have : (Set.univ : Set P).Finite := hf.subset fun q _ => hall q
    exact Set.finite_univ_iff.1 this
  have hPspec : ∀ q : P, ∃ S, NG.IsIrrRep a.ρ S ∧ (q : Submodule ℂ (GAf L n → a.W)) = NG.isoTyp a.ρ S ⊓ V :=
    fun q => q.2.2
  choose S hSirr hSq using hPspec
  have hinj : ∀ i i' : P, NG.IsoRep (S i) (S i') → i = i' := by
    intro i i' h
    apply Subtype.ext
    rw [hSq i, hSq i', isoTyp_eq (hSirr i).1.stable h]
  have hcover : ∀ S', NG.IsIrrRep a.ρ S' → NG.isoTyp a.ρ S' ⊓ V ≠ ⊥ → ∃ i, NG.IsoRep (S i) S' := by
    intro S' hS' hne
    let i : P := ⟨_, hne, S', hS', rfl⟩
    refine ⟨i, ?_⟩
    by_contra hni
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxi : x ∈ (i : Submodule ℂ (GAf L n → a.W)) := hx
    rw [hSq i] at hxi
    exact hx0 (pos_zero hG (hVA hx.2) (isoTyp_orth hG hfin (hSirr i) hS' hni x hxi.1 x hx.1))
  have hne : ∀ i : P, NG.isoTyp a.ρ (S i) ⊓ V ≠ ⊥ := fun i => by rw [← hSq i]; exact i.2.1
  have horth : ∀ i j : P, i ≠ j → ∀ x ∈ NG.isoTyp a.ρ (S i), ∀ y ∈ NG.isoTyp a.ρ (S j), B x y = 0 :=
    fun i j hij => isoTyp_orth hG hfin (hSirr i) (hSirr j) (fun h => hij (hinj i j h))
  have hindep : iSupIndep fun i : P => NG.isoTyp a.ρ (S i) :=
    indep_of_orth (fun x => B x) _ (fun i x hx h0 => pos_zero hG (isoTyp_le _ hx) h0) horth
  refine ⟨P, hPfin, S, hSirr, hinj, hcover, hne, hindep, ?_⟩
  haveI : Fintype P := Fintype.ofFinite P
  refine le_antisymm (iSup_le fun i => inf_le_right) fun x hx => ?_
  have hxA : x ∈ NG.AFall L n a.ρ := hx.1
  have hproj : ∀ i : P, ∃ p ∈ NG.isoTyp a.ρ (S i), ∀ w ∈ NG.isoTyp a.ρ (S i), B (x - p) w = 0 :=
    fun i => GlobalTheory.TypeOrthogonality.proj_all hG hfin (isoTyp_subrep (S i)) x hxA
  choose p hpmem hpo using hproj
  have hpV : ∀ i, p i ∈ V := fun i => proj_typeSp hG (isoTyp_subrep (S i)) hx (hpmem i) (hpo i)
  have hsum : ∑ i, p i ∈ ⨆ i : P, NG.isoTyp a.ρ (S i) ⊓ V :=
    Submodule.sum_mem _ fun i _ => (le_iSup (fun i : P => NG.isoTyp a.ρ (S i) ⊓ V) i) ⟨hpmem i, hpV i⟩
  set y := x - ∑ i, p i with hy
  have hyV : y ∈ V := V.sub_mem hx (V.sum_mem fun i _ => hpV i)
  have hyA : y ∈ NG.AFall L n a.ρ := hVA hyV
  have hy1 : ∀ i : P, ∀ w ∈ NG.isoTyp a.ρ (S i), B y w = 0 := by
    intro i w hw
    have e : B y w = B (x - p i) w - ∑ j ∈ Finset.univ.erase i, B (p j) w := by
      simp only [hy, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [e, hpo i w hw, Finset.sum_eq_zero fun j hj => horth j i (Finset.ne_of_mem_erase hj) _ (hpmem j) w hw,
      sub_zero]
  have hy2 : ∀ U, NG.IsIrrRep a.ρ U → ∀ w ∈ U, B y w = 0 := by
    intro U hU w hw
    obtain ⟨q, hq, hqo⟩ := GlobalTheory.TypeOrthogonality.proj_all hG hfin (isoTyp_subrep U) y hyA
    have hqV : q ∈ V := proj_typeSp hG (isoTyp_subrep U) hyV hq hqo
    by_cases hq0 : q = 0
    · have := hqo w (le_isoTyp hU hw)
      rwa [hq0, sub_zero] at this
    · have hne' : NG.isoTyp a.ρ U ⊓ V ≠ ⊥ := fun h => hq0 (by
        have : q ∈ NG.isoTyp a.ρ U ⊓ V := ⟨hq, hqV⟩
        rwa [h, Submodule.mem_bot] at this)
      obtain ⟨i, hi⟩ := hcover U hU hne'
      refine hy1 i w ?_
      rw [isoTyp_eq (hSirr i).1.stable hi]
      exact le_isoTyp hU hw
  have hyS := mem_sSup_irrRep L n a B hB hfin y hyA
  have hle : sSup {S | NG.IsIrrRep a.ρ S} ≤ LinearMap.ker (B y) := sSup_le fun U hU w hw => hy2 U hU w hw
  have hy0 : y = 0 := pos_zero hG hyA (hle hyS)
  have : x = ∑ i, p i := by rw [← sub_eq_zero]; exact hy0
  rw [this]
  exact hsum
end GlobalTheory.CompRed
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (J : Subgroup (GAf L n)) (χ : J →* ℂˣ), (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → FiniteDimensional ℂ (NG.TypeSp a.ρ J χ) ∧ ∃ (ι : Type) (_ : Finite ι) (S : ι → Submodule ℂ (GAf L n → a.W)), (∀ i, NG.IsIrrRep a.ρ (S i)) ∧ (∀ i i', NG.IsoRep (S i) (S i') → i = i') ∧ (∀ S', NG.IsIrrRep a.ρ S' → NG.isoTyp a.ρ S' ⊓ NG.TypeSp a.ρ J χ ≠ ⊥ → ∃ i, NG.IsoRep (S i) S') ∧ (∀ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ ≠ ⊥) ∧ iSupIndep (fun i => NG.isoTyp a.ρ (S i)) ∧ ⨆ i, NG.isoTyp a.ρ (S i) ⊓ NG.TypeSp a.ρ J χ = NG.TypeSp a.ρ J χ := by
  first | exact @GlobalTheory.CompRed.typeSp_decomp | exact GlobalTheory.CompRed.typeSp_decomp | (intros; apply GlobalTheory.CompRed.typeSp_decomp <;> assumption)
