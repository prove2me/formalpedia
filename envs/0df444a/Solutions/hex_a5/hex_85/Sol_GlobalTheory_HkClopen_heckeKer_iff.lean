-- Prove2me | solution 1 for GlobalTheory.HkClopen.heckeKer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:10:00.706946+00:00
-- url     : https://prove2.me/submissions/6d620fc1-6f5e-48a9-8e54-7df0797a0158

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_HkClopen_finite_range
import Theorems.hex_7c.hex_2a.Thm_GlobalTheory_HkClopen_card_range_inter
import Theorems.hex_11.hex_a3.Thm_GlobalTheory_HkClopen_subset_iff_card
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HkClopen
variable {S : Scheme.{0}}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.HkClopen
theorem _root_.solution (D : Datum H) (t : SAB H S) (T : Over S) (𝔓 : Ideal (𝓞 E)) (p i n : ℕ) (g : Fin n → (T ⟶ t.G))
    (c : Ideal (𝓞 E) → ℕ) (hc : ∀ J, (p : 𝓞 E) ∈ J → Nat.card (t.tors T J) = c J) :
    (Function.Injective g ∧ ∃ C : Subgroup (T ⟶ t.G), (C : Set _) = Set.range g ∧ t.HeckeKer T D 𝔓 p i C) ↔
    (∀ j j', g j = g j' → j = j') ∧ (∃ j, g j = 1) ∧ (∀ j j', ∃ m, g m = g j * g j') ∧ (∀ j, ∃ m, g m = (g j)⁻¹) ∧
    (∀ j, ∀ a ∈ (Set.univ : Set (𝓞 E)), ∃ m, g m = g j ≫ t.act.act a) ∧
    (∀ J ∈ {J | J * 𝔓 = Ideal.span {(p : 𝓞 E)}}, Nat.card {j // ∀ a ∈ J, g j ≫ t.act.act a = 1} = c J) ∧
    (∀ j, ∀ a ∈ Ideal.span {(p : 𝓞 E)} * 𝔓.map (H.bar : 𝓞 E →+* 𝓞 E), g j ≫ t.act.act a = 1) ∧
    (∀ j j', Out.WeilIs t.G t.PP.L (p ^ 2 : ℕ) (g j) (g j') 1) ∧
    n = p ^ (2 * (Module.finrank ℚ E / 2 * (D.p + D.q))) ∧
    c (Ideal.span {(p : 𝓞 E)}) =
      Nat.card {j // ∀ a ∈ Ideal.span {(p : 𝓞 E)}, g j ≫ t.act.act a = 1} * Ideal.absNorm 𝔓 ^ i := by
  refine and_congr_right fun hg => ?_
  have hp : ∀ J : Ideal (𝓞 E), J * 𝔓 = Ideal.span {(p : 𝓞 E)} → (p : 𝓞 E) ∈ J := fun J hJ =>
    Ideal.dvd_span_singleton.1 ⟨𝔓, hJ.symm⟩
  have hone : ∀ J, (1 : T ⟶ t.G) ∈ t.tors T J := fun J a _ => by
    have := t.act.hom a
    exact MonObj.one_comp _
  have hsub : (1 : T ⟶ t.G) ∈ Set.range g → ∀ J, J * 𝔓 = Ideal.span {(p : 𝓞 E)} →
      (t.tors T J ⊆ Set.range g ↔ Nat.card {j // ∀ a ∈ J, g j ≫ t.act.act a = 1} = c J) := fun h1 J hJ => by
    rw [subset_iff_card (Set.finite_range g) h1 (hone J), card_range_inter g hg, hc J (hp J hJ)]
    rfl
  have hn : Nat.card (Set.range g) = n := by
    rw [Nat.card_range_of_injective hg, Nat.card_fin]
  have hcp := hc _ (Ideal.mem_span_singleton_self (p : 𝓞 E))
  constructor
  · rintro ⟨C, hC, h1, h2, h3, h4, h5, h6⟩
    have hm : ∀ x, x ∈ C ↔ x ∈ Set.range g := fun x => by rw [← hC]; rfl
    have hj : ∀ j, g j ∈ C := fun j => (hm _).2 ⟨j, rfl⟩
    refine ⟨(hm _).1 C.one_mem, fun j j' => (hm _).1 (C.mul_mem (hj j) (hj j')), fun j => (hm _).1 (C.inv_mem (hj j)),
      fun j a _ => (hm _).1 (h1 _ (hj j) a), fun J hJ => (hsub ((hm _).1 C.one_mem) J hJ).1 (fun x hx => (hm x).1 (h2 J hJ hx)),
      fun j => h3 (hj j), fun j j' => ?_, ?_, ?_⟩
    · rw [Nat.cast_pow]
      exact h4 _ (hj j) _ (hj j')
    · have e : Nat.card C = Nat.card (Set.range g) := Nat.card_congr (Equiv.subtypeEquivRight hm)
      exact hn.symm.trans (e.symm.trans h5)
    · rw [← hcp, h6, hC, card_range_inter g hg]
      rfl
  · rintro ⟨h1, hm, hi, ha, h2, h3, h4, h5, h6⟩
    let C : Subgroup (T ⟶ t.G) :=
      { carrier := Set.range g
        one_mem' := h1
        mul_mem' := by rintro _ _ ⟨j, rfl⟩ ⟨j', rfl⟩; exact hm j j'
        inv_mem' := by rintro _ ⟨j, rfl⟩; exact hi j }
    refine ⟨C, rfl, ?_, fun J hJ => (hsub h1 J hJ).2 (h2 J hJ), ?_, ?_, hn.trans h5, ?_⟩
    · rintro _ ⟨j, rfl⟩ a
      exact ha j a trivial
    · rintro _ ⟨j, rfl⟩
      exact h3 j
    · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩
      have := h4 j j'
      rwa [Nat.cast_pow] at this
    · exact hcp.trans (h6.trans (congrArg (· * Ideal.absNorm 𝔓 ^ i)
        (card_range_inter g hg (t.tors T (Ideal.span {(p : 𝓞 E)}))).symm))
end GlobalTheory.HkClopen
