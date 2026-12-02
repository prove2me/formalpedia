-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_tateCompactCohomologyRes_coind_of_two_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T15:47:26.265007+00:00
-- url     : https://prove2.me/submissions/57f670d3-c0f5-42b7-a3f3-80f98568fe47

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
import Theorems.hex_71.hex_a9.Thm_P2M_GroundTheory_ProfCoh_exists_ne_zero_forall___eq_a72e5559dacf
import Theorems.hex_02.hex_34.Thm_GroundTheory_ProfCoh_zmodTwoAddHom_one
import Theorems.hex_7f.hex_d2.Thm_GroundTheory_ProfCoh_zmodTwoAddHom_injective
import Theorems.hex_41.hex_56.Thm_GroundTheory_ProfCoh_zmodTwoHom_hom_apply
import Theorems.hex_bd.hex_02.Thm_GroundTheory_ProfCoh_eq_zero_tateCompactCohomologyRes_of_subsingleton
import Theorems.hex_37.hex_8e.Thm_GroundTheory_ProfCoh_eq_zero_tateCompactCohomologyRes_of_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (W : OpenSubgroup G)
    (hW : ∀ x : tateCompactCohomologyRes φ ψ
      (Rep.coind (W : Subgroup G).subtype (zmodRep.{u} (W : Subgroup G) 2)) n, x = 0) :
    ∀ (d : ℕ) (N : Rep.{u} (ULift.{u} ℤ) (W : Subgroup G)) [IsDiscreteRep N] [Finite N],
      Nat.card N ≤ d → (∀ m : N, 2 • m = 0) → (∀ w, ∃ k : ℕ, N.ρ (w ^ 2 ^ k) = 1) →
      ∀ x : tateCompactCohomologyRes φ ψ (Rep.coind (W : Subgroup G).subtype N) n, x = 0 := by
  intro d
  induction d with
  | zero =>
    intro N _ _ hd
    have := Nat.card_pos (α := N)
    omega
  | succ d ih =>
    intro N _ _ hd h2 hN x
    by_cases hsub : Subsingleton N
    · have : Subsingleton (Rep.coind (W : Subgroup G).subtype N) :=
        ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
      exact eq_zero_tateCompactCohomologyRes_of_subsingleton φ ψ n hW x
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨m, hm0, hfix⟩ := exists_ne_zero_forall_ρ_eq N h2 hN
      let f := zmodTwoHom N m (h2 m) hfix
      let T : Submodule (ULift.{u} ℤ) N := LinearMap.range f.hom.toLinearMap
      have hT : ∀ w, T ≤ T.comap (N.ρ w) := by
        rintro w _ ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        change f.hom a = N.ρ w (f.hom a)
        rw [zmodTwoHom_hom_apply]
        obtain ⟨b⟩ := a
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b
        change zmodTwoAddHom m (h2 m) (k : ZMod 2) = N.ρ w (zmodTwoAddHom m (h2 m) (k : ZMod 2))
        rw [zmodTwoAddHom_intCast, map_zsmul, hfix]
      have hfinj : Function.Injective f.hom := fun a b hab =>
        ULift.ext _ _ (zmodTwoAddHom_injective (h2 m) hm0 hab)
      let S : ShortComplex (Rep.{u} (ULift.{u} ℤ) (W : Subgroup G)) :=
        ShortComplex.mk f (Rep.mkQ N T hT) (by
          apply Rep.hom_ext
          apply DFunLike.ext
          intro a
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩)
      have hS : S.ShortExact := by
        refine { exact := ?_, mono_f := (Rep.mono_iff_injective _).2 hfinj, epi_g := ?_ }
        · rw [← ShortComplex.exact_map_iff_of_faithful _
            (forget₂ (Rep.{u} (ULift.{u} ℤ) (W : Subgroup G)) (ModuleCat.{u} (ULift.{u} ℤ))),
            ShortComplex.moduleCat_exact_iff]
          intro a ha
          change Submodule.Quotient.mk (p := T) a = 0 at ha
          obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
          exact ⟨b, hb⟩
        · refine (Rep.epi_iff_surjective _).2 fun y => ?_
          obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective T y
          exact ⟨a, rfl⟩
      have hCS := shortExact_coindShortComplexOf (W : Subgroup G) hS
      have : IsDiscreteRep (coindShortComplexOf (W : Subgroup G) S).X₁ := isDiscreteRep_coind W _
      have : IsDiscreteRep (coindShortComplexOf (W : Subgroup G) S).X₂ := isDiscreteRep_coind W _
      have : IsDiscreteRep (coindShortComplexOf (W : Subgroup G) S).X₃ := isDiscreteRep_coind W _
      have : Finite (N ⧸ T) := Finite.of_surjective _ (Submodule.mkQ_surjective T)
      have hcardT : 2 ≤ Nat.card T := by
        have h0 : (0 : N) ∈ T := T.zero_mem
        have hm : m ∈ T := ⟨ULift.up 1, by
          rw [LinearMap.coe_mk]
          exact (zmodTwoHom_hom_apply N m (h2 m) hfix _).trans (zmodTwoAddHom_one m (h2 m))⟩
        have : Finite T := Subtype.finite
        exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨⟨0, h0⟩, ⟨m, hm⟩,
          fun h => hm0 (congrArg Subtype.val h).symm⟩⟩
      have hcardQ : Nat.card (N ⧸ T) ≤ d := by
        have hc := Submodule.card_eq_card_quotient_mul_card T
        have hpos : 0 < Nat.card (N ⧸ T) := Nat.card_pos
        nlinarith
      refine eq_zero_tateCompactCohomologyRes_of_shortExact φ ψ hCS n hW ?_ x
      refine ih (N.quotient T hT) hcardQ ?_ ?_
      · intro y
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective T y
        exact (map_nsmul T.mkQ 2 a).symm.trans ((congrArg T.mkQ (h2 a)).trans (map_zero _))
      · intro w
        obtain ⟨k, hk⟩ := hN w
        refine ⟨k, DFunLike.ext _ _ fun y => ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective T y
        change Submodule.Quotient.mk (p := T) (N.ρ (w ^ 2 ^ k) a) = Submodule.Quotient.mk a
        rw [hk]
        rfl
end GroundTheory.ProfCoh
