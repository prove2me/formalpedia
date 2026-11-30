-- Prove2me | solution 1 for PositivityTheory.EqVol.divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:58:07.350134+00:00
-- url     : https://prove2.me/submissions/8f6a0001-9115-48f1-826b-3f5cd71221a1

import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_04.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PHypPairExists
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Theorems.hex_dd.hex_e8.Thm_PositivityTheory_EqVol_eich_root
import Theorems.hex_0a.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_HypPairExists_proof_a0f8c9b04833
import Theorems.hex_03.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_SA_eichAlong_sub
import Theorems.hex_d3.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_SA_eichSet_sub
import Theorems.hex_b7.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_SA_locGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.SA
namespace PositivityTheory.EqVol
theorem _root_.solution : Divisible := by
  intro F E _ _ _ _ _ N c J ⟨h2, hc, hJ, hu, e, he0, he⟩ γ hγ
  have : Algebra.IsQuadraticExtension F E := ⟨h2⟩
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  have hall : ∀ g : E ≃ₐ[F] E, g = 1 ∨ g = c := fun g => by
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).1 hcard
    by_cases h : g = 1
    · exact Or.inl h
    · exact Or.inr ((hy g h).trans (hy c hc).symm)
  have hcc : ∀ x, c (c x) = x := fun x => by
    rcases hall (c * c) with h | h
    · exact congrArg (fun g : E ≃ₐ[F] E => g x) h
    · exact absurd (mul_left_cancel (h.trans (mul_one c).symm)) hc
  have hfix : ∀ x, c x = x ↔ x ∈ Set.range (algebraMap F E) := fun x => by
    refine ⟨fun h => (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun g => ?_, ?_⟩
    · rcases hall g with rfl | rfl
      · rfl
      · exact h
    · rintro ⟨y, rfl⟩
      exact c.commutes y
  obtain ⟨f, hff, hef⟩ := GroundTheory.Heights₂.Heights.StrongApprox.HypPairExists.proof E c.toRingHom hcc two_ne_zero N J hJ hu
    e he0 he
  have hgen := locGen F E c.toAlgHom hcc hfix h2 inferInstance two_ne_zero N J hJ hu e f he hff hef
  have hmem : (γ : Matrix (Fin N) (Fin N) E) ∈ Submonoid.closure (eichSet c.toRingHom J e f) :=
    hgen.le ⟨congrArg Units.val (show Matrix.GeneralLinearGroup.det γ = 1 from hγ.2), hγ.1⟩
  replace he : hf c.toRingHom J e e = 0 := he
  replace hcc : ∀ x, c.toRingHom (c.toRingHom x) = x := hcc
  replace hJ : Jᵀ = J.map c.toRingHom := hJ
  have key : ∀ M ∈ Submonoid.closure (eichSet c.toRingHom J e f), ∃ g : GL (Fin N) E, g.val = M ∧
      g ∈ Subgroup.closure {x : GL (Fin N) E | ∀ n : ℕ, 0 < n → ∃ y ∈ suGrp c.toRingHom J, y ^ n = x} := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      have hx1 := eichSet_sub hcc hJ he hff hx
      refine ⟨Matrix.nonsingInvUnit x (by rw [hx1.1]; exact isUnit_one), rfl, Subgroup.subset_closure fun n hn => ?_⟩
      obtain ⟨Y, hY, hYn⟩ : ∃ Y ∈ SU c.toRingHom J, Y ^ n = x := by
        rcases hx with hx | hx
        · obtain ⟨Y, h1, h3⟩ := eich_root hcc hJ he hx n hn
          exact ⟨Y, eichAlong_sub hcc hJ he h1, h3⟩
        · obtain ⟨Y, h1, h3⟩ := eich_root hcc hJ hff hx n hn
          exact ⟨Y, eichAlong_sub hcc hJ hff h1, h3⟩
      exact ⟨Matrix.nonsingInvUnit Y (by rw [hY.1]; exact isUnit_one), ⟨hY.2, Units.ext hY.1⟩,
        Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hYn)⟩
    | one => exact ⟨1, rfl, one_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl, ha⟩ := hx
      obtain ⟨b, rfl, hb⟩ := hy
      exact ⟨a * b, rfl, mul_mem ha hb⟩
  obtain ⟨g, hg, hg'⟩ := key _ hmem
  rwa [← Units.ext hg]
end PositivityTheory.EqVol
