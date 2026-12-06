-- Prove2me | solution 1 for GlobalTheory.AutQuot.autQuot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:42:37.203953+00:00
-- url     : https://prove2.me/submissions/1857dd53-69a6-489c-8d4d-bad6313841a8

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeRepresentativeNormalisedStatement
import Definitions.hex_9d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryUnitriangularizingFlagStabilizerStatement
import Definitions.hex_09.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeAutomorphismsEqAdaptedModUnipotent
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_AutQuot_NU_coe
import Theorems.hex_06.hex_81.Thm_GlobalTheory_AutQuot_NU_conj
import Theorems.hex_68.hex_36.Thm_GlobalTheory_AutQuot_NU_subgroupOf
import Theorems.hex_bd.hex_e4.Thm_GlobalTheory_AutQuot_ind_apply_mk
import Theorems.hex_82.hex_77.Thm_GlobalTheory_AutQuot_lift_fix
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_AutQuot_mk_eq_iff
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_AutQuot_stab_fix
import Theorems.hex_8b.hex_b0.Thm_GlobalTheory_AutQuot_stab_mapsP
import Theorems.hex_bf.hex_be.Thm_P2M_GlobalTheory_AutQuot_toFun__inj_a4a5140ceefc
import Theorems.hex_a6.hex_cb.Thm_automorphism_lattice_finite
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem range_eq (hΛ : IsRowLat D F0 Λ) : Set.range (toFun' F0 ∘ indU F0 Λ) = autLz D F0 Λ := by
  ext ψ
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨γ, hγ, hγΛ, hγa⟩ := lift_fix hΛ a.2
    refine ⟨γ, hγ, hγΛ, fun x hx => ?_⟩
    show ind F0 Λ a (Submodule.Quotient.mk x) = _
    rw [ind_apply_mk, mk_eq_iff, ← neg_sub]
    exact neg_mem (hγa x.1 x.2)
  · rintro ⟨γ, hγ, hγΛ, hψ⟩
    obtain ⟨a, ha, hag⟩ := stab_fix hΛ hγ hγΛ
    refine ⟨⟨a, ha⟩, ?_⟩
    funext w
    induction w using Submodule.Quotient.induction_on with
    | H x =>
      have hx : γ x.1 ∈ perpS (VS D) F0.X := stab_mapsP hγ x.1 x.2
      show ind F0 Λ ⟨a, ha⟩ (Submodule.Quotient.mk x) = ψ (Submodule.Quotient.mk x)
      rw [hψ x hx, ind_apply_mk, mk_eq_iff]
      exact hag x.1 x.2
end GlobalTheory.AutQuot
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutQuot
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Λ : LV D)
variable {F0 Λ}
theorem main_gen (hΛ : IsRowLat D F0 Λ) (hfin : (autLz D F0 Λ).Finite) :
    ∃ A N : Subgroup (GV D), (A : Set (GV D)) = Aut0 (lf D F0) Λ ∧ (N : Set (GV D)) = NLam Λ (lf D F0) ∧ N ≤ A ∧
      (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧ N.relIndex A = Nat.card (autLz D F0 Λ) ∧
        0 < Nat.card (autLz D F0 Λ) := by
  have h1 : Nat.card (indU F0 Λ).range = Nat.card (Set.range (indU F0 Λ)) := by
    rw [← MonoidHom.coe_range]; rfl
  have h2 : Nat.card (Set.range (toFun' F0 ∘ indU F0 Λ)) = Nat.card (Set.range (indU F0 Λ)) := by
    rw [Set.range_comp]; exact Nat.card_image_of_injective (toFun'_inj F0) _
  refine ⟨A0 F0 Λ, NU F0 Λ, rfl, NU_coe F0 Λ, Subgroup.map_subtype_le _, NU_conj F0 Λ, ?_, ?_⟩
  · rw [Subgroup.relIndex, NU_subgroupOf, Subgroup.index_ker, h1, ← h2, range_eq hΛ]
  · haveI : Finite (autLz D F0 Λ) := hfin.to_subtype
    haveI : Nonempty (autLz D F0 Λ) := by
      rw [← range_eq hΛ]; exact ⟨⟨_, 1, rfl⟩⟩
    exact Nat.card_pos
end GlobalTheory.AutQuot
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
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ Λ ∈ Y.what₂ u,
    ∃ A N : Subgroup (GV D), (A : Set (GV D)) = Aut0 (lf D (X.Fu u)) Λ ∧ (N : Set (GV D)) = NLam Λ (lf D (X.Fu u)) ∧
      N ≤ A ∧ (∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) ∧ N.relIndex A = Nat.card (autLz D (X.Fu u) Λ) ∧
        0 < Nat.card (autLz D (X.Fu u) Λ) := by
  intro D X Y u _ Λ hΛ
  have hR : IsRowLat D (X.Fu u) Λ := (Y.rowsOK u).1 Λ hΛ
  exact GlobalTheory.AutQuot.main_gen hR
    (_root_.automorphism_lattice_finite D (D.sp.Y_sig 0) _ (D.mem u).A.T_prime.pos (X.Fu u) Λ hR)
