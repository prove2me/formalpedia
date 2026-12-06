-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Step.span_grT_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:37:02.259489+00:00
-- url     : https://prove2.me/submissions/413ff6b5-dd60-4cba-8098-441adecfaa97

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_f9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGenerators
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Theorems.hex_d0.hex_c1.Thm_GlobalTheory_CompanionTheory_GE_Step_incl_arrow_app
import Theorems.hex_88.hex_8c.Thm_GlobalTheory_CompanionTheory_GE_Step_pow_smul_le_secs_lvl
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pow
import Theorems.hex_2d.hex_53.Thm_GlobalTheory_T_ideal_power_subobject_sections
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_T_quasicoherent_sup_sections
import Theorems.hex_42.hex_24.Thm_GroundTheory_Arith_SchemeCoh_injective_app_of_mono
import Theorems.hex_03.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_GE_Step_gr__grT_5dfc0ea15f19
import Theorems.hex_c1.hex_8f.Thm_P2M_GlobalTheory_CompanionTheory_GE_Step_incl_gr__app_cb47bcc7e931
import Theorems.hex_79.hex_8b.Thm_P2M_GroundTheory_Arith_SchemeCoh_surjective_cokernel___app_b58b74391d78
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
namespace GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}
end GlobalTheory.CompanionTheory.GE.Step
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh
namespace GlobalTheory.CompanionTheory.GE.Step
variable {X : Scheme.{0}} {P : X.Modules}
end GlobalTheory.CompanionTheory.GE.Step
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
theorem solution {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
    [X.Over (Spec (.of A))] {P : X.Modules} (hP : P.IsQuasicoherent) (S : ℕ → Subobject P)
    (hS : ClosedSys I P S) {k : ℕ} (g : Fin k → A) (hg : Ideal.span (Set.range g) = I)
    (hr : ∀ i, MapsDown S (toFunctions (X := X) (A := A) ⊤ (g i))) (e : ℕ) (U : X.affineOpens) :
    Submodule.span Γ(X, U) (⋃ i, Set.range ((grT (anti hS) (hr i) e).app U)) = ⊤ := by
  set W := Submodule.span Γ(X, U) (⋃ i, Set.range ((grT (anti hS) (hr i) e).app U)) with hW
  have hgen : ∀ i, ∀ n ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ e) • ⊤ :
      Submodule Γ(X, U) Γ(P, U)),
      toFunctions (A := A) (U : X.Opens) (g i) • n ∈ liftSub (anti hS) (e + 1) (U : X.Opens) W := by
    intro i n hn
    obtain ⟨v, rfl⟩ := pow_smul_le_secs_lvl I hP hS e U hn
    refine ⟨(mulLvl (hr i) e).app (U : X.Opens) v, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, mulLvl_arrow,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, GroundTheory.Arith.SchemeCoh.smulHom_app_apply]
      congr 1
      exact restrictTop_restrict (homOfLE le_top) _
    · refine Submodule.subset_span (Set.mem_iUnion.2 ⟨i, (grπ (anti hS) e).app (U : X.Opens) v, ?_⟩)
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, grπ_grT,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hle : (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ (e + 1)) • ⊤ :
      Submodule Γ(X, U) Γ(P, U)) ≤ liftSub (anti hS) (e + 1) (U : X.Opens) W := by
    rw [pow_succ', Ideal.map_mul, Submodule.mul_smul, Submodule.smul_le]
    intro r hr' n hn
    rw [← hg, Ideal.map_span] at hr'
    induction hr' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := h
      exact hgen i n hn
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a hb
  haveI : ((lvl S (e + 1 + 1) : Subobject P) : X.Modules).IsQuasicoherent := hS.qcoh (e + 1)
  haveI : ((lvl S (e + 1) : Subobject P) : X.Modules).IsQuasicoherent := hS.qcoh e
  have hsur : Function.Surjective ((grπ (anti hS) (e + 1)).app (U : X.Opens)) :=
    surjective_cokernel_π_app (incl (anti hS) (e + 1)) U.2
  rw [eq_top_iff]
  intro s _
  obtain ⟨x, rfl⟩ := hsur s
  have hq : ((powSub I P (e + 1) : Subobject P) : X.Modules).IsQuasicoherent :=
    haveI := hP
    (closedSys_pow I P).qcoh e
  have hx : (lvl S (e + 1)).arrow.app (U : X.Opens) x ∈
      secs (S (e + 1) ⊔ powSub I P (e + 1)) (U : X.Opens) := by
    rw [← hS.succ e]
    exact ⟨x, rfl⟩
  rw [(GlobalTheory.T.quasicoherent_sup_sections hP _ _ (hS.qcoh (e + 1)) hq).2 U U.2] at hx
  obtain ⟨_, ⟨y, rfl⟩, t, ht, hxy⟩ := hx
  rw [GlobalTheory.T.ideal_power_subobject_sections I P hP (e + 1) U U.2] at ht
  obtain ⟨x', hx't, hx'W⟩ := hle ht
  have hdec : x = (incl (anti hS) (e + 1)).app (U : X.Opens) y + x' := by
    apply injective_app_of_mono (lvl S (e + 1)).arrow (U : X.Opens)
    rw [map_add, hx't, hxy]
    exact congrArg (· + t) (incl_arrow_app (anti hS) (e + 1) (U : X.Opens) y).symm
  have hz : ∀ z : Γ((lvl S (e + 1 + 1) : X.Modules), (U : X.Opens)),
      (grπ (anti hS) (e + 1)).app (U : X.Opens)
        ((incl (anti hS) (e + 1)).app (U : X.Opens) z + x') =
      (grπ (anti hS) (e + 1)).app (U : X.Opens) x' := fun z => by
    rw [map_add, incl_grπ_app, zero_add]
  rw [hdec]
  exact Eq.mpr (congrArg (· ∈ W) (hz y)) hx'W
